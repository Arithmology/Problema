//! Finite ring tables and two-sided quotients. The candidate solver labels
//! each coset by its minimum and evaluates expressions on source elements.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined results for the given ring tables and subset. Labels start at zero. Check the ring with identity and the two-sided ideal by indicators (1 if true, 0 if false). Only a valid pair gives a quotient order, cosets, units or equation solutions. Cosets list every label. Units and roots use the least label in each quotient class.";
pub(crate) const OPERATORS: &[&str] = &[
    "rings",
    "ring",
    "addition",
    "multiplication",
    "row",
    "subset",
    "isring",
    "ideal",
    "order",
    "units",
    "coset",
    "roots",
    "indeterminate",
    "label",
    "plus",
    "times",
];

fn index_of(x: &V, n: usize) -> Result<usize> {
    let a = x.as_u64().context("expected a fixed ring index")?;
    ensure!(a < n as u64, "index outside ring table");
    Ok(a as usize)
}

fn row(x: &V, n: usize) -> Result<Vec<usize>> {
    let ("row", xs) = op(x)? else {
        bail!("expected a ring table row")
    };
    ensure!(xs.len() == n, "wrong ring table width");
    collect(xs.iter().map(|x| index_of(x, n)))
}

fn subset(v: &V, n: usize) -> Result<Vec<usize>> {
    let ("subset", xs) = op(v)? else {
        bail!("expected an ideal candidate")
    };
    ensure!(xs.len() <= n, "too many ideal entries");
    collect(xs.iter().map(|x| index_of(x, n)))
}

pub(crate) struct Tables {
    pub(crate) zero: usize,
    pub(crate) one: usize,
    pub(crate) add: Vec<Vec<usize>>,
    pub(crate) mul: Vec<Vec<usize>>,
    pub(crate) ideal: Vec<bool>,
}

pub(crate) fn data(e: &V) -> Result<(Tables, &[V])> {
    let ("rings", [ring, ideal, qs @ ..]) = op(e)? else {
        bail!("expected a ring and a subset")
    };
    ensure!(qs.len() <= 16, "at most 16 ring queries");
    let ("ring", [z, o, a, m]) = op(ring)? else {
        bail!("expected zero, one, addition and multiplication")
    };
    let (("addition", plus), ("multiplication", times)) = (op(a)?, op(m)?) else {
        bail!("expected addition and multiplication tables")
    };
    let n = plus.len();
    ensure!(
        (1..=8).contains(&n) && times.len() == n,
        "expected two tables of order 1 to 8"
    );
    let members = subset(ideal, n)?;
    Ok((
        Tables {
            zero: index_of(z, n)?,
            one: index_of(o, n)?,
            add: collect(plus.iter().map(|x| row(x, n)))?,
            mul: collect(times.iter().map(|x| row(x, n)))?,
            ideal: (0..n).map(|k| members.contains(&k)).collect(),
        },
        qs,
    ))
}

fn compile(p: &V, depth: usize, nodes: &mut usize) -> Result<String> {
    *nodes += 1;
    ensure!(depth <= 8 && *nodes <= 127, "ring expression too large");
    Ok(match op(p)? {
        ("indeterminate", []) => ".indeterminate".into(),
        ("label", [q]) => format!("(.label {}.eval)", fractions::term(q, 1, nodes)?),
        (name @ ("plus" | "times"), [a, b]) => format!(
            "(.{name} {} {})",
            compile(a, depth + 1, nodes)?,
            compile(b, depth + 1, nodes)?
        ),
        _ => bail!("invalid ring expression"),
    })
}

pub(crate) fn raw(e: &V) -> Result<String> {
    fn table(t: &[Vec<usize>]) -> String {
        let rows = t
            .iter()
            .map(|xs| format!("List.get {xs:?}"))
            .collect::<Vec<_>>();
        format!("List.get [{}]", rows.join(", "))
    }
    let (r, qs) = data(e)?;
    let mut nodes = 0;
    let mut queries = vec![];
    for q in qs {
        queries.push(match op(q)? {
            ("isring", []) => ".isRing".into(),
            (op @ ("ideal" | "units" | "order"), []) => format!(".{op}"),
            ("coset", [a]) => format!("(.coset {}.eval)", fractions::term(a, 1, &mut nodes)?),
            ("roots", [a, b]) => format!(
                "(.roots {} {})",
                compile(a, 1, &mut nodes)?,
                compile(b, 1, &mut nodes)?
            ),
            _ => bail!("invalid ring query"),
        });
    }
    Ok(format!(
        "(Ring.solve {} ⟨{},{},{},{}⟩ (List.get {:?}) [{}])",
        r.add.len(),
        r.zero,
        r.one,
        table(&r.add),
        table(&r.mul),
        r.ideal,
        queries.join(", ")
    ))
}

// Read the two displayed tables as curried operations. Determine membership
// from the displayed indices and interpret rational labels independently.
pub(crate) fn reading(e: &V) -> Result<String> {
    fn operation(rows: &[V], n: usize) -> Result<String> {
        let fs = collect(rows.iter().map(|v| {
            let entries = row(v, n)?;
            Ok(format!("(fun j : Fin {n} => List.get {entries:?} j)"))
        }))?;
        Ok(format!("(fun x y => List.get [{}] x y)", fs.join(", ")))
    }
    fn expr(p: &V, depth: usize) -> Result<String> {
        ensure!(depth <= 8, "ring expression too deep");
        Ok(match op(p)? {
            ("indeterminate", []) => ".indeterminate".into(),
            ("label", [q]) => format!("(.label {})", reference::fraction(q)?),
            ("plus", [a, b]) => format!("(.plus {} {})", expr(a, depth + 1)?, expr(b, depth + 1)?),
            ("times", [a, b]) => {
                format!("(.times {} {})", expr(a, depth + 1)?, expr(b, depth + 1)?)
            }
            _ => bail!("invalid ring expression"),
        })
    }
    let ("rings", [r, i, qs @ ..]) = op(e)? else {
        bail!("missing ring or subset")
    };
    let ("ring", [z, o, a, m]) = op(r)? else {
        bail!("missing ring data")
    };
    let (("addition", add), ("multiplication", mul)) = (op(a)?, op(m)?) else {
        bail!("invalid ring operations")
    };
    let n = add.len();
    ensure!(
        (1..=8).contains(&n) && mul.len() == n && qs.len() <= 16,
        "invalid ring dimensions"
    );
    let indices = subset(i, n)?;
    let mut queries = vec![];
    for q in qs {
        queries.push(match op(q)? {
            ("isring", []) => ".isRing".into(),
            ("ideal", []) => ".ideal".into(),
            ("order", []) => ".order".into(),
            ("units", []) => ".units".into(),
            ("coset", [x]) => format!("(.coset {})", reference::fraction(x)?),
            ("roots", [p, q]) => format!("(.roots {} {})", expr(p, 1)?, expr(q, 1)?),
            _ => bail!("invalid ring query"),
        });
    }
    Ok(format!(
        "(Ring.reading {n} ⟨{},{},{},{}⟩ (fun x : Fin {n} => List.get ((List.range {n}).map fun k => decide (k ∈ {indices:?})) x) [{}])",
        index_of(z, n)?,
        index_of(o, n)?,
        operation(add, n)?,
        operation(mul, n)?,
        queries.join(", ")
    ))
}

impl Tables {
    pub(crate) fn ring(&self) -> bool {
        let (a, m) = (&self.add, &self.mul);
        let n = a.len();
        // Each additive translation has to permute the carrier.
        (0..n).all(|x| {
            a[x][self.zero] == x
                && m[x][self.one] == x
                && m[self.one][x] == x
                && a[x].iter().collect::<Set<_>>().len() == n
                && (0..n).all(|y| {
                    a[x][y] == a[y][x]
                        && (0..n).all(|z| {
                            a[a[x][y]][z] == a[x][a[y][z]]
                                && m[m[x][y]][z] == m[x][m[y][z]]
                                && m[x][a[y][z]] == a[m[x][y]][m[x][z]]
                                && m[a[x][y]][z] == a[m[x][z]][m[y][z]]
                        })
                })
        })
    }

    pub(crate) fn two_sided(&self) -> bool {
        let i = &self.ideal;
        i[self.zero]
            && (0..i.len()).filter(|&x| i[x]).all(|x| {
                (0..i.len())
                    .all(|y| (!i[y] || i[self.add[x][y]]) && i[self.mul[y][x]] && i[self.mul[x][y]])
            })
    }

    pub(crate) fn label(&self, q: &V) -> Result<Option<usize>> {
        Ok(fractions::eval(q)?
            .and_then(|Fraction(a, b)| a.to_usize().filter(|&k| b.is_one() && k < self.add.len())))
    }

    pub(crate) fn eval(&self, p: &V, x: usize, depth: usize) -> Result<Option<usize>> {
        ensure!(depth <= 8, "ring expression too deep");
        Ok(match op(p)? {
            ("indeterminate", []) => Some(x),
            ("label", [q]) => self.label(q)?,
            (name @ ("plus" | "times"), [a, b]) => {
                let left = self.eval(a, x, depth + 1)?;
                let right = self.eval(b, x, depth + 1)?;
                left.zip(right).map(|(i, j)| {
                    if name == "plus" {
                        self.add[i][j]
                    } else {
                        self.mul[i][j]
                    }
                })
            }
            _ => bail!("invalid ring expression"),
        })
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (r, qs) = data(e)?;
    let n = r.add.len();
    let ring = r.ring();
    let valid = ring && r.two_sided();
    let mut rep = (0..n).collect::<Vec<_>>();
    if valid {
        for (x, a) in rep.iter_mut().enumerate() {
            for y in 0..n {
                if r.ideal[y] {
                    *a = (*a).min(r.add[x][y]);
                }
            }
        }
    }
    let classes = (0..n).filter(|&x| rep[x] == x);
    let scalar = |x: usize| Some(Fraction(Z::from(x), Z::one()));
    let mut out = vec![];
    for q in qs {
        match op(q)? {
            ("isring", []) => out.push(scalar(usize::from(ring))),
            ("ideal", []) => out.push(scalar(usize::from(valid))),
            ("order", []) if valid => out.push(scalar(classes.clone().count())),
            ("coset", [a]) if valid => {
                if let Some(y) = r.label(a)? {
                    out.extend((0..n).filter(|&x| rep[x] == rep[y]).map(scalar));
                }
            }
            ("units", []) if valid => {
                let one = rep[r.one];
                out.extend(
                    classes
                        .clone()
                        .filter(|&x| {
                            classes
                                .clone()
                                .any(|y| rep[r.mul[x][y]] == one && rep[r.mul[y][x]] == one)
                        })
                        .map(scalar),
                );
            }
            ("roots", [a, b]) if valid => {
                for x in classes.clone() {
                    let l = r.eval(a, x, 1)?;
                    let h = r.eval(b, x, 1)?;
                    if l.zip(h).is_some_and(|(y, z)| rep[y] == rep[z]) {
                        out.push(scalar(x));
                    }
                }
            }
            ("order" | "units", []) | ("coset", [_]) | ("roots", [_, _]) => (),
            _ => bail!("invalid ring query"),
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
