//! Finite Cayley tables. Candidates close under products, while Lean
//! computes components of an undirected Cayley graph.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined element labels, sizes and indicators (1 if true, 0 if false) of finite groups. Cayley tables use zero-based row and column labels. Only isgroup returns a value for a nongroup. Each element or map entry must be a defined label. Kernels and images require a homomorphism.";
pub(crate) const OPERATORS: &[&str] = &[
    "finitegroups",
    "cayley",
    "row",
    "isgroup",
    "identity",
    "abelian",
    "center",
    "elements",
    "subgroup",
    "generated",
    "generatedsize",
    "map",
    "homomorphism",
    "kernel",
    "image",
];

fn rows(v: &V) -> Result<&[V]> {
    let ("cayley", rows) = op(v)? else {
        bail!("expected a Cayley table")
    };
    let n = rows.len();
    ensure!(n <= 8, "at most eight rows");
    for row in rows {
        let ("row", cells) = op(row)? else {
            bail!("expected a multiplication row")
        };
        ensure!(cells.len() == n, "expected a square multiplication table");
        ensure!(
            cells
                .iter()
                .all(|x| x.as_u64().is_some_and(|i| i < n as u64)),
            "expected fixed table entries from zero through order minus one"
        );
    }
    Ok(rows)
}

fn rule(e: &V) -> Result<(&V, &[V])> {
    let ("finitegroups", [g, qs @ ..]) = op(e)? else {
        bail!("expected a multiplication table and group queries")
    };
    ensure!(qs.len() <= 8, "at most eight group queries");
    Ok((g, qs))
}

fn column<'a>(v: &'a V, name: &str, n: usize) -> Result<&'a [V]> {
    let (tag, xs) = op(v)?;
    ensure!(tag == name, "expected {name}");
    if name == "map" {
        ensure!(xs.len() == n, "one image per source element");
    } else {
        ensure!(xs.len() <= 8, "at most eight element labels");
    }
    Ok(xs)
}

pub(crate) fn table(v: &V) -> Result<Vec<Vec<usize>>> {
    collect(rows(v)?.iter().map(|r| {
        collect(
            op(r)?
                .1
                .iter()
                .map(|x| Ok(x.as_u64().context("expected a label")? as usize)),
        )
    }))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    fn compile(v: &V) -> Result<(usize, String)> {
        let a = table(v)?;
        let n = a.len();
        let rs = a
            .iter()
            .map(|r| format!("List.get ({r:?} : List (Fin {n}))"))
            .collect::<Vec<_>>()
            .join(", ");
        Ok((n, format!("(List.get ([{rs}] : List (Fin {n} → Fin {n})))")))
    }
    let (g, qs) = rule(e)?;
    let (n, src) = compile(g)?;
    let mut nodes = 0;
    let mut terms = |v, tag| -> Result<String> {
        let ts = collect(
            column(v, tag, n)?
                .iter()
                .map(|x| fractions::term(x, 1, &mut nodes)),
        )?;
        Ok(format!(
            "(([{}] : List Fraction.Term).map Fraction.Term.eval)",
            ts.join(", ")
        ))
    };
    let mut queries = vec![];
    for q in qs {
        queries.push(match op(q)? {
            ("identity", []) => ".unit".into(),
            (tag @ ("isgroup" | "abelian" | "center"), []) => format!(".{tag}"),
            (tag @ ("subgroup" | "generated" | "generatedsize"), [a]) => {
                format!("(.{tag} (Group.elements {}))", terms(a, "elements")?)
            }
            (tag @ ("homomorphism" | "kernel" | "image"), [t, f]) => {
                let (m, dst) = compile(t)?;
                format!(
                    "(.morphism .{tag} {m} {dst} (Group.mapping {}))",
                    terms(f, "map")?
                )
            }
            _ => bail!("invalid group query"),
        });
    }
    Ok(format!("(Group.solve {n} {src} [{}])", queries.join(", ")))
}

// Read the displayed row and column at their original coordinates,
// interpreting the rational columns without the compiled term language.
pub(crate) fn reading(e: &V) -> Result<String> {
    fn operation(v: &V) -> Result<(usize, String)> {
        let rs = rows(v)?;
        let n = rs.len();
        let mut functions = vec![];
        for r in rs {
            let entries = op(r)?
                .1
                .iter()
                .map(V::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            functions.push(format!("(fun j => List.get [{entries}] j)"));
        }
        Ok((
            n,
            format!(
                "(fun x y => List.get ([{}] : List (Fin {n} → Fin {n})) x y)",
                functions.join(", ")
            ),
        ))
    }
    let (g, qs) = rule(e)?;
    let (n, src) = operation(g)?;
    let mut readings = vec![];
    for q in qs {
        readings.push(match op(q)? {
            ("isgroup", []) => ".isgroup".into(),
            ("identity", []) => ".unit".into(),
            ("abelian", []) => ".abelian".into(),
            ("center", []) => ".center".into(),
            (tag @ ("generated" | "generatedsize" | "subgroup"), [a]) => {
                column(a, "elements", n)?;
                format!(
                    "(.{tag} (Group.elements {}))",
                    reference::column(a, "elements")?
                )
            }
            (tag @ ("image" | "kernel" | "homomorphism"), [t, f]) => {
                let (m, dst) = operation(t)?;
                column(f, "map", n)?;
                format!(
                    "(.morphism .{tag} {m} {dst} (Group.mapping {}))",
                    reference::column(f, "map")?
                )
            }
            _ => bail!("invalid group query"),
        });
    }
    Ok(format!(
        "(Group.reading {n} {src} [{}])",
        readings.join(", ")
    ))
}

// Test for a unital associative Latin square. Every element then
// has left and right inverses, and associativity makes them equal.
pub(crate) fn identity(g: &[Vec<usize>]) -> Option<usize> {
    let n = g.len();
    let e = (0..n).find(|&e| (0..n).all(|x| g[e][x] == x && g[x][e] == x))?;
    for x in 0..n {
        let mut row = Set::new();
        let mut col = Set::new();
        for y in 0..n {
            if !row.insert(g[x][y])
                || !col.insert(g[y][x])
                || (0..n).any(|z| g[g[x][y]][z] != g[x][g[y][z]])
            {
                return None;
            }
        }
    }
    Some(e)
}

pub(crate) fn labels(xs: &[V], n: usize) -> Result<Option<Vec<usize>>> {
    let mut a = vec![];
    for x in xs {
        let Some(Fraction(num, den)) = fractions::eval(x)? else {
            return Ok(None);
        };
        let Some(i) = num.to_usize().filter(|&i| i < n && den.is_one()) else {
            return Ok(None);
        };
        a.push(i);
    }
    Ok(Some(a))
}

fn generate(g: &[Vec<usize>], e: usize, mut s: Set<usize>) -> Set<usize> {
    s.insert(e);
    loop {
        let old = s.clone();
        for &x in &old {
            for &y in &old {
                s.insert(g[x][y]);
            }
        }
        if old.len() == s.len() {
            return s;
        }
    }
}

fn scalar(i: usize) -> Option<Fraction> {
    Some(Fraction(Z::from(i), Z::one()))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (source, qs) = rule(e)?;
    let g = table(source)?;
    let n = g.len();
    let unit = identity(&g);
    let mut out = vec![];
    for q in qs {
        let (tag, args) = op(q)?;
        if let ("isgroup", []) = (tag, args) {
            out.push(scalar(usize::from(unit.is_some())));
            continue;
        }
        let Some(e) = unit else { continue };
        match (tag, args) {
            ("identity", []) => out.push(scalar(e)),
            ("abelian" | "center", []) => {
                let center = (0..n).filter(|&x| (0..n).all(|y| g[x][y] == g[y][x]));
                if tag == "center" {
                    out.extend(center.map(scalar));
                } else {
                    out.push(scalar(usize::from(center.count() == n)));
                }
            }
            ("generated" | "generatedsize" | "subgroup", [a]) => {
                let Some(xs) = labels(column(a, "elements", n)?, n)? else {
                    if tag != "generated" {
                        out.push(None);
                    }
                    continue;
                };
                let s = xs.into_iter().collect::<Set<_>>();
                if tag == "subgroup" {
                    let closed = s.contains(&e)
                        && s.iter().all(|&x| {
                            s.iter().all(|&y| s.contains(&g[x][y]))
                                && s.iter().any(|&y| g[x][y] == e)
                        });
                    out.push(scalar(usize::from(closed)));
                } else {
                    let subgroup = generate(&g, e, s);
                    if tag == "generated" {
                        out.extend(subgroup.into_iter().map(scalar));
                    } else {
                        out.push(scalar(subgroup.len()));
                    }
                }
            }
            ("homomorphism" | "kernel" | "image", [target, map]) => {
                let t = table(target)?;
                let Some(u) = identity(&t) else { continue };
                let Some(f) = labels(column(map, "map", n)?, t.len())? else {
                    continue;
                };
                let valid =
                    f[e] == u && (0..n).all(|x| (0..n).all(|y| f[g[x][y]] == t[f[x]][f[y]]));
                if tag == "homomorphism" {
                    out.push(scalar(usize::from(valid)));
                } else if valid && tag == "kernel" {
                    out.extend((0..n).filter(|&x| f[x] == u).map(scalar));
                } else if valid {
                    out.extend(f.into_iter().collect::<Set<_>>().into_iter().map(scalar));
                }
            }
            _ => bail!("invalid group query"),
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
