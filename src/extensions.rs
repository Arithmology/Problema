//! Finite table fields. Lean checks cancellation, the candidate searches
//! for inverses, and the mathematical reading uses equations for quotients.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined element labels and indicators (1 for true, 0 for false) of finite fields. Addition and multiplication tables are row-major with identities 0 and 1. Embeddings point into the enclosing field. Invalid fields give false tests and no values. Lifts require embeddings, labels must be in range and division requires a nonzero divisor.";
pub(crate) const OPERATORS: &[&str] = &[
    "extensions",
    "field",
    "plus",
    "times",
    "isfield",
    "subfield",
    "points",
    "embedding",
    "map",
    "value",
    "fadd",
    "fsub",
    "fmul",
    "fdiv",
    "lift",
];

pub(crate) fn labels(v: &V, name: &str, n: usize, limit: usize) -> Result<Vec<usize>> {
    let (tag, xs) = op(v)?;
    ensure!(tag == name && xs.len() <= limit, "invalid field label list");
    collect(xs.iter().map(|x| {
        let i = x.as_u64().context("expected a fixed element label")?;
        ensure!(i < n as u64, "label outside the field");
        Ok(i as usize)
    }))
}

pub(crate) struct Table {
    pub(crate) n: usize,
    plus: Vec<usize>,
    times: Vec<usize>,
}

impl Table {
    pub(crate) fn parse(v: &V) -> Result<Self> {
        let ("field", [size, a, b]) = op(v)? else {
            bail!("expected a field size and two operation tables")
        };
        let n = size
            .as_u64()
            .filter(|n| (2..=8).contains(n))
            .context("expected a fixed field size from 2 to 8")? as usize;
        let plus = labels(a, "plus", n, n * n)?;
        let times = labels(b, "times", n, n * n)?;
        ensure!(
            plus.len() == n * n && times.len() == n * n,
            "expected two square tables"
        );
        Ok(Self { n, plus, times })
    }

    fn compile(&self, work: &mut usize) -> Result<String> {
        *work += self.n.pow(3);
        ensure!(*work <= 640, "too many field law checks");
        let operation = |cells: &[usize]| {
            let rows = cells
                .chunks_exact(self.n)
                .map(|r| format!("List.get {r:?}"))
                .collect::<Vec<_>>();
            format!("(List.get [{}])", rows.join(", "))
        };
        Ok(format!(
            "⟨0, 1, {}, {}⟩",
            operation(&self.plus),
            operation(&self.times)
        ))
    }
}

pub(crate) fn mapping(u: &V, m: usize, n: usize) -> Result<Vec<usize>> {
    let xs = labels(u, "map", n, m)?;
    ensure!(xs.len() == m, "expected one image per source element");
    Ok(xs)
}

fn compile_map(g: &V, u: &V, n: usize, work: &mut usize) -> Result<(usize, String)> {
    let source = Table::parse(g)?;
    let ys = mapping(u, source.n, n)?;
    let field = source.compile(work)?;
    Ok((source.n, format!("{} {field} (List.get {ys:?})", source.n)))
}

fn compile(v: &V, n: usize, depth: usize, nodes: &mut usize, work: &mut usize) -> Result<String> {
    ensure!(depth <= 12, "field expression too deep");
    match v[0].as_str() {
        Some("fadd" | "fsub" | "fmul" | "fdiv") => {
            let (name, [a, b]) = op(v)? else {
                bail!("expected two field operands")
            };
            *nodes += 1;
            let x = compile(a, n, depth + 1, nodes, work)?;
            let y = compile(b, n, depth + 1, nodes, work)?;
            Ok(format!("(.apply .{} {x} {y})", &name[1..]))
        }
        Some("lift") => {
            let (_, [g, u, t]) = op(v)? else {
                bail!("expected a source, map and expression")
            };
            *nodes += 1;
            let (m, map) = compile_map(g, u, n, work)?;
            Ok(format!(
                "(.lift {map} {})",
                compile(t, m, depth + 1, nodes, work)?
            ))
        }
        _ => Ok(format!(
            "(.label {}.eval)",
            fractions::term(v, depth, nodes)?
        )),
    }
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("extensions", [t, qs @ ..]) = op(e)? else {
        bail!("expected an ambient field")
    };
    ensure!(qs.len() <= 16, "at most 16 field queries");
    let table = Table::parse(t)?;
    let n = table.n;
    let (mut nodes, mut work) = (0, 0);
    let field = table.compile(&mut work)?;
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("isfield", []) => ".field".into(),
            ("value", [v]) => format!("(.value {})", compile(v, n, 1, &mut nodes, &mut work)?),
            ("subfield", [s]) => {
                let xs = labels(s, "points", n, 8)?;
                format!("(.subfield (fun i => decide (i.val ∈ ({xs:?} : List Nat))))")
            }
            ("embedding", [g, u]) => format!("(.embedding {})", compile_map(g, u, n, &mut work)?.1),
            _ => bail!("invalid field query"),
        })
    }))?;
    Ok(format!(
        "(Field.solve {n} {field} [{}])",
        queries.join(", ")
    ))
}

// Independently translate the displayed rows, maps, rational leaves and
// expression tree. Eta conversion aligns these functions with the compiler.
pub(crate) fn reading(e: &V) -> Result<String> {
    fn field(v: &V) -> Result<(usize, String)> {
        let Table { n, plus, times } = Table::parse(v)?;
        let binary = |cells: &[usize]| {
            let mut rows = vec![];
            for i in 0..n {
                let row = &cells[i * n..(i + 1) * n];
                rows.push(format!("(fun j => List.get {row:?} j)"));
            }
            format!("(fun i => List.get [{}] i)", rows.join(", "))
        };
        Ok((
            n,
            format!("(Field.Table.mk 0 1 {} {})", binary(&plus), binary(&times)),
        ))
    }
    fn map(g: &V, u: &V, n: usize) -> Result<(usize, String)> {
        let (m, t) = field(g)?;
        let xs = mapping(u, m, n)?;
        Ok((m, format!("{m} {t} (fun x => List.get {xs:?} x)")))
    }
    fn expr(a: &V, n: usize, depth: usize) -> Result<String> {
        ensure!(depth <= 12, "field expression too deep");
        if a.is_array() {
            let (tag, args) = op(a)?;
            if let ("lift", [g, u, t]) = (tag, args) {
                let (m, source) = map(g, u, n)?;
                return Ok(format!("(.lift {source} {})", expr(t, m, depth + 1)?));
            }
            let operation = match tag {
                "fadd" => Some("add"),
                "fsub" => Some("sub"),
                "fdiv" => Some("div"),
                "fmul" => Some("mul"),
                _ => None,
            };
            if let Some(name) = operation {
                let [x, y] = args else {
                    bail!("invalid field expression")
                };
                return Ok(format!(
                    "(.apply .{name} {} {})",
                    expr(x, n, depth + 1)?,
                    expr(y, n, depth + 1)?
                ));
            }
        }
        Ok(format!("(.label {})", reference::fraction(a)?))
    }
    let ("extensions", [base, qs @ ..]) = op(e)? else {
        bail!("missing field")
    };
    let (n, f) = field(base)?;
    let mut out = vec![];
    for q in qs {
        out.push(match op(q)? {
            ("value", [a]) => format!("(.value {})", expr(a, n, 1)?),
            ("isfield", []) => ".field".into(),
            ("embedding", [g, u]) => format!("(.embedding {})", map(g, u, n)?.1),
            ("subfield", [set]) => {
                let ids = labels(set, "points", n, 8)?;
                format!("(.subfield (fun x => decide (x.val ∈ {ids:?})))")
            }
            _ => bail!("invalid field query"),
        });
    }
    Ok(format!("(Field.reading {n} {f} [{}])", out.join(", ")))
}

impl Table {
    pub(crate) fn add(&self, a: usize, b: usize) -> usize {
        self.plus[a * self.n + b]
    }
    pub(crate) fn mul(&self, a: usize, b: usize) -> usize {
        self.times[a * self.n + b]
    }

    pub(crate) fn valid(&self) -> bool {
        (0..self.n).all(|a| {
            self.add(a, 0) == a
                && self.mul(a, 1) == a
                && (0..self.n).any(|b| self.add(a, b) == 0)
                && (a == 0 || (0..self.n).any(|b| self.mul(a, b) == 1))
                && (0..self.n).all(|b| {
                    self.add(a, b) == self.add(b, a)
                        && self.mul(a, b) == self.mul(b, a)
                        && (0..self.n).all(|c| {
                            self.add(self.add(a, b), c) == self.add(a, self.add(b, c))
                                && self.mul(self.mul(a, b), c) == self.mul(a, self.mul(b, c))
                                && self.mul(a, self.add(b, c))
                                    == self.add(self.mul(a, b), self.mul(a, c))
                        })
                })
        })
    }

    fn subfield(&self, s: &[usize]) -> bool {
        s.contains(&0)
            && s.contains(&1)
            && s.iter().all(|&a| {
                s.iter().any(|&b| self.add(a, b) == 0)
                    && (a == 0 || s.iter().any(|&b| self.mul(a, b) == 1))
                    && s.iter()
                        .all(|&b| s.contains(&self.add(a, b)) && s.contains(&self.mul(a, b)))
            })
    }

    fn embedding(&self, g: &Table, u: &[usize]) -> bool {
        g.valid()
            && u[0] == 0
            && u[1] == 1
            && (0..g.n).all(|a| {
                (0..g.n).all(|b| {
                    (a == b || u[a] != u[b])
                        && self.add(u[a], u[b]) == u[g.add(a, b)]
                        && self.mul(u[a], u[b]) == u[g.mul(a, b)]
                })
            })
    }

    pub(crate) fn eval(&self, v: &V, depth: usize) -> Result<Option<usize>> {
        ensure!(depth <= 12, "field expression too deep");
        if v.is_array() {
            match op(v)? {
                ("lift", [source, map, t]) => {
                    let g = Table::parse(source)?;
                    let u = mapping(map, g.n, self.n)?;
                    if !self.embedding(&g, &u) {
                        return Ok(None);
                    }
                    return Ok(g.eval(t, depth + 1)?.map(|x| u[x]));
                }
                (tag @ ("fadd" | "fsub" | "fmul" | "fdiv"), [x, y]) => {
                    let (Some(a), Some(b)) = (self.eval(x, depth + 1)?, self.eval(y, depth + 1)?)
                    else {
                        return Ok(None);
                    };
                    return Ok(match tag {
                        "fadd" => Some(self.add(a, b)),
                        "fsub" => (0..self.n).find(|&z| self.add(z, b) == a),
                        "fmul" => Some(self.mul(a, b)),
                        _ => (0..self.n).find(|&z| b != 0 && self.mul(z, b) == a),
                    });
                }
                _ => (),
            }
        }
        Ok(fractions::eval(v)?.and_then(|x| {
            if x.1.is_one() {
                x.0.to_usize().filter(|&i| i < self.n)
            } else {
                None
            }
        }))
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("extensions", [base, qs @ ..]) = op(e)? else {
        bail!("expected a field")
    };
    let f = Table::parse(base)?;
    let valid = f.valid();
    collect(qs.iter().map(|q| {
        let x = match op(q)? {
            ("isfield", []) => Some(usize::from(valid)),
            ("subfield", [s]) => Some(usize::from(
                valid && f.subfield(&labels(s, "points", f.n, 8)?),
            )),
            ("embedding", [source, map]) => {
                let g = Table::parse(source)?;
                let u = mapping(map, g.n, f.n)?;
                Some(usize::from(valid && f.embedding(&g, &u)))
            }
            ("value", [t]) if valid => f.eval(t, 1)?,
            ("value", [_]) => None,
            _ => bail!("invalid field query"),
        };
        Ok(x.map(|i| Fraction(Z::from(i), Z::one())))
    }))
}

#[cfg(test)]
mod tests;
