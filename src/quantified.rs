//! First-order theories over finite relational structures. Lean enumerates
//! table completions by products. The candidate solver uses integer masks.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct results for the finite first-order theory. Points and relations start at zero. Each relation lists its arity then its cells in row-major order. Positive cells are true, holes vary independently and an undefined cell invalidates the input tables. Bound indices count binders outwards from zero. Models satisfy every theory sentence. Codes are binary with the first hole most significant. Possible and witnesses range over some model, entails and forced over every model. Witnesses and forced bind one point. Indicators are 1 for true and 0 for false.";
pub(crate) const OPERATORS: &[&str] = &[
    "quantified",
    "tables",
    "relation",
    "hole",
    "theory",
    "bound",
    "atom",
    "forall",
    "exists",
    "models",
    "number",
    "possible",
    "entails",
    "witnesses",
    "forced",
];

fn fixed(v: &V) -> Result<usize> {
    v.as_u64()
        .and_then(|i| usize::try_from(i).ok())
        .context("expected a fixed natural number")
}

pub(crate) fn hole(v: &V) -> bool {
    matches!(op(v), Ok(("hole", [])))
}

pub(crate) struct Problem<'a> {
    pub(crate) n: usize,
    pub(crate) tables: Vec<(usize, &'a [V])>,
    pub(crate) theory: &'a [V],
    pub(crate) queries: &'a [V],
    pub(crate) worlds: usize,
}

impl<'a> Problem<'a> {
    pub(crate) fn new(e: &'a V) -> Result<Self> {
        let ("quantified", [size, ts, t, queries @ ..]) = op(e)? else {
            bail!("expected a finite domain, tables and theory")
        };
        let n = fixed(size)?;
        ensure!(n <= 64, "at most 64 individuals");
        let (("tables", rs), ("theory", theory)) = (op(ts)?, op(t)?) else {
            bail!("expected tables and theory")
        };
        ensure!(
            rs.len() <= 16 && theory.len() <= 16 && queries.len() <= 16,
            "too many tables, sentences or queries"
        );
        let mut holes = 0;
        let mut cells = 0;
        let mut tables = Vec::new();
        for r in rs {
            let ("relation", [a, xs @ ..]) = op(r)? else {
                bail!("expected a relation with an arity and cells")
            };
            let arity = fixed(a)?;
            ensure!(
                arity <= 4 && xs.len() == n.pow(arity as u32),
                "invalid arity or relation size"
            );
            cells += xs.len();
            holes += xs.iter().filter(|v| hole(v)).count();
            tables.push((arity, xs));
        }
        ensure!(holes <= 8 && cells <= 128, "at most 8 holes and 128 cells");
        let worlds = 1 << holes;
        let problem = Problem {
            n,
            tables,
            theory,
            queries,
            worlds,
        };
        let mut nodes = 0;
        let mut sentences = 0;
        for p in theory {
            sentences += problem.cost(p, 0, 1, &mut nodes)?;
        }
        let mut work = cells + 1;
        let mut results = 0;
        for q in queries {
            let (name, [p]) = op(q)? else {
                bail!("expected a formula in each query")
            };
            let (d, slots) = match name {
                "models" => (0, worlds),
                "number" | "possible" | "entails" => (0, 1),
                "witnesses" | "forced" => (1, n),
                _ => bail!("invalid first-order query"),
            };
            let repeats = if d == 1 { n.max(1) } else { 1 };
            work += repeats * (sentences + problem.cost(p, d, 1, &mut nodes)?);
            results += slots;
        }
        ensure!(
            results <= 128 && work <= 65_536 / worlds,
            "first-order computation too large"
        );
        Ok(problem)
    }

    // Charge every binder before any search, including on symbolic input.
    fn cost(&self, p: &V, d: usize, depth: usize, nodes: &mut usize) -> Result<usize> {
        *nodes += 1;
        ensure!(depth <= 12 && *nodes <= 127, "formula too large");
        if p.is_boolean() {
            return Ok(1);
        }
        let term = |v: &V| -> Result<()> {
            match op(v) {
                Ok(("bound", [i])) => ensure!(fixed(i)? < d, "unbound variable"),
                _ => ensure!(fixed(v)? < self.n, "individual outside domain"),
            }
            Ok(())
        };
        let cost = match op(p)? {
            ("atom", [r, xs @ ..]) => {
                let i = fixed(r)?;
                let (arity, cells) = self.tables.get(i).context("unknown relation")?;
                ensure!(xs.len() == *arity, "wrong number of arguments");
                xs.iter().try_for_each(term)?;
                1 + cells.len() + i
            }
            ("eq", [x, y]) => {
                term(x)?;
                term(y)?;
                3
            }
            ("not", [a]) => 1 + self.cost(a, d, depth + 1, nodes)?,
            ("and" | "or" | "implies" | "iff", [a, b]) => {
                1 + self.cost(a, d, depth + 1, nodes)? + self.cost(b, d, depth + 1, nodes)?
            }
            ("forall" | "exists", [a]) => {
                1 + self.n.max(1) * self.cost(a, d + 1, depth + 1, nodes)?
            }
            _ => bail!("invalid first-order formula"),
        };
        ensure!(cost <= 65_536, "quantifier expansion too large");
        Ok(cost)
    }
}

pub(crate) fn raw(e: &V) -> Result<String> {
    fn term(v: &V) -> Result<String> {
        if let Ok(("bound", [i])) = op(v) {
            Ok(format!("(.bound {})", fixed(i)?))
        } else {
            Ok(format!("(.point {})", fixed(v)?))
        }
    }
    fn formula(p: &V) -> Result<String> {
        if let Some(b) = p.as_bool() {
            return Ok(format!("(.literal {b})"));
        }
        Ok(match op(p)? {
            ("atom", [i, args @ ..]) => format!(
                "(.atom ⟨{},of_decide_eq_true rfl⟩ [{}] rfl)",
                fixed(i)?,
                collect(args.iter().map(term))?.join(", ")
            ),
            ("eq", [a, b]) => format!("(.equal {} {})", term(a)?, term(b)?),
            (name, [a]) => {
                let f = match name {
                    "not" => "neg",
                    "forall" => "univ",
                    "exists" => "ex",
                    _ => bail!("invalid unary formula"),
                };
                format!("(.{f} {})", formula(a)?)
            }
            (name, [a, b]) => {
                let f = match name {
                    "and" => "conj",
                    "or" => "disj",
                    "implies" => "imp",
                    "iff" => "equiv",
                    _ => bail!("invalid binary formula"),
                };
                format!("(.{f} {} {})", formula(a)?, formula(b)?)
            }
            _ => bail!("invalid formula"),
        })
    }
    let p = Problem::new(e)?;
    let mut nodes = 0;
    let ts = collect(p.tables.iter().map(|(a, xs)| {
        let cells = collect(xs.iter().map(|x| {
            if hole(x) {
                Ok(".hole".to_string())
            } else {
                Ok(format!(
                    "(.fixed {}.eval)",
                    fractions::term(x, 1, &mut nodes)?
                ))
            }
        }))?;
        Ok(format!("⟨{a}, [{}], rfl⟩", cells.join(", ")))
    }))?;
    let theory = collect(p.theory.iter().map(formula))?;
    let qs = collect(p.queries.iter().map(|q| {
        let (name @ ("models" | "number" | "possible" | "entails" | "witnesses" | "forced"), [f]) =
            op(q)?
        else {
            bail!("invalid query")
        };
        Ok(format!("(.{name} {})", formula(f)?))
    }))?;
    Ok(format!(
        "(Quantified.solve {} [{}] [{}] [{}])",
        p.n,
        ts.join(", "),
        theory.join(", "),
        qs.join(", ")
    ))
}

// Reconstruct the displayed formulas independently, interpreting cell values
// as partial rationals instead of compiling Fraction.Term syntax.
pub(crate) fn reading(e: &V) -> Result<String> {
    fn argument(v: &V) -> Result<String> {
        Ok(if v.is_number() {
            format!("(.point {})", fixed(v)?)
        } else {
            let ("bound", [k]) = op(v)? else {
                bail!("invalid term")
            };
            format!("(.bound {})", fixed(k)?)
        })
    }
    fn read(p: &V) -> Result<String> {
        if let Some(value) = p.as_bool() {
            return Ok(format!("(.literal {value})"));
        }
        Ok(match op(p)? {
            ("eq", [x, y]) => format!("(.equal {} {})", argument(x)?, argument(y)?),
            ("atom", [r, xs @ ..]) => {
                let args = collect(xs.iter().map(argument))?;
                format!(
                    "(.atom ⟨{},of_decide_eq_true rfl⟩ [{}] rfl)",
                    fixed(r)?,
                    args.join(", ")
                )
            }
            ("forall", [a]) => format!("(.univ {})", read(a)?),
            ("exists", [a]) => format!("(.ex {})", read(a)?),
            ("not", [a]) => format!("(.neg {})", read(a)?),
            ("implies", [a, b]) => format!("(.imp {} {})", read(a)?, read(b)?),
            ("iff", [a, b]) => format!("(.equiv {} {})", read(a)?, read(b)?),
            ("and", [a, b]) => format!("(.conj {} {})", read(a)?, read(b)?),
            ("or", [a, b]) => format!("(.disj {} {})", read(a)?, read(b)?),
            _ => bail!("invalid formula"),
        })
    }
    let p = Problem::new(e)?;
    let mut tables = vec![];
    for (arity, row) in p.tables {
        let mut entries = vec![];
        for v in row {
            entries.push(match op(v) {
                Ok(("hole", [])) => ".hole".to_string(),
                _ => format!("(.fixed {})", reference::fraction(v)?),
            });
        }
        tables.push(format!("⟨{arity}, [{}], rfl⟩", entries.join(", ")));
    }
    let axioms = collect(p.theory.iter().map(read))?;
    let mut queries = vec![];
    for q in p.queries {
        queries.push(match op(q)? {
            ("models", [a]) => format!("(.models {})", read(a)?),
            ("number", [a]) => format!("(.number {})", read(a)?),
            ("possible", [a]) => format!("(.possible {})", read(a)?),
            ("entails", [a]) => format!("(.entails {})", read(a)?),
            ("witnesses", [a]) => format!("(.witnesses {})", read(a)?),
            ("forced", [a]) => format!("(.forced {})", read(a)?),
            _ => bail!("invalid query"),
        });
    }
    Ok(format!(
        "(Quantified.reading {} [{}] [{}] [{}])",
        p.n,
        tables.join(", "),
        axioms.join(", "),
        queries.join(", ")
    ))
}

struct Model {
    n: usize,
    tables: Vec<Vec<bool>>,
}

impl Model {
    fn holds(&self, p: &V, env: &mut Vec<usize>) -> Result<bool> {
        if let Some(b) = p.as_bool() {
            return Ok(b);
        }
        let value = |x: &V| -> Result<usize> {
            if let Ok(("bound", [i])) = op(x) {
                Ok(env[env.len() - 1 - fixed(i)?])
            } else {
                fixed(x)
            }
        };
        Ok(match op(p)? {
            ("atom", [r, xs @ ..]) => {
                let mut i = 0;
                for x in xs {
                    i = i * self.n + value(x)?;
                }
                self.tables[fixed(r)?][i]
            }
            ("eq", [x, y]) => value(x)? == value(y)?,
            ("not", [a]) => !self.holds(a, env)?,
            ("and", [a, b]) => self.holds(a, env)? && self.holds(b, env)?,
            ("or", [a, b]) => self.holds(a, env)? || self.holds(b, env)?,
            ("implies", [a, b]) => !self.holds(a, env)? || self.holds(b, env)?,
            ("iff", [a, b]) => self.holds(a, env)? == self.holds(b, env)?,
            (name @ ("forall" | "exists"), [a]) => {
                let universal = name == "forall";
                for x in 0..self.n {
                    env.push(x);
                    let b = self.holds(a, env)?;
                    env.pop();
                    if b != universal {
                        return Ok(b);
                    }
                }
                universal
            }
            _ => bail!("invalid formula"),
        })
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let p = Problem::new(e)?;
    let mut holes = vec![];
    let mut tables = vec![];
    for (r, (_, cells)) in p.tables.iter().enumerate() {
        let mut row = vec![];
        for (i, v) in cells.iter().enumerate() {
            row.push(if hole(v) {
                holes.push((r, i));
                false
            } else {
                let Some(x) = fractions::eval(v)? else {
                    return Ok(vec![]);
                };
                x.0.is_positive()
            });
        }
        tables.push(row);
    }
    let mut models = vec![];
    'world: for code in 0..p.worlds {
        let mut m = Model {
            n: p.n,
            tables: tables.clone(),
        };
        for (bit, &(r, i)) in holes.iter().rev().enumerate() {
            m.tables[r][i] = code & (1 << bit) != 0;
        }
        for f in p.theory {
            if !m.holds(f, &mut vec![])? {
                continue 'world;
            }
        }
        models.push((code, m));
    }
    let scalar = |i: usize| Some(Fraction(Z::from(i), Z::one()));
    let mut out = vec![];
    for q in p.queries {
        let (tag, [f]) = op(q)? else {
            bail!("missing query formula")
        };
        if tag == "witnesses" || tag == "forced" {
            let universal = tag == "forced";
            for x in 0..p.n {
                let mut keep = universal;
                for (_, m) in &models {
                    if m.holds(f, &mut vec![x])? != universal {
                        keep = !universal;
                        break;
                    }
                }
                if keep {
                    out.push(scalar(x))
                }
            }
        } else {
            let mut count = 0;
            for (code, m) in &models {
                if m.holds(f, &mut vec![])? {
                    count += 1;
                    if tag == "models" {
                        out.push(scalar(*code));
                    }
                }
            }
            out.push(scalar(match tag {
                "models" => continue,
                "number" => count,
                "entails" => usize::from(count == models.len()),
                "possible" => usize::from(count != 0),
                _ => bail!("invalid query"),
            }));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
