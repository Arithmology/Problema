//! Multivariate rational polynomials. Bound the potential support before
//! specialization, then use an ordered sparse map for concrete candidates.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined polynomial results over the rationals. A monomial lists exponents in coordinate order. The coefficients query returns all nonzero coefficients. Identity is 1 for equality at every rational point and 0 otherwise. Undefined scalars invalidate their expression.";
pub(crate) const OPERATORS: &[&str] = &[
    "polynomial",
    "monomial",
    "coefficients",
    "coefficient",
    "identity",
    "evaluate",
];

type Key = Vec<usize>;
type Table = Map<Key, Fraction>;

fn fixed(v: &V, max: usize) -> Result<usize> {
    Ok(v.as_u64()
        .filter(|&k| k <= max as u64)
        .context("expected a bounded natural number literal")? as usize)
}

fn key(xs: &[V], n: usize) -> Result<Key> {
    ensure!(xs.len() == n, "expected one exponent per coordinate");
    let k = collect(xs.iter().map(|x| fixed(x, 64)))?;
    ensure!(k.iter().sum::<usize>() <= 64, "total degree exceeds 64");
    Ok(k)
}

fn times(a: &Key, b: &Key) -> Key {
    a.iter().zip(b).map(|(i, j)| i + j).collect()
}

// The common denominator and sum of absolute integer coefficients both
// fit in this many bits. The estimate counts every occurrence in a power.
struct Shape {
    keys: Set<Key>,
    bits: usize,
}

#[derive(Default)]
struct Budget {
    nodes: usize,
    work: usize,
}

impl Budget {
    fn scalar(&mut self, v: &V) -> Result<usize> {
        let mut size = 0;
        fractions::term(v, 1, &mut size)?;
        self.nodes += size;
        ensure!(self.nodes <= 256, "polynomial input too large");
        Ok(size * 101)
    }

    fn product(&mut self, a: &Shape, b: &Shape) -> Result<Shape> {
        self.work += a.keys.len() * b.keys.len();
        ensure!(self.work <= 4096, "too many monomial products");
        let mut keys = Set::new();
        for i in &a.keys {
            for j in &b.keys {
                let k = times(i, j);
                ensure!(k.iter().sum::<usize>() <= 64, "total degree exceeds 64");
                keys.insert(k);
                ensure!(keys.len() <= 64, "too many monomials");
            }
        }
        Ok(Shape {
            keys,
            bits: a.bits + b.bits,
        })
    }

    fn expression(&mut self, e: &V, n: usize, depth: usize) -> Result<Shape> {
        self.nodes += 1;
        ensure!(
            depth <= 10 && self.nodes <= 256,
            "polynomial expression too large"
        );
        let mut child = |p| self.expression(p, n, depth + 1);
        let unit = || Set::from([vec![0; n]]);
        let shape = match op(e) {
            Ok(("monomial", xs)) => Shape {
                keys: Set::from([key(xs, n)?]),
                bits: 1,
            },
            Ok(("neg", [a])) => child(a)?,
            Ok(("add" | "sub", [a, b])) => {
                let mut left = child(a)?;
                let right = child(b)?;
                left.keys.extend(right.keys);
                left.bits += right.bits + 1;
                left
            }
            Ok(("mul", [a, b])) => {
                let (left, right) = (child(a)?, child(b)?);
                self.product(&left, &right)?
            }
            Ok(("pow", [p, k])) => {
                let base = child(p)?;
                let mut out = Shape {
                    keys: unit(),
                    bits: 1,
                };
                for _ in 0..fixed(k, 64)? {
                    out = self.product(&out, &base)?;
                }
                out
            }
            _ => Shape {
                keys: unit(),
                bits: self.scalar(e)?,
            },
        };
        ensure!(
            shape.bits <= 8192 && shape.keys.len() <= 64,
            "polynomial expansion too large"
        );
        Ok(shape)
    }
}

fn validate(e: &V) -> Result<(usize, &V, &[V])> {
    let ("polynomial", [d, p, qs @ ..]) = op(e)? else {
        bail!("expected a polynomial dimension and expression")
    };
    let n = fixed(d, 8)?;
    ensure!(qs.len() <= 64, "too many polynomial queries");
    let mut budget = Budget::default();
    let poly = budget.expression(p, n, 1)?;
    let mut results = 0;
    for q in qs {
        results += match op(q)? {
            ("coefficient", xs) => {
                key(xs, n)?;
                1
            }
            ("coefficients", []) => poly.keys.len(),
            ("identity", [r]) => {
                budget.expression(r, n, 1)?;
                1
            }
            ("evaluate", xs) => {
                ensure!(xs.len() == n, "expected one value per coordinate");
                let bits = collect(xs.iter().map(|x| budget.scalar(x)))?;
                let extra: usize = bits
                    .iter()
                    .enumerate()
                    .map(|(i, w)| w * poly.keys.iter().map(|k| k[i]).max().unwrap_or_default())
                    .sum();
                ensure!(poly.bits + extra <= 8192, "polynomial value too large");
                1
            }
            _ => bail!("invalid polynomial query"),
        };
        ensure!(results <= 64, "too many polynomial results");
    }
    Ok((n, p, qs))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    fn emit(e: &V, n: usize) -> Result<String> {
        Ok(match op(e) {
            Ok(("monomial", xs)) => format!(
                "(some (Polynomial.Expr.monomial (n := {n}) ⟨{:?}, by decide⟩))",
                key(xs, n)?
            ),
            Ok((op @ ("add" | "sub" | "mul"), [p, q])) => format!(
                "({}.bind (fun a => {}.map (Polynomial.Expr.{op} a)))",
                emit(p, n)?,
                emit(q, n)?
            ),
            Ok(("neg", [p])) => {
                format!("({}.map (Polynomial.Expr.mul (.const (-1))))", emit(p, n)?)
            }
            Ok(("pow", [p, k])) => format!(
                "({}.map (fun a => Polynomial.Expr.pow a {}))",
                emit(p, n)?,
                fixed(k, 64)?
            ),
            _ => format!(
                "({}.eval.map (Polynomial.Expr.const (n := {n})))",
                fractions::term(e, 1, &mut 0)?
            ),
        })
    }
    let (n, p, qs) = validate(e)?;
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("coefficients", []) => ".coefficients".into(),
            ("coefficient", xs) => format!("(.coefficient ⟨{:?}, by decide⟩)", key(xs, n)?),
            ("identity", [p]) => format!("(.identity {})", emit(p, n)?),
            ("evaluate", xs) => {
                let terms = collect(
                    xs.iter()
                        .map(|x| Ok(format!("{}.eval", fractions::term(x, 1, &mut 0)?))),
                )?;
                format!("(.evaluate [{}])", terms.join(", "))
            }
            _ => bail!("invalid polynomial query"),
        })
    }))?;
    Ok(format!(
        "(Polynomial.solve {n} {} [{}])",
        emit(p, n)?,
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    fn vector(xs: &[V]) -> Result<String> {
        let es = collect(xs.iter().map(|v| Ok(int(v)?.to_string())))?;
        Ok(format!("⟨[{}], by decide⟩", es.join(", ")))
    }
    fn expression(v: &V, d: usize) -> Result<String> {
        let read = |x| expression(x, d);
        Ok(match op(v) {
            Ok(("monomial", es)) => format!(
                "(some (Polynomial.Expr.monomial (n := {d}) {}))",
                vector(es)?
            ),
            Ok((name @ ("mul" | "sub" | "add"), [a, b])) => format!(
                "(Option.bind {} (fun u => Option.map (fun v => Polynomial.Expr.{name} u v) {}))",
                read(a)?,
                read(b)?
            ),
            Ok(("pow", [a, k])) => format!(
                "(Option.map (fun u => Polynomial.Expr.pow u {}) {})",
                int(k)?,
                read(a)?
            ),
            Ok(("neg", [a])) => format!(
                "(Option.map (fun u => Polynomial.Expr.mul (.const (-1)) u) {})",
                read(a)?
            ),
            _ => format!(
                "(Option.map (Polynomial.Expr.const (n := {d})) {})",
                reference::fraction(v)?
            ),
        })
    }
    let (d, source, requests) = validate(e)?;
    let mut qs = vec![];
    for q in requests {
        qs.push(match op(q)? {
            ("evaluate", _) => format!("(.evaluate {})", reference::column(q, "evaluate")?),
            ("identity", [other]) => format!("(.identity {})", expression(other, d)?),
            ("coefficient", es) => format!("(.coefficient {})", vector(es)?),
            ("coefficients", []) => ".coefficients".into(),
            _ => bail!("unrecognized polynomial question"),
        });
    }
    Ok(format!(
        "(Polynomial.reading {d} {} [{}])",
        expression(source, d)?,
        qs.join(", ")
    ))
}

fn integer_ratio(n: i32) -> Fraction {
    Fraction(n.into(), Z::one())
}

fn ratio(num: Z, den: Z) -> Result<Fraction> {
    let v = Fraction::new(num, den).context("invalid polynomial fraction")?;
    ensure!(
        v.0.bits() <= 8192 && v.1.bits() <= 8192,
        "polynomial result too large"
    );
    Ok(v)
}

fn add(a: &Fraction, b: &Fraction) -> Result<Fraction> {
    ratio(&a.0 * &b.1 + &a.1 * &b.0, &a.1 * &b.1)
}

fn mul(a: &Fraction, b: &Fraction) -> Result<Fraction> {
    ratio(&a.0 * &b.0, &a.1 * &b.1)
}

fn accumulate(out: &mut Table, key: Key, value: Fraction) -> Result<()> {
    let sum = match out.remove(&key) {
        Some(prev) => add(&prev, &value)?,
        None => value,
    };
    if !sum.0.is_zero() {
        out.insert(key, sum);
    }
    Ok(())
}

fn product(a: &Table, b: &Table) -> Result<Table> {
    let mut out = Table::new();
    for (i, u) in a {
        for (j, v) in b {
            accumulate(&mut out, times(i, j), mul(u, v)?)?;
        }
    }
    Ok(out)
}

pub(crate) fn expand(e: &V, n: usize) -> Result<Option<Table>> {
    let unit = || vec![0; n];
    let child = |p| expand(p, n);
    Ok(Some(match op(e) {
        Ok(("monomial", xs)) => Table::from([(key(xs, n)?, integer_ratio(1))]),
        Ok(("neg", [p])) => {
            let Some(mut out) = child(p)? else {
                return Ok(None);
            };
            for v in out.values_mut() {
                v.0 = -&v.0;
            }
            out
        }
        Ok((name @ ("add" | "sub" | "mul"), [p, q])) => {
            let (Some(mut a), Some(b)) = (child(p)?, child(q)?) else {
                return Ok(None);
            };
            if name == "mul" {
                product(&a, &b)?
            } else {
                for (k, mut v) in b {
                    if name == "sub" {
                        v.0 = -v.0;
                    }
                    accumulate(&mut a, k, v)?;
                }
                a
            }
        }
        Ok(("pow", [p, k])) => {
            let Some(mut base) = child(p)? else {
                return Ok(None);
            };
            let mut out = Table::from([(unit(), integer_ratio(1))]);
            let mut degree = fixed(k, 64)?;
            while degree != 0 {
                if degree % 2 == 1 {
                    out = product(&out, &base)?;
                }
                degree /= 2;
                if degree > 0 {
                    base = product(&base, &base)?;
                }
            }
            out
        }
        _ => {
            let Some(v) = fractions::eval(e)? else {
                return Ok(None);
            };
            let mut out = Table::new();
            accumulate(&mut out, unit(), v)?;
            out
        }
    }))
}

fn evaluate(table: &Table, xs: &[V]) -> Result<Option<Fraction>> {
    let mut point = vec![];
    for x in xs {
        let Some(v) = fractions::eval(x)? else {
            return Ok(None);
        };
        point.push(v);
    }
    let mut result = integer_ratio(0);
    for (key, c) in table {
        let mut term = c.clone();
        for (&k, x) in key.iter().zip(&point) {
            let power = Fraction(x.0.pow(k as u32), x.1.pow(k as u32));
            term = mul(&term, &power)?;
        }
        result = add(&result, &term)?;
    }
    Ok(Some(result))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (n, p, qs) = validate(e)?;
    let Some(table) = expand(p, n)? else {
        return Ok(vec![]);
    };
    let mut out = vec![];
    for q in qs {
        match op(q)? {
            ("coefficient", xs) => out.push(Some(
                table
                    .get(&key(xs, n)?)
                    .cloned()
                    .unwrap_or_else(|| integer_ratio(0)),
            )),
            ("coefficients", []) => out.extend(
                table
                    .values()
                    .collect::<Set<_>>()
                    .into_iter()
                    .cloned()
                    .map(Some),
            ),
            ("identity", [r]) => {
                out.push(expand(r, n)?.map(|t| integer_ratio(i32::from(t == table))))
            }
            ("evaluate", xs) => out.push(evaluate(&table, xs)?),
            _ => bail!("invalid polynomial query"),
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
