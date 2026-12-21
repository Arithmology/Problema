//! Rational unit-circle identities. Rust uses real product-to-sum rules,
//! independently of the complex Laurent polynomials checked in Lean.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined trigonometric results. Angles range independently over rational unit-circle points (cosine, sine). Each sine or cosine takes the listed integer linear combination of angles. Identity returns 1 for equality everywhere and 0 otherwise. Offset gives the source minus the comparison when constant. Evaluation requires unit points. Undefined scalars invalidate their expression.";
pub(crate) const OPERATORS: &[&str] = &[
    "trigpoly", "sin", "cos", "identity", "offset", "evaluate", "circle",
];

type Wave = Vec<i128>;

fn frequency(xs: &[V], n: usize) -> Result<Wave> {
    ensure!(xs.len() == n, "expected one frequency per angle");
    collect(xs.iter().map(small))
}

fn combine(a: &Wave, b: &Wave, sign: i128) -> Wave {
    a.iter().zip(b).map(|(x, y)| x + sign * y).collect()
}

fn degree(v: &V) -> Result<usize> {
    Ok(v.as_u64()
        .filter(|&k| k <= 32)
        .context("expected a fixed power from 0 to 32")? as usize)
}

// Bound support without relying on cancellations. The bit estimate bounds
// the common denominator and the sum of absolute integer coefficients.
// Every harmonic factor costs at least one bit, so even after products
// frequency magnitudes stay below 8192 * 10^30, within i128.
struct Shape {
    keys: Set<Wave>,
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
        ensure!(self.nodes <= 256, "trigonometric input too large");
        Ok(size * 101)
    }

    fn product(&mut self, a: &Shape, b: &Shape) -> Result<Shape> {
        ensure!(a.bits + b.bits <= 8192, "trigonometric product too large");
        self.work += a.keys.len() * b.keys.len();
        ensure!(self.work <= 512, "too many frequency products");
        let mut keys = Set::new();
        for x in &a.keys {
            for y in &b.keys {
                keys.insert(combine(x, y, 1));
                ensure!(keys.len() <= 32, "too many frequencies");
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
            "trigonometric expression too large"
        );
        let mut child = |p| self.expression(p, n, depth + 1);
        let unit = || Set::from([vec![0; n]]);
        let shape = match op(e) {
            Ok(("sin" | "cos", xs)) => {
                let k = frequency(xs, n)?;
                Shape {
                    keys: Set::from([k.iter().map(|x| -x).collect(), k]),
                    bits: 2,
                }
            }
            Ok(("neg", [p])) => child(p)?,
            Ok(("add" | "sub", [p, q])) => {
                let mut a = child(p)?;
                let b = child(q)?;
                a.keys.extend(b.keys);
                a.bits += b.bits + 1;
                a
            }
            Ok(("mul", [p, q])) => {
                let (a, b) = (child(p)?, child(q)?);
                self.product(&a, &b)?
            }
            Ok(("pow", [p, k])) => {
                let a = child(p)?;
                let mut b = Shape {
                    keys: unit(),
                    bits: 1,
                };
                for _ in 0..degree(k)? {
                    b = self.product(&a, &b)?;
                }
                b
            }
            _ => Shape {
                keys: unit(),
                bits: self.scalar(e)?,
            },
        };
        ensure!(
            shape.bits <= 8192 && shape.keys.len() <= 32,
            "trigonometric expansion too large"
        );
        Ok(shape)
    }
}

fn validate(e: &V) -> Result<(usize, &V, &[V])> {
    let ("trigpoly", [d, p, qs @ ..]) = op(e)? else {
        bail!("expected an angle count and a trigonometric expression")
    };
    let n = d
        .as_u64()
        .filter(|&d| d <= 8)
        .context("expected 0 to 8 angles")? as usize;
    ensure!(qs.len() <= 64, "too many trigonometric queries");
    let mut budget = Budget::default();
    let source = budget.expression(p, n, 1)?;
    let mut rotations = 0;
    for q in qs {
        match op(q)? {
            ("identity" | "offset", [other]) => {
                let rhs = budget.expression(other, n, 1)?;
                ensure!(
                    source.bits + rhs.bits < 8192,
                    "trigonometric comparison too large"
                );
            }
            ("evaluate", xs) => {
                ensure!(xs.len() == n, "expected one point per angle");
                let mut bits = source.bits;
                for (i, pair) in xs.iter().enumerate() {
                    let ("circle", [c, s]) = op(pair)? else {
                        bail!("expected a cosine and sine")
                    };
                    let k = source
                        .keys
                        .iter()
                        .map(|w| w[i].abs())
                        .max()
                        .unwrap_or_default();
                    ensure!(k <= 40, "frequency too large to evaluate");
                    bits += k as usize * (budget.scalar(c)? + budget.scalar(s)? + 1);
                }
                ensure!(bits <= 8192, "trigonometric evaluation too large");
                rotations += source
                    .keys
                    .iter()
                    .flatten()
                    .map(|k| k.unsigned_abs() as usize)
                    .sum::<usize>();
                ensure!(rotations <= 4096, "too many rotations to evaluate");
            }
            _ => bail!("invalid trigonometric query"),
        }
    }
    Ok((n, p, qs))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    fn emit(e: &V, n: usize) -> Result<String> {
        let child = |p| emit(p, n);
        Ok(match op(e) {
            Ok((f @ ("sin" | "cos"), xs)) => format!(
                "(some (TrigIdentity.Expr.{f} (n := {n}) ⟨{:?}, by decide⟩))",
                frequency(xs, n)?
            ),
            Ok((f @ ("add" | "sub" | "mul"), [p, q])) => format!(
                "({}.bind (fun a => {}.map (TrigIdentity.Expr.{f} a)))",
                child(p)?,
                child(q)?
            ),
            Ok(("neg", [p])) => format!("({}.map TrigIdentity.Expr.neg)", child(p)?),
            Ok(("pow", [p, k])) => format!(
                "({}.map (fun a => TrigIdentity.Expr.pow a {}))",
                child(p)?,
                degree(k)?
            ),
            _ => format!(
                "({}.eval.map (TrigIdentity.Expr.const (n := {n})))",
                fractions::term(e, 1, &mut 0)?
            ),
        })
    }
    let (n, p, qs) = validate(e)?;
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            (name @ ("identity" | "offset"), [other]) => format!("(.{name} {})", emit(other, n)?),
            ("evaluate", xs) => {
                let pts = collect(xs.iter().map(|x| {
                    let es = collect(
                        op(x)?
                            .1
                            .iter()
                            .map(|t| Ok(format!("{}.eval", fractions::term(t, 1, &mut 0)?))),
                    )?;
                    Ok(format!("[{}]", es.join(", ")))
                }))?;
                format!("(.evaluate [{}])", pts.join(", "))
            }
            _ => bail!("invalid trigonometric query"),
        })
    }))?;
    Ok(format!(
        "(TrigIdentity.solve {n} {} [{}])",
        emit(p, n)?,
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    fn expression(e: &V, n: usize) -> Result<String> {
        let read = |p| expression(p, n);
        Ok(match op(e) {
            Ok((tag @ ("cos" | "sin"), ns)) => {
                let ks = collect(ns.iter().map(|v| Ok(int(v)?.to_string())))?;
                format!(
                    "(some (TrigIdentity.Expr.{tag} (n := {n}) ⟨[{}], by decide⟩))",
                    ks.join(", ")
                )
            }
            Ok((tag @ ("mul" | "add" | "sub"), [x, y])) => format!(
                "(Option.bind {} (fun u => Option.map (fun v => TrigIdentity.Expr.{tag} u v) {}))",
                read(x)?,
                read(y)?
            ),
            Ok(("neg", [x])) => format!("(Option.map TrigIdentity.Expr.neg {})", read(x)?),
            Ok(("pow", [x, d])) => format!(
                "(Option.map (fun u => TrigIdentity.Expr.pow u {}) {})",
                int(d)?,
                read(x)?
            ),
            _ => format!(
                "(Option.map (TrigIdentity.Expr.const (n := {n})) {})",
                reference::fraction(e)?
            ),
        })
    }
    let (n, source, requests) = validate(e)?;
    let mut qs = Vec::new();
    for q in requests {
        qs.push(match op(q)? {
            ("evaluate", coords) => {
                let pairs = collect(coords.iter().map(|v| reference::column(v, "circle")))?;
                format!("(.evaluate [{}])", pairs.join(", "))
            }
            ("identity", [x]) => format!("(.identity {})", expression(x, n)?),
            ("offset", [x]) => format!("(.offset {})", expression(x, n)?),
            _ => bail!("invalid trigonometric question"),
        });
    }
    Ok(format!(
        "(TrigIdentity.reading {n} {} [{}])",
        expression(source, n)?,
        qs.join(", ")
    ))
}

pub(crate) fn whole(x: i32) -> Fraction {
    Fraction(x.into(), Z::one())
}

pub(crate) fn neg(x: &Fraction) -> Fraction {
    Fraction(-&x.0, x.1.clone())
}

pub(crate) fn add(x: &Fraction, y: &Fraction) -> Fraction {
    Fraction::new(&x.0 * &y.1 + &y.0 * &x.1, &x.1 * &y.1).expect("positive denominator")
}

pub(crate) fn mul(x: &Fraction, y: &Fraction) -> Fraction {
    Fraction::new(&x.0 * &y.0, &x.1 * &y.1).expect("positive denominator")
}

// A positive leading frequency, with separate real cosine and sine amplitudes.
type Table = Map<(bool, Wave), Fraction>;

fn insert(table: &mut Table, sine: bool, mut k: Wave, mut c: Fraction) {
    match k.iter().find(|&&x| x != 0) {
        None if sine => return,
        Some(&x) if x < 0 => {
            k.iter_mut().for_each(|i| *i = -*i);
            if sine {
                c.0 = -c.0;
            }
        }
        _ => (),
    }
    let key = (sine, k);
    if let Some(old) = table.remove(&key) {
        c = add(&old, &c);
    }
    if !c.0.is_zero() {
        table.insert(key, c);
    }
}

fn product(a: &Table, b: &Table) -> Table {
    let mut out = Table::new();
    for ((s, k), x) in a {
        for ((t, l), y) in b {
            let c = mul(&mul(x, y), &Fraction(1.into(), 2.into()));
            let sine = s != t;
            let scale = |flip| if flip { neg(&c) } else { c.clone() };
            // 2 sin A sin B = cos(A-B) - cos(A+B).
            // 2 sin A cos B = sin(A+B) + sin(A-B).
            insert(&mut out, sine, combine(k, l, 1), scale(*s && *t));
            insert(&mut out, sine, combine(k, l, -1), scale(!s && *t));
        }
    }
    out
}

fn constant(n: usize, c: Fraction) -> Table {
    let mut out = Table::new();
    insert(&mut out, false, vec![0; n], c);
    out
}

pub(crate) fn expand(e: &V, n: usize) -> Result<Option<Table>> {
    let child = |p| expand(p, n);
    Ok(Some(match op(e) {
        Ok((tag @ ("cos" | "sin"), xs)) => {
            let mut out = Table::new();
            insert(&mut out, tag == "sin", frequency(xs, n)?, whole(1));
            out
        }
        Ok(("neg", [p])) => {
            let Some(mut out) = child(p)? else {
                return Ok(None);
            };
            for x in out.values_mut() {
                x.0 = -&x.0;
            }
            out
        }
        Ok((tag @ ("mul" | "add" | "sub"), [p, q])) => {
            let (Some(mut a), Some(b)) = (child(p)?, child(q)?) else {
                return Ok(None);
            };
            if tag == "mul" {
                product(&a, &b)
            } else {
                for ((sine, k), c) in b {
                    insert(&mut a, sine, k, if tag == "sub" { neg(&c) } else { c });
                }
                a
            }
        }
        Ok(("pow", [p, k])) => {
            let Some(a) = child(p)? else { return Ok(None) };
            let mut out = constant(n, whole(1));
            for _ in 0..degree(k)? {
                out = product(&out, &a);
            }
            out
        }
        _ => {
            let Some(x) = fractions::eval(e)? else {
                return Ok(None);
            };
            constant(n, x)
        }
    }))
}

fn evaluate(table: &Table, xs: &[V]) -> Result<Option<Fraction>> {
    let mut points = Vec::new();
    for x in xs {
        let (Some(c), Some(s)) = (fractions::eval(&x[1])?, fractions::eval(&x[2])?) else {
            return Ok(None);
        };
        if add(&mul(&c, &c), &mul(&s, &s)) != whole(1) {
            return Ok(None);
        }
        points.push((c, s));
    }
    let mut out = whole(0);
    for ((sine, k), v) in table {
        let (mut a, mut b) = (whole(1), whole(0));
        for (&freq, (c, s)) in k.iter().zip(&points) {
            let s = if freq < 0 { neg(s) } else { s.clone() };
            for _ in 0..freq.abs() {
                (a, b) = (
                    add(&mul(&a, c), &neg(&mul(&b, &s))),
                    add(&mul(&b, c), &mul(&a, &s)),
                );
            }
        }
        out = add(&out, &mul(v, if *sine { &b } else { &a }));
    }
    Ok(Some(out))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (n, p, qs) = validate(e)?;
    let Some(source) = expand(p, n)? else {
        return Ok(vec![]);
    };
    collect(qs.iter().map(|q| match op(q)? {
        ("identity", [x]) => Ok(expand(x, n)?.map(|t| whole(i32::from(source == t)))),
        ("offset", [x]) => {
            let Some(mut t) = expand(x, n)? else {
                return Ok(None);
            };
            let mut a = source.clone();
            let dc = (false, vec![0; n]);
            let u = a.remove(&dc).unwrap_or_else(|| whole(0));
            let v = t.remove(&dc).unwrap_or_else(|| whole(0));
            Ok((a == t).then(|| add(&u, &neg(&v))))
        }
        ("evaluate", xs) => evaluate(&source, xs),
        _ => bail!("invalid trigonometric query"),
    }))
}

#[cfg(test)]
mod tests;
