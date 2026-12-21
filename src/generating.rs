//! Ordinary generating functions. Rust multiplies by distributing terms
//! and divides by eliminating leading terms from a residual polynomial.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct requested coefficients of the ordinary generating function. Read each series from its constant term upward and fill higher degrees with zero. Every input coefficient must be defined. Every divisor must have nonzero constant term.";
pub(crate) const OPERATORS: &[&str] = &["generating", "series", "coefficients"];

fn exponent(k: &V) -> Result<usize> {
    let n = k
        .as_u64()
        .filter(|&n| n <= 64)
        .context("expected a fixed exponent from 0 to 64")?;
    Ok(n as usize)
}

fn degrees(v: &V) -> Result<Vec<usize>> {
    let ("coefficients", xs) = op(v)? else {
        bail!("expected coefficient degrees")
    };
    ensure!(xs.len() <= 64, "at most 64 coefficient requests");
    collect(xs.iter().map(|d| {
        let n = d
            .as_u64()
            .filter(|&n| n <= 128)
            .context("expected a fixed degree from 0 to 128")?;
        Ok(n as usize)
    }))
}

#[derive(Default)]
struct Budget {
    nodes: usize,
    operations: usize,
}

impl Budget {
    fn compile(&mut self, e: &V, depth: usize, copies: usize) -> Result<String> {
        self.nodes += 1;
        ensure!(
            depth <= 12 && self.nodes <= 256,
            "generating function too large"
        );
        ensure!(copies <= 64, "nested power exceeds 64 factors");
        Ok(match op(e)? {
            ("series", xs) => {
                ensure!(xs.len() <= 64, "at most 64 coefficients per series");
                let mut count = 0;
                let terms = collect(xs.iter().map(|x| fractions::term(x, 1, &mut count)))?;
                self.nodes += count;
                ensure!(self.nodes <= 256, "generating function too large");
                format!(
                    "(Generating.Expr.series ([{}].map Fraction.Term.eval))",
                    terms.join(", ")
                )
            }
            ("pow", [x, k]) => {
                let k = exponent(k)?;
                self.operations += k;
                let a = self.compile(x, depth + 1, copies * k.max(1))?;
                format!("(Generating.Expr.pow {a} {k})")
            }
            (tag @ ("add" | "sub" | "mul" | "div"), [x, y]) => {
                self.operations += 1;
                let f = match tag {
                    "add" => "combine (· + ·)",
                    "sub" => "combine (· - ·)",
                    "mul" => "mul",
                    _ => "div",
                };
                let a = self.compile(x, depth + 1, copies)?;
                let b = self.compile(y, depth + 1, copies)?;
                format!("(Generating.Expr.{f} {a} {b})")
            }
            _ => bail!("invalid generating function"),
        })
    }
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("generating", [expr, queries]) = op(e)? else {
        bail!("expected a generating function and coefficient requests")
    };
    let ds = degrees(queries)?;
    let n = ds.iter().max().copied().unwrap_or(0) + 1;
    let mut budget = Budget::default();
    let code = budget.compile(expr, 1, 1)?;
    // Bound the truncated work before either kernel sees the expression,
    // even when a family has symbolic coefficients.
    ensure!(
        budget.operations * n * n <= 129 * 129,
        "coefficient calculation too large"
    );
    Ok(format!("(Generating.solve {code} {ds:?})"))
}

// Read the validated sentence anew. Only fixed literal degrees and powers
// enter the syntax. Scalar expressions use the reference arithmetic.
pub(crate) fn reading(e: &V) -> Result<String> {
    fn read_series(v: &V) -> Result<String> {
        Ok(match op(v)? {
            ("series", _) => format!("(.series {})", reference::column(v, "series")?),
            ("pow", [base, exp]) => format!("(.pow {} {})", read_series(base)?, exponent(exp)?),
            (op @ ("add" | "sub" | "mul" | "div"), [a, b]) => {
                let method = match op {
                    "add" => "combine (fun x y => x+y)",
                    "sub" => "combine (fun x y => x-y)",
                    "mul" => "mul",
                    _ => "div",
                };
                format!("(.{method} {} {})", read_series(a)?, read_series(b)?)
            }
            _ => bail!("invalid series expression"),
        })
    }
    let ("generating", [f, queries]) = op(e)? else {
        bail!("missing generating function or degrees")
    };
    let ("coefficients", indices) = op(queries)? else {
        bail!("expected coefficient indices")
    };
    let indices = collect(indices.iter().map(|i| i.as_u64().context("missing degree")))?;
    Ok(format!(
        "(Generating.reading {} {indices:?})",
        read_series(f)?
    ))
}

fn checked(n: Z, d: Z) -> Result<Fraction> {
    let q = Fraction::new(n, d).context("invalid coefficient denominator")?;
    ensure!(
        q.0.bits() <= 8192 && q.1.bits() <= 8192,
        "coefficient too large"
    );
    Ok(q)
}

fn add(x: &Fraction, y: &Fraction, subtract: bool) -> Result<Fraction> {
    let a = &x.0 * &y.1;
    let b = &x.1 * &y.0;
    checked(if subtract { a - b } else { a + b }, &x.1 * &y.1)
}

fn accumulate(out: &mut [Fraction], xs: &[Fraction], k: &Fraction, subtract: bool) -> Result<()> {
    if !k.0.is_zero() {
        for (r, x) in out.iter_mut().zip(xs) {
            if !x.0.is_zero() {
                let t = checked(&k.0 * &x.0, &k.1 * &x.1)?;
                *r = add(r, &t, subtract)?;
            }
        }
    }
    Ok(())
}

fn product(a: &[Fraction], b: &[Fraction]) -> Result<Vec<Fraction>> {
    let mut out = vec![Fraction(Z::zero(), Z::one()); a.len()];
    for (i, k) in a.iter().enumerate() {
        accumulate(&mut out[i..], b, k, false)?;
    }
    Ok(out)
}

pub(crate) fn evaluate(e: &V, n: usize) -> Result<Option<Vec<Fraction>>> {
    Ok(Some(match op(e)? {
        ("series", xs) => {
            let mut row = vec![Fraction(Z::zero(), Z::one()); n];
            for (i, t) in xs.iter().enumerate() {
                let Some(x) = fractions::eval(t)? else {
                    return Ok(None);
                };
                if i < n {
                    row[i] = x;
                }
            }
            row
        }
        ("pow", [x, k]) => {
            let Some(base) = evaluate(x, n)? else {
                return Ok(None);
            };
            let mut out = vec![Fraction(Z::zero(), Z::one()); n];
            out[0].0 = Z::one();
            for _ in 0..exponent(k)? {
                out = product(&base, &out)?;
            }
            out
        }
        (tag, [x, y]) => {
            let (Some(mut a), Some(b)) = (evaluate(x, n)?, evaluate(y, n)?) else {
                return Ok(None);
            };
            match tag {
                "add" | "sub" => collect(a.iter().zip(&b).map(|(x, y)| add(x, y, tag == "sub")))?,
                "mul" => product(&a, &b)?,
                "div" => {
                    let lead = &b[0];
                    if lead.0.is_zero() {
                        return Ok(None);
                    }
                    for i in 0..n {
                        let c = checked(&a[i].0 * &lead.1, &a[i].1 * &lead.0)?;
                        accumulate(&mut a[i + 1..], &b[1..], &c, true)?;
                        a[i] = c;
                    }
                    a
                }
                _ => bail!("invalid series operation"),
            }
        }
        _ => bail!("invalid series"),
    }))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("generating", [expr, queries]) = op(e)? else {
        bail!("missing generating function or degrees")
    };
    let ds = degrees(queries)?;
    let n = ds.iter().max().copied().unwrap_or(0) + 1;
    let result = evaluate(expr, n)?;
    Ok(ds
        .iter()
        .map(|&i| result.as_ref().map(|xs| xs[i].clone()))
        .collect())
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests;
