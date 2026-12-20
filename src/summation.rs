//! Finite sums on arithmetic grids. Lean changes polynomial basis.
//! Rust takes differences of integer-scaled samples.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined finite sums. Sum the first n terms from i = 0. powers(a,h,values(...)) uses ascending coefficients at a + h times i. geometric(q,a,h,values(...)) multiplies by q to the power i. delta takes the next term minus the current one. Each sum requires all its scalars to be defined.";
pub(crate) const OPERATORS: &[&str] = &["summation", "powers", "geometric", "delta"];

fn length(n: &V) -> Result<i128> {
    let n = small(n)?;
    ensure!(n >= 0, "expected a fixed nonnegative length");
    Ok(n)
}

fn series(e: &V, n: i128, depth: usize, nodes: &mut usize) -> Result<String> {
    *nodes += 1;
    ensure!(depth <= 8 && *nodes <= 127, "summation too large");
    let child = |s, nodes: &mut usize| series(s, n, depth + 1, nodes);
    Ok(match op(e)? {
        ("powers", [a, h, cs]) | ("geometric", [_, a, h, cs]) => {
            let ("values", coefficients) = op(cs)? else {
                bail!("expected ascending coefficients")
            };
            ensure!(coefficients.len() <= 13, "degree above twelve");
            let ratio = if e[0] == "geometric" {
                ensure!(n <= 64, "geometric length above 64");
                let before = *nodes;
                let q = fractions::term(&e[1], 1, nodes)?;
                ensure!(
                    n as usize * (*nodes - before) <= 192,
                    "geometric power too large"
                );
                format!("{q}.eval")
            } else {
                "(some 1)".to_owned()
            };
            let mut scalar = |x| Ok(format!("{}.eval", fractions::term(x, 1, nodes)?));
            let (start, step) = (scalar(a)?, scalar(h)?);
            let cs = collect(coefficients.iter().map(scalar))?.join(", ");
            format!("(Summation.grid {start} {step} {ratio} [{cs}])")
        }
        ("delta", [s]) => format!("(Summation.delta {})", child(s, nodes)?),
        (name @ ("add" | "sub"), [x, y]) => format!(
            "(Summation.{name} {} {})",
            child(x, nodes)?,
            child(y, nodes)?
        ),
        _ => bail!("invalid summand"),
    })
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("summation", qs) = op(e)? else {
        bail!("expected finite sums")
    };
    ensure!(qs.len() <= 32, "at most 32 sums");
    let mut nodes = 0;
    let queries = collect(qs.iter().map(|q| {
        let ("sum", [n, s]) = op(q)? else {
            bail!("expected a length and summand")
        };
        let n = length(n)?;
        Ok(format!("({n}, {})", series(s, n, 1, &mut nodes)?))
    }))?;
    Ok(format!("(Summation.solve [{}])", queries.join(", ")))
}

// Compile the displayed operands directly, including partial scalars.
pub(crate) fn reading(e: &V) -> Result<String> {
    fn sequence(v: &V) -> Result<String> {
        use reference::{column, fraction};
        Ok(match op(v)? {
            ("powers", [x, d, p]) => format!(
                "(Summation.grid {} {} (some 1) {})",
                fraction(x)?,
                fraction(d)?,
                column(p, "values")?
            ),
            ("geometric", [q, x, d, p]) => format!(
                "(Summation.grid {} {} {} {})",
                fraction(x)?,
                fraction(d)?,
                fraction(q)?,
                column(p, "values")?
            ),
            ("delta", [s]) => format!("(Summation.delta {})", sequence(s)?),
            ("add", [x, y]) => format!("(Summation.add {} {})", sequence(x)?, sequence(y)?),
            ("sub", [x, y]) => format!("(Summation.sub {} {})", sequence(x)?, sequence(y)?),
            _ => bail!("unknown sequence"),
        })
    }
    let ("summation", qs) = op(e)? else {
        bail!("expected finite sums")
    };
    let mut items = Vec::new();
    for q in qs {
        let ("sum", [n, s]) = op(q)? else {
            bail!("expected a finite sum")
        };
        items.push(format!("({}, {})", length(n)?, sequence(s)?));
    }
    Ok(format!("(Summation.reading [{}])", items.join(", ")))
}

fn ratio(num: Z, den: Z) -> Result<Option<Fraction>> {
    let v = Fraction::new(num, den).context("invalid sum denominator")?;
    ensure!(v.0.bits() <= 8192 && v.1.bits() <= 8192, "sum too large");
    Ok(Some(v))
}

// The samples share one denominator. Fit the forward
// differences from deg(P)+1 samples, regardless of the interval length.
fn polynomial(n: i128, mut row: Vec<Z>) -> Z {
    let mut sum = Z::zero();
    let mut binomial = Z::one();
    for k in 0..row.len() {
        binomial = binomial * (n - k as i128) / (k + 1);
        sum += &row[0] * &binomial;
        for i in 1..row.len() {
            row[i - 1] = &row[i] - &row[i - 1];
        }
        row.pop();
    }
    sum
}

// A difference needs two endpoint values. Every other query needs a prefix sum.
fn evaluate(e: &V, n: i128, point: bool) -> Result<Option<Fraction>> {
    let (name, args) = op(e)?;
    match (name, args) {
        ("add" | "sub", [x, y]) => {
            let (Some(a), Some(b)) = (evaluate(x, n, point)?, evaluate(y, n, point)?) else {
                return Ok(None);
            };
            let t = if name == "add" { b.0 } else { -b.0 };
            ratio(a.0 * &b.1 + t * &a.1, a.1 * b.1)
        }
        ("delta", [s]) => {
            let (lo, hi) = if point { (n, n + 1) } else { (0, n) };
            let (Some(a), Some(b)) = (evaluate(s, hi, true)?, evaluate(s, lo, true)?) else {
                return Ok(None);
            };
            ratio(a.0 * &b.1 - b.0 * &a.1, a.1 * b.1)
        }
        ("powers", [x, d, p]) | ("geometric", [_, x, d, p]) => {
            let (Some(a), Some(h)) = (fractions::eval(x)?, fractions::eval(d)?) else {
                return Ok(None);
            };
            let q = if name == "geometric" {
                ensure!((0..=72).contains(&n), "geometric power too large");
                let Some(v) = fractions::eval(&e[1])? else {
                    return Ok(None);
                };
                Some(v)
            } else {
                None
            };
            let ("values", coefficients) = op(p)? else {
                bail!("invalid polynomial")
            };
            let Some(cs) = collect(coefficients.iter().map(fractions::eval))?
                .into_iter()
                .collect::<Option<Vec<_>>>()
            else {
                return Ok(None);
            };
            // Clear denominators in the grid and the coefficients independently.
            let grid = a.1.lcm(&h.1);
            let start = a.0 * (&grid / a.1);
            let step = h.0 * (&grid / h.1);
            let common = cs.iter().fold(Z::one(), |d, c| d.lcm(&c.1));
            let degree = cs.len().saturating_sub(1);
            let scaled: Vec<_> = cs
                .iter()
                .enumerate()
                .map(|(i, c)| &c.0 * (&common / &c.1) * grid.pow((degree - i) as u32))
                .collect();
            let den = common * grid.pow(degree as u32);
            let sample = |i: i128| {
                let x = &start + &step * i;
                scaled.iter().rev().fold(Z::zero(), |acc, c| acc * &x + c)
            };
            match (point, q) {
                (true, None) => ratio(sample(n), den),
                (true, Some(q)) => ratio(sample(n) * q.0.pow(n as u32), den * q.1.pow(n as u32)),
                (false, None) => ratio(
                    polynomial(n, (0..scaled.len()).map(|i| sample(i as i128)).collect()),
                    den,
                ),
                (false, Some(q)) => {
                    let mut num = Z::zero();
                    let mut power = Z::one();
                    for i in 0..n {
                        num = num * &q.1 + sample(i) * &power;
                        power *= &q.0;
                    }
                    ratio(num, den * q.1.pow((n as u32).saturating_sub(1)))
                }
            }
        }
        _ => bail!("invalid sequence"),
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("summation", qs) = op(e)? else {
        bail!("expected finite sums")
    };
    collect(qs.iter().map(|q| {
        let ("sum", [n, s]) = op(q)? else {
            bail!("invalid finite sum")
        };
        evaluate(s, length(n)?, false)
    }))
}

#[cfg(test)]
mod tests;
