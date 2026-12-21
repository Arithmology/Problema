//! Definite integrals and anchored primitives of rational polynomials.
//! Candidate generation sums monomial moments on a common endpoint grid.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined results. integral(a,b,values(...)) integrates a polynomial from a to b with sign. primitive(c,t,values(...)) evaluates its antiderivative at t with value c at zero. Coefficients start with the constant term. Every operand of a result must be defined.";
pub(crate) const OPERATORS: &[&str] = &["integrals", "integral", "primitive"];

fn query(q: &V, depth: usize, size: &mut usize) -> Result<String> {
    *size += 1;
    ensure!(depth <= 8 && *size <= 127, "integral expression too large");
    Ok(match op(q)? {
        (op @ ("add" | "sub"), [x, y]) => format!(
            "(.{op} {} {})",
            query(x, depth + 1, size)?,
            query(y, depth + 1, size)?
        ),
        (name @ ("integral" | "primitive"), [a, b, p]) => {
            let ("values", cs) = op(p)? else {
                bail!("expected ascending coefficients")
            };
            ensure!(cs.len() <= 32, "degree above 31");
            let before = *size;
            let x = fractions::term(a, 1, size)?;
            let y = fractions::term(b, 1, size)?;
            ensure!(
                cs.len() * (*size - before) <= 192,
                "integral endpoints too large"
            );
            let coeffs = collect(
                cs.iter()
                    .map(|c| Ok(format!("{}.eval", fractions::term(c, 1, size)?))),
            )?;
            let method = if name == "integral" {
                "interval"
            } else {
                "anchored"
            };
            format!("(.{method} {x}.eval {y}.eval [{}])", coeffs.join(", "))
        }
        _ => bail!("invalid integral query"),
    })
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("integrals", qs) = op(e)? else {
        bail!("expected integrals")
    };
    ensure!(qs.len() <= 32, "at most 32 integral queries");
    let mut size = 0;
    let items = collect(qs.iter().map(|q| query(q, 1, &mut size)))?;
    Ok(format!("(Integral.solve [{}])", items.join(", ")))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    fn expression(q: &V) -> Result<String> {
        use reference::{column, fraction};
        Ok(match op(q)? {
            ("integral", [lo, hi, p]) => format!(
                "(.interval {} {} {})",
                fraction(lo)?,
                fraction(hi)?,
                column(p, "values")?
            ),
            ("primitive", [c, t, p]) => format!(
                "(.anchored {} {} {})",
                fraction(c)?,
                fraction(t)?,
                column(p, "values")?
            ),
            ("add", [x, y]) => format!("(.add {} {})", expression(x)?, expression(y)?),
            ("sub", [x, y]) => format!("(.sub {} {})", expression(x)?, expression(y)?),
            _ => bail!("unknown integral expression"),
        })
    }
    let ("integrals", qs) = op(e)? else {
        bail!("expected integrals")
    };
    let terms = collect(qs.iter().map(expression))?;
    Ok(format!("(Integral.reading [{}])", terms.join(", ")))
}

fn combine(x: Fraction, y: Fraction, subtract: bool) -> Result<Fraction> {
    let num = if subtract { -y.0 } else { y.0 };
    let r = Fraction::new(x.0 * &y.1 + num * &x.1, x.1 * y.1).context("invalid denominator")?;
    ensure!(
        r.0.bits() <= 8192 && r.1.bits() <= 8192,
        "integral too large"
    );
    Ok(r)
}

fn evaluate(q: &V) -> Result<Option<Fraction>> {
    match op(q)? {
        (op @ ("add" | "sub"), [x, y]) => {
            let (Some(a), Some(b)) = (evaluate(x)?, evaluate(y)?) else {
                return Ok(None);
            };
            Ok(Some(combine(a, b, op == "sub")?))
        }
        (name @ ("integral" | "primitive"), [x, y, p]) => {
            let ("values", cs) = op(p)? else {
                bail!("expected ascending coefficients")
            };
            let (Some(x), Some(b)) = (fractions::eval(x)?, fractions::eval(y)?) else {
                return Ok(None);
            };
            let zero = Fraction(Z::zero(), Z::one());
            let (a, mut sum) = if name == "integral" {
                (x, zero)
            } else {
                (zero, x)
            };
            let d = a.1.lcm(&b.1);
            let left = a.0 * (&d / a.1);
            let right = b.0 * (&d / b.1);
            for (i, c) in cs.iter().enumerate() {
                let Some(v) = fractions::eval(c)? else {
                    return Ok(None);
                };
                if !v.0.is_zero() {
                    let k = (i + 1) as u32;
                    let moment = Fraction(v.0 * (right.pow(k) - left.pow(k)), v.1 * k * d.pow(k));
                    sum = combine(sum, moment, false)?;
                }
            }
            Ok(Some(sum))
        }
        _ => bail!("unknown integral expression"),
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("integrals", qs) = op(e)? else {
        bail!("expected integrals")
    };
    collect(qs.iter().map(evaluate))
}

#[cfg(test)]
mod tests;
