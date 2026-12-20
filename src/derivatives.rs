//! Rational polynomial calculus. Rust evaluates differentiated monomials.
//! Lean determines local signs by translating the original polynomial.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined rational polynomial results. Coefficients start with the constant term and must all be defined. differentiate(k,a) gives the order k derivative at a, with order zero giving the polynomial. tangent(a,b) gives the height at b of the line tangent to the graph at a. stationary lists rational stationary points unless the polynomial is constant. minima and maxima list rational strict local extrema by location. minvalues and maxvalues give their values.";
pub(crate) const OPERATORS: &[&str] = &[
    "derivatives",
    "differentiate",
    "tangent",
    "stationary",
    "minima",
    "maxima",
    "minvalues",
    "maxvalues",
];

fn order(n: &V) -> Result<usize> {
    let n = small(n)?;
    ensure!((0..=32).contains(&n), "expected a fixed order from 0 to 32");
    Ok(n as usize)
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("derivatives", [p, qs @ ..]) = op(e)? else {
        bail!("expected a polynomial and derivative queries")
    };
    let ("values", cs) = op(p)? else {
        bail!("expected ascending coefficients")
    };
    ensure!(cs.len() <= 17, "degree above 16");
    ensure!(qs.len() <= 16, "at most 16 derivative queries");
    let mut nodes = 0;
    let mut scalar = |x| Ok(format!("{}.eval", fractions::term(x, 1, &mut nodes)?));
    let coefficients = collect(cs.iter().map(&mut scalar))?.join(", ");
    let mut queries = Vec::new();
    for q in qs {
        queries.push(match op(q)? {
            ("differentiate", [n, x]) => format!(".differentiate {} {}", order(n)?, scalar(x)?),
            ("tangent", [x, y]) => format!(".tangent {} {}", scalar(x)?, scalar(y)?),
            ("stationary", []) => ".stationary".to_owned(),
            (name @ ("minima" | "maxima" | "minvalues" | "maxvalues"), []) => format!(
                ".extrema {} {}",
                name.starts_with("min"),
                name.ends_with("values")
            ),
            _ => bail!("invalid derivative query"),
        });
    }
    Ok(format!(
        "(Derivative.solve [{coefficients}] [{}])",
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::{column, fraction};
    let ("derivatives", [poly, queries @ ..]) = op(e)? else {
        bail!("missing polynomial")
    };
    let rows = collect(queries.iter().map(|q| {
        Ok(match op(q)? {
            ("differentiate", [k, a]) => format!(".differentiate {} {}", order(k)?, fraction(a)?),
            ("tangent", [a, b]) => format!(".tangent {} {}", fraction(a)?, fraction(b)?),
            ("stationary", []) => ".stationary".into(),
            ("minima", []) => ".extrema true false".into(),
            ("maxima", []) => ".extrema false false".into(),
            ("minvalues", []) => ".extrema true true".into(),
            ("maxvalues", []) => ".extrema false true".into(),
            _ => bail!("unknown derivative operation"),
        })
    }))?;
    Ok(format!(
        "(Derivative.reading {} [{}])",
        column(poly, "values")?,
        rows.join(", ")
    ))
}

fn reduced(n: Z, d: Z) -> Result<Fraction> {
    let v = Fraction::new(n, d).context("invalid derivative denominator")?;
    ensure!(
        v.0.bits() <= 8192 && v.1.bits() <= 8192,
        "derivative result too large"
    );
    Ok(v)
}

// Sum c_i (i)_k x^(i-k) over one common denominator.
fn at(cs: &[Fraction], k: usize, x: &Fraction) -> Result<Fraction> {
    let degree = cs.len().saturating_sub(1);
    let common = cs.iter().skip(k).fold(Z::one(), |d, c| d.lcm(&c.1));
    let mut n = Z::zero();
    for (i, c) in cs.iter().enumerate().skip(k) {
        let factor = (i - k + 1..=i).fold(Z::one(), |v, j| v * j);
        n += &c.0
            * (&common / &c.1)
            * factor
            * x.0.pow((i - k) as u32)
            * x.1.pow((degree - i) as u32);
    }
    reduced(n, common * x.1.pow(degree.saturating_sub(k) as u32))
}

fn tangent(cs: &[Fraction], a: &Fraction, b: &Fraction) -> Result<Fraction> {
    let v = at(cs, 0, a)?;
    let slope = at(cs, 1, a)?;
    let delta = &b.0 * &a.1 - &a.0 * &b.1;
    let d = &a.1 * &b.1 * slope.1;
    reduced(v.0 * &d + slope.0 * delta * &v.1, v.1 * d)
}

// The first nonzero derivative at a stationary point determines whether
// it is a strict local minimum, a strict local maximum or neither.
fn turning(cs: &[Fraction], x: &Fraction) -> Result<Option<bool>> {
    for k in 2..cs.len() {
        let n = at(cs, k, x)?.0;
        if !n.is_zero() {
            return Ok(k.is_multiple_of(2).then_some(n.is_positive()));
        }
    }
    Ok(None)
}

// Only location and extremum queries need the divisor search.
fn stationary(terms: &[V]) -> Result<Vec<Fraction>> {
    let mut d = vec![j!("values")];
    d.extend(
        terms
            .iter()
            .enumerate()
            .skip(1)
            .map(|(i, c)| j!(["mul", i, c])),
    );
    Ok(polyroots::values(&j!(["polyroots", ["rational", d]]))?
        .into_iter()
        .flatten()
        .collect())
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("derivatives", [p, qs @ ..]) = op(e)? else {
        bail!("missing polynomial")
    };
    let ("values", terms) = op(p)? else {
        bail!("expected coefficients")
    };
    let row: Option<Vec<_>> = terms.iter().map(fractions::eval).collect::<Result<_>>()?;
    let Some(cs) = row else { return Ok(vec![]) };
    let mut out = vec![];
    let mut points = None;
    for q in qs {
        match op(q)? {
            ("differentiate", [n, x]) => {
                let k = order(n)?;
                out.push(fractions::eval(x)?.map(|t| at(&cs, k, &t)).transpose()?);
            }
            ("tangent", [a, b]) => {
                out.push(match (fractions::eval(a)?, fractions::eval(b)?) {
                    (Some(x), Some(y)) => Some(tangent(&cs, &x, &y)?),
                    _ => None,
                });
            }
            (kind @ ("stationary" | "minima" | "maxima" | "minvalues" | "maxvalues"), []) => {
                let roots = match &points {
                    Some(xs) => xs,
                    None => points.insert(stationary(terms)?),
                };
                for x in roots {
                    if kind == "stationary" {
                        out.push(Some(x.clone()));
                    } else if turning(&cs, x)? == Some(matches!(kind, "minima" | "minvalues")) {
                        out.push(Some(if matches!(kind, "minvalues" | "maxvalues") {
                            at(&cs, 0, x)?
                        } else {
                            x.clone()
                        }));
                    }
                }
            }
            _ => bail!("invalid derivative query"),
        }
    }
    Ok(out)
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests;
