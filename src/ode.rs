//! Polynomial ODEs. Solve for derivatives at zero by triangular substitution.
//! Lean instead integrates and corrects ordinary power coefficients.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined observations of a rational polynomial y. Start with y. For the current derivative f, pin(a,u) sets f(a) = u and advances one derivative. ends(a,u,b,v) sets f(a) = u and f(b) = v at distinct points and advances two derivatives. The final derivative equals the polynomial in values, constant coefficient first. An undefined coefficient or condition, or coincident points within ends, gives no observations. An undefined query argument omits that observation. differentiate(k,t) evaluates derivative k of y at t, starting at zero for y. integral(a,b) integrates y from a to b with sign.";
pub(crate) const OPERATORS: &[&str] = &[
    "ode",
    "conditions",
    "pin",
    "ends",
    "differentiate",
    "integral",
];

fn order(k: &V) -> Result<usize> {
    let n = small(k)?;
    ensure!((0..=32).contains(&n), "expected a fixed order from 0 to 32");
    Ok(n as usize)
}

pub(crate) fn width(block: &V) -> Result<usize> {
    match op(block)? {
        ("pin", [_, _]) => Ok(1),
        ("ends", [_, _, _, _]) => Ok(2),
        _ => bail!("expected a pin or two endpoint values"),
    }
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("ode", [p, ks, qs @ ..]) = op(e)? else {
        bail!("expected an ODE with forcing and conditions")
    };
    let (("values", cs), ("conditions", bs)) = (op(p)?, op(ks)?) else {
        bail!("expected ascending coefficients and conditions")
    };
    ensure!(cs.len() <= 17, "forcing degree above 16");
    ensure!(
        (1..=12).contains(&bs.len()),
        "expected 1 to 12 condition blocks"
    );
    let n = bs.iter().map(width).sum::<Result<usize>>()?;
    ensure!(n <= 12, "differential order above 12");
    ensure!(qs.len() <= 16, "at most 16 observations");
    let mut nodes = 0;
    let mut scalar = |x, point: bool| {
        let start = nodes;
        let term = fractions::term(x, 1, &mut nodes)?;
        ensure!(
            !point || (cs.len() + n) * (nodes - start) <= 192,
            "ODE evaluation point too large"
        );
        Ok(format!("{term}.eval"))
    };
    let coefficients = collect(cs.iter().map(|x| scalar(x, false)))?;
    let data = collect(bs.iter().map(|b| {
        let (tag, xs) = op(b)?;
        let args = collect(xs.iter().enumerate().map(|(i, x)| scalar(x, i % 2 == 0)))?;
        // Width validation above admits exactly pin and ends.
        Ok(format!("(ODE.{tag} {})", args.join(" ")))
    }))?;
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("differentiate", [k, x]) => format!("(.jet {} {})", order(k)?, scalar(x, true)?),
            ("integral", [a, b]) => {
                format!("(.integral {} {})", scalar(a, true)?, scalar(b, true)?)
            }
            _ => bail!("invalid ODE observation"),
        })
    }))?;
    Ok(format!(
        "(ODE.solve [{}] [{}] [{}])",
        coefficients.join(", "),
        data.join(", "),
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::{column, fraction};
    let ("ode", [forcing, conditions, qs @ ..]) = op(e)? else {
        bail!("missing forcing or conditions")
    };
    let ("conditions", blocks) = op(conditions)? else {
        bail!("missing conditions")
    };
    let mut data = vec![];
    for block in blocks {
        data.push(match op(block)? {
            ("pin", [a, u]) => format!("(ODE.pin {} {})", fraction(a)?, fraction(u)?),
            ("ends", [a, u, b, v]) => format!(
                "(ODE.ends {} {} {} {})",
                fraction(a)?,
                fraction(u)?,
                fraction(b)?,
                fraction(v)?
            ),
            _ => bail!("invalid boundary data"),
        });
    }
    let mut readings = vec![];
    for q in qs {
        readings.push(match op(q)? {
            ("differentiate", [k, t]) => format!("(.jet {} {})", order(k)?, fraction(t)?),
            ("integral", [a, b]) => format!("(.integral {} {})", fraction(a)?, fraction(b)?),
            _ => bail!("invalid observation"),
        });
    }
    Ok(format!(
        "(ODE.reading {} [{}] [{}])",
        column(forcing, "values")?,
        data.join(", "),
        readings.join(", ")
    ))
}

fn reduced(num: Z, den: Z) -> Result<Fraction> {
    let v = Fraction::new(num, den).context("zero ODE denominator")?;
    ensure!(
        v.0.bits() <= 8192 && v.1.bits() <= 8192,
        "ODE result too large"
    );
    Ok(v)
}

fn sub(a: &Fraction, b: &Fraction) -> Result<Fraction> {
    reduced(&a.0 * &b.1 - &b.0 * &a.1, &a.1 * &b.1)
}

// The vector contains y^(i)(0). A suffix represents the derivative of
// the corresponding order. Evaluate sum d_i x^i / i! from high to low.
fn at(ds: &[Fraction], x: &Fraction) -> Result<Fraction> {
    let mut v = Fraction(Z::zero(), Z::one());
    for (i, c) in ds.iter().enumerate().rev() {
        let den = &x.1 * v.1 * (i + 1);
        v = reduced(&c.0 * &den + &c.1 * &x.0 * v.0, &c.1 * den)?;
    }
    Ok(v)
}

fn column(row: &V) -> Result<Option<Vec<Fraction>>> {
    op(row)?.1.iter().map(fractions::eval).collect()
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("ode", [p, ks, qs @ ..]) = op(e)? else {
        bail!("missing ODE data")
    };
    let ("conditions", bs) = op(ks)? else {
        bail!("expected conditions")
    };
    let Some(forcing) = column(p)? else {
        return Ok(vec![]);
    };
    let mut k = bs.iter().map(width).sum::<Result<usize>>()?;
    // Reserve derivative -1 for a primitive with value zero at zero.
    let mut ds = vec![Fraction(Z::zero(), Z::one()); k + 1];
    let mut factorial = Z::one();
    for (i, c) in forcing.into_iter().enumerate() {
        ds.push(reduced(c.0 * &factorial, c.1)?);
        factorial *= i + 1;
    }
    for block in bs.iter().rev() {
        let Some(xs) = column(block)? else {
            return Ok(vec![]);
        };
        k -= width(block)?;
        let tail = &mut ds[k + 1..];
        let [a, u, rest @ ..] = xs.as_slice() else {
            bail!("missing condition")
        };
        if let [b, v] = rest {
            if a == b {
                return Ok(vec![]);
            };
            let lo = sub(u, &at(tail, a)?)?;
            let hi = sub(v, &at(tail, b)?)?;
            let dy = sub(&hi, &lo)?;
            let dx = sub(b, a)?;
            tail[1] = reduced(dy.0 * dx.1, dy.1 * dx.0)?;
        }
        tail[0] = sub(u, &at(tail, a)?)?;
    }
    collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("differentiate", [k, t]) => {
                let Some(x) = fractions::eval(t)? else {
                    return Ok(None);
                };
                let derivative = ds.get(order(k)? + 1..).unwrap_or_default();
                Some(at(derivative, &x)?)
            }
            ("integral", [a, b]) => {
                let (Some(a), Some(b)) = (fractions::eval(a)?, fractions::eval(b)?) else {
                    return Ok(None);
                };
                Some(sub(&at(&ds, &b)?, &at(&ds, &a)?)?)
            }
            _ => bail!("invalid ODE query"),
        })
    }))
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests;
