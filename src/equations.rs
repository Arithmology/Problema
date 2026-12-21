//! Rational equations in one variable. Search using integer convolutions,
//! then compare both partial quotients at each candidate.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined equation results. Each query equates two quotients over(numerator, denominator). Each values list starts with the constant coefficient. A solution must leave both original denominators nonzero. Rational and integral list all solutions over the rationals and integers respectively when finite. Infinite gives 1 for infinitely many rational solutions and 0 otherwise. A query with an undefined coefficient gives no results.";
pub(crate) const OPERATORS: &[&str] = &["equations", "over", "rational", "integral", "infinite"];

fn coefficients(v: &V) -> Result<&[V]> {
    let ("values", cs) = op(v)? else {
        bail!("expected ascending coefficients")
    };
    ensure!(cs.len() <= 17, "equation degree above 16");
    Ok(cs)
}

pub(crate) fn operands(v: &V) -> Result<(&str, [&[V]; 4])> {
    let (kind @ ("rational" | "integral" | "infinite"), [left, right]) = op(v)? else {
        bail!("expected an equation between two quotients")
    };
    let (("over", [a, b]), ("over", [c, d])) = (op(left)?, op(right)?) else {
        bail!("expected over with numerator and denominator")
    };
    Ok((
        kind,
        [
            coefficients(a)?,
            coefficients(b)?,
            coefficients(c)?,
            coefficients(d)?,
        ],
    ))
}

fn queries(e: &V) -> Result<&[V]> {
    let ("equations", qs) = op(e)? else {
        bail!("expected equations")
    };
    ensure!(qs.len() <= 8, "at most eight equations");
    Ok(qs)
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let qs = queries(e)?;
    let mut nodes = 0;
    let mut products = 0;
    let rows = collect(qs.iter().map(|q| {
        let (kind, [a, b, c, d]) = operands(q)?;
        products += a.len() * d.len() + c.len() * b.len();
        ensure!(products <= 640, "too many equation coefficient products");
        let cols = collect([a, b, c, d].iter().map(|cs| {
            let terms = collect(cs.iter().map(|t| fractions::term(t, 1, &mut nodes)))?;
            Ok(format!("[{}].map Fraction.Term.eval", terms.join(", ")))
        }))?;
        Ok(format!("(.{kind}, ⟨{}⟩)", cols.join(", ")))
    }))?;
    Ok(format!("(Equation.solve [{}])", rows.join(", ")))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let ("equations", queries) = op(e)? else {
        bail!("expected equations")
    };
    let side = |v| -> Result<String> {
        let ("over", [p, q]) = op(v)? else {
            bail!("invalid quotient")
        };
        Ok(format!(
            "{}, {}",
            reference::column(p, "values")?,
            reference::column(q, "values")?
        ))
    };
    let mut rows = vec![];
    for q in queries {
        let (kind, lhs, rhs) = match op(q)? {
            ("rational", [l, r]) => (".rational", l, r),
            ("integral", [l, r]) => (".integral", l, r),
            ("infinite", [l, r]) => (".infinite", l, r),
            _ => bail!("invalid rational equation"),
        };
        rows.push(format!("({kind}, ⟨{}, {}⟩)", side(lhs)?, side(rhs)?));
    }
    Ok(format!("(Equation.reading [{}])", rows.join(", ")))
}

pub(crate) fn convolution(p: &[Z], q: &[Z], subtract: bool, out: &mut Vec<Z>) {
    if p.is_empty() {
        return;
    }
    let n = p.len() + q.len().saturating_sub(1);
    out.resize(n.max(out.len()), Z::zero());
    for (i, u) in p.iter().enumerate() {
        for (j, v) in q.iter().enumerate() {
            if subtract {
                out[i + j] -= u * v;
            } else {
                out[i + j] += u * v;
            }
        }
    }
}

pub(crate) fn divisors(c: &Z, trials: &mut usize) -> Result<Vec<u32>> {
    let n = c
        .abs()
        .to_u32()
        .context("equation divisor search too large")?;
    let limit = n.isqrt();
    *trials += limit as usize;
    ensure!(*trials <= 256, "equation divisor search exceeds 256 trials");
    let mut ds = vec![];
    for d in 1..=limit {
        if n.is_multiple_of(d) {
            ds.push(d);
            if n / d != d {
                ds.push(n / d);
            }
        }
    }
    Ok(ds)
}

fn quotient(p: &[Z], q: &[Z], x: &Fraction) -> Option<Fraction> {
    // The pair is the unreduced numerator and denominator of the polynomial.
    let at = |cs: &[Z]| {
        cs.iter().rev().fold((Z::zero(), Z::one()), |(v, d), c| {
            let den = d * &x.1;
            (v * &x.0 + c * &den, den)
        })
    };
    let (a, b) = at(p);
    let (c, d) = at(q);
    Fraction::new(a * d, b * c)
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let mut out = vec![];
    let mut trials = 0;
    let mut work = 0;
    for query in queries(e)? {
        let (kind, cols) = operands(query)?;
        let rows: Option<Vec<Vec<Fraction>>> = cols
            .iter()
            .map(|cs| {
                cs.iter()
                    .map(fractions::eval)
                    .collect::<Result<Option<Vec<_>>>>()
            })
            .collect::<Result<_>>()?;
        let Some(rows) = rows else { continue };
        // One scale factor for the four input polynomials cancels in
        // each quotient and squares in the cross product.
        let m = rows.iter().flatten().fold(Z::one(), |n, c| n.lcm(&c.1));
        ensure!(m.bits() <= 2048, "equation common denominator too large");
        let scale = |p: &Vec<Fraction>| p.iter().map(|c| &c.0 * (&m / &c.1)).collect::<Vec<_>>();
        let [a, b, c, d] = [&rows[0], &rows[1], &rows[2], &rows[3]].map(scale);
        let mut cs = vec![];
        convolution(&a, &d, false, &mut cs);
        convolution(&c, &b, true, &mut cs);
        let low = cs.iter().find(|c| !c.is_zero());
        if kind == "infinite" {
            let infinite =
                low.is_none() && b.iter().any(|v| !v.is_zero()) && d.iter().any(|v| !v.is_zero());
            out.push(Some(Fraction(Z::from(infinite), Z::one())));
            continue;
        }
        let Some(low) = low else { continue };
        // Remove exactly the common factor shared with the squared scale
        // to reproduce the divisor budget of the checker.
        let g = cs.iter().fold(&m * &m, |g, c| g.gcd(c));
        let nums = divisors(&(low / &g), &mut trials)?;
        let dens = if kind == "integral" {
            vec![1]
        } else {
            let high = cs.iter().rfind(|c| !c.is_zero()).context("zero equation")?;
            divisors(&(high / &g), &mut trials)?
        };
        work += (1 + 2 * nums.len() * dens.len()) * (cs.len() + b.len() + d.len());
        ensure!(work <= 1024, "equation evaluation exceeds 1024 terms");
        let mut check = |x: Fraction| {
            if let Some(y) = quotient(&a, &b, &x)
                && quotient(&c, &d, &x) == Some(y)
            {
                out.push(Some(x));
            }
        };
        check(Fraction(Z::zero(), Z::one()));
        for i in nums {
            for &j in &dens {
                if i.gcd(&j) == 1 {
                    check(Fraction(i.into(), j.into()));
                    check(Fraction(-Z::from(i), j.into()));
                }
            }
        }
    }
    Ok(out)
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests;
