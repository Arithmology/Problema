//! Exact limits and sums. Group unstable ratios by reduced value before
//! deciding divergence, so cancellation is independent of input order.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined rational results. Add terms at each index i starting at zero. limit takes the sequence limit and infinitesum takes the limit of partial sums. mode(a,q) is a times q to the power i. reciprocal(a,b,k) is a divided by (i+b) to the power k. telescope(a,b,k) is that reciprocal term minus the next one. Divergence gives no value. converges returns 1 for convergence and 0 for divergence. Every scalar must be defined and each b positive.";
pub(crate) const OPERATORS: &[&str] = &[
    "convergence",
    "limit",
    "infinitesum",
    "mode",
    "reciprocal",
    "telescope",
    "converges",
];

fn exponent(k: &V) -> Result<u32> {
    let n = small(k)?;
    ensure!(
        (1..=16).contains(&n),
        "expected a fixed exponent from 1 to 16"
    );
    Ok(n as u32)
}

pub(crate) fn request(q: &V) -> Result<(bool, bool, &[V])> {
    let (test, q) = match op(q)? {
        ("converges", [inner]) => (true, inner),
        _ => (false, q),
    };
    match op(q)? {
        ("limit", terms) => Ok((test, false, terms)),
        ("infinitesum", terms) => Ok((test, true, terms)),
        _ => bail!("expected a sequence limit or infinite sum"),
    }
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("convergence", qs) = op(e)? else {
        bail!("expected convergence questions")
    };
    ensure!(qs.len() <= 32, "at most 32 convergence questions");
    let mut size = 0;
    let mut scalar = |x, weight| {
        let mut nodes = 0;
        let s = fractions::term(x, 1, &mut nodes)?;
        size += weight * nodes;
        ensure!(size <= 80, "convergence expressions too large");
        Ok(format!("{s}.eval"))
    };
    let queries = collect(qs.iter().map(|q| {
        let (test, series, terms) = request(q)?;
        ensure!(terms.len() <= 16, "at most 16 terms per question");
        let (mut modes, mut tails) = (Vec::new(), Vec::new());
        for t in terms {
            match (series, op(t)?) {
                (_, ("mode", [a, r])) => modes.push(format!(
                    "(Convergence.mode {} {})",
                    scalar(a, 1)?,
                    scalar(r, 1)?
                )),
                (false, ("reciprocal", [a, b, k])) | (true, ("telescope", [a, b, k])) => {
                    let k = exponent(k)?;
                    tails.push(format!(
                        "(Convergence.reciprocalTail {} {} {k})",
                        scalar(a, 1)?,
                        scalar(b, k as usize)?
                    ));
                }
                _ => bail!("invalid convergence term"),
            }
        }
        let kind = if series { "series" } else { "limit" };
        Ok(format!(
            "(Convergence.query .{kind} {test} [{}] [{}])",
            modes.join(", "),
            tails.join(", ")
        ))
    }))?;
    Ok(format!("(Convergence.solve [{}])", queries.join(", ")))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::fraction;
    let ("convergence", qs) = op(e)? else {
        bail!("expected convergence questions")
    };
    let mut out = vec![];
    for q in qs {
        let (flag, (kind, args)) = match op(q)? {
            ("converges", [u]) => ("true", op(u)?),
            simple => ("false", simple),
        };
        let (tag, tail) = match kind {
            "limit" => (".limit", "reciprocal"),
            "infinitesum" => (".series", "telescope"),
            _ => bail!("unknown convergence question"),
        };
        let (mut geometric, mut residual) = (vec![], vec![]);
        for arg in args {
            match op(arg)? {
                ("mode", [c, q]) => geometric.push(format!(
                    "(Convergence.mode {} {})",
                    fraction(c)?,
                    fraction(q)?
                )),
                (op, [c, b, p]) if op == tail => residual.push(format!(
                    "(Convergence.reciprocalTail {} {} {})",
                    fraction(c)?,
                    fraction(b)?,
                    exponent(p)?
                )),
                _ => bail!("unknown sequence"),
            }
        }
        out.push(format!(
            "(Convergence.query {tag} {flag} [{}] [{}])",
            geometric.join(", "),
            residual.join(", ")
        ));
    }
    Ok(format!("(Convergence.reading [{}])", out.join(", ")))
}

fn add(acc: &mut Fraction, num: Z, den: Z) -> Result<()> {
    *acc =
        Fraction::new(&acc.0 * &den + num * &acc.1, &acc.1 * den).context("invalid denominator")?;
    ensure!(
        acc.0.bits() <= 8192 && acc.1.bits() <= 8192,
        "convergence result too large"
    );
    Ok(())
}

fn evaluate(q: &V) -> Result<Option<Fraction>> {
    let (test, series, terms) = request(q)?;
    let zero = || Fraction(Z::zero(), Z::one());
    let mut total = zero();
    let mut unstable = Map::new();
    for t in terms {
        let (name, args) = op(t)?;
        let [a, b, rest @ ..] = args else {
            bail!("missing sequence arguments")
        };
        let (Some(a), Some(b)) = (fractions::eval(a)?, fractions::eval(b)?) else {
            return Ok(None);
        };
        match (series, name, rest) {
            (false, "reciprocal", [k]) | (true, "telescope", [k]) => {
                let k = exponent(k)?;
                if !b.0.is_positive() {
                    return Ok(None);
                }
                if series {
                    add(&mut total, a.0 * b.1.pow(k), a.1 * b.0.pow(k))?;
                }
            }
            (_, "mode", []) => {
                if !series && b.0 == b.1 {
                    add(&mut total, a.0, a.1)?;
                } else if b.0.abs() >= b.1 {
                    add(unstable.entry(b).or_insert_with(zero), a.0, a.1)?;
                } else if series {
                    add(&mut total, a.0 * &b.1, a.1 * (b.1 - b.0))?;
                }
            }
            _ => bail!("invalid sequence term"),
        }
    }
    let convergent = unstable.values().all(|c| c.0.is_zero());
    Ok(if test {
        Some(Fraction(Z::from(u8::from(convergent)), Z::one()))
    } else {
        convergent.then_some(total)
    })
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("convergence", qs) = op(e)? else {
        bail!("expected convergence")
    };
    collect(qs.iter().map(evaluate))
}

#[cfg(test)]
mod tests;
