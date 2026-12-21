//! Finite mixtures of point masses and continuous uniforms.
//! Rust sweeps changes in density and discrete jumps in endpoint order.
//! Lean instead brackets each quantile over the original component list.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined results for the mixture of atoms and continuous uniforms. Weights must be defined and nonnegative with positive total. Positive components need defined locations and uniforms need increasing endpoints. Quantiles are the first points reaching levels in (0,1].";
pub(crate) const OPERATORS: &[&str] = &[
    "distribution",
    "mixture",
    "atom",
    "uniform",
    "below",
    "cdf",
    "mass",
    "closed",
    "open",
    "leftclosed",
    "rightclosed",
    "quantile",
];

fn shape(e: &V) -> Result<(&[V], &[V])> {
    let ("distribution", [law, queries @ ..]) = op(e)? else {
        bail!("expected a distribution")
    };
    let ("mixture", parts) = op(law)? else {
        bail!("expected a mixture")
    };
    ensure!(
        parts.len() <= 32 && queries.len() <= 32,
        "at most 32 components and 32 queries"
    );
    let quantiles = queries.iter().filter(|q| q[0] == "quantile").count();
    let n = parts.len();
    ensure!(
        n * (queries.len() + n * quantiles) <= 1024,
        "distribution workload too large"
    );
    Ok((parts, queries))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let (parts, queries) = shape(e)?;
    let mut size = 0;
    let mut scalar = |x: &V| -> Result<_> {
        let mut nodes = 0;
        let t = fractions::term(x, 1, &mut nodes)?;
        size += nodes;
        ensure!(size <= 192, "distribution expressions too large");
        Ok(format!("{t}.eval"))
    };
    let law = collect(parts.iter().map(|r| {
        Ok(match op(r)? {
            ("atom", [w, x]) => format!("(.atom {} {})", scalar(w)?, scalar(x)?),
            ("uniform", [w, a, b]) => {
                format!("(.uniform {} {} {})", scalar(w)?, scalar(a)?, scalar(b)?)
            }
            _ => bail!("expected a weighted atom or uniform"),
        })
    }))?;
    let qs = collect(queries.iter().map(|q| {
        Ok(match op(q)? {
            (name @ ("cdf" | "below" | "mass" | "quantile"), [x]) => {
                format!("(.{name} {})", scalar(x)?)
            }
            (name @ ("closed" | "open" | "leftclosed" | "rightclosed"), [x, y]) => {
                let l = matches!(name, "closed" | "leftclosed");
                let r = matches!(name, "closed" | "rightclosed");
                format!("(.interval {l} {r} {} {})", scalar(x)?, scalar(y)?)
            }
            _ => bail!("invalid distribution query"),
        })
    }))?;
    Ok(format!(
        "(Distribution.solve [{}] [{}])",
        law.join(", "),
        qs.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::fraction;
    let (parts, queries) = shape(e)?;
    let mut components = Vec::new();
    for r in parts {
        components.push(match op(r)? {
            ("atom", [w, t]) => format!(".atom {} {}", fraction(w)?, fraction(t)?),
            ("uniform", [w, x, y]) => format!(
                ".uniform {} {} {}",
                fraction(w)?,
                fraction(x)?,
                fraction(y)?
            ),
            _ => bail!("invalid component"),
        });
    }
    let mut requests = Vec::new();
    for q in queries {
        let interval = |ends, x, y| -> Result<_> {
            Ok(format!(
                ".interval {ends} {} {}",
                fraction(x)?,
                fraction(y)?
            ))
        };
        requests.push(match op(q)? {
            ("below", [x]) => format!(".below {}", fraction(x)?),
            ("cdf", [x]) => format!(".cdf {}", fraction(x)?),
            ("mass", [x]) => format!(".mass {}", fraction(x)?),
            ("quantile", [p]) => format!(".quantile {}", fraction(p)?),
            ("open", [x, y]) => interval("false false", x, y)?,
            ("closed", [x, y]) => interval("true true", x, y)?,
            ("leftclosed", [x, y]) => interval("true false", x, y)?,
            ("rightclosed", [x, y]) => interval("false true", x, y)?,
            _ => bail!("unknown distribution query"),
        });
    }
    Ok(format!(
        "(Distribution.reading [{}] [{}])",
        components.join(", "),
        requests.join(", ")
    ))
}

fn zero() -> Fraction {
    Fraction(Z::zero(), Z::one())
}

fn ratio(n: Z, d: Z) -> Result<Fraction> {
    let q = Fraction::new(n, d).context("zero distribution denominator")?;
    ensure!(
        q.0.bits() <= 8192 && q.1.bits() <= 8192,
        "distribution arithmetic too large"
    );
    Ok(q)
}

fn add(a: &Fraction, b: &Fraction) -> Result<Fraction> {
    ratio(&a.0 * &b.1 + &a.1 * &b.0, &a.1 * &b.1)
}

fn sub(a: &Fraction, b: &Fraction) -> Result<Fraction> {
    ratio(&a.0 * &b.1 - &a.1 * &b.0, &a.1 * &b.1)
}

fn mul(a: &Fraction, b: &Fraction) -> Result<Fraction> {
    ratio(&a.0 * &b.0, &a.1 * &b.1)
}

fn div(a: &Fraction, b: &Fraction) -> Result<Fraction> {
    ratio(&a.0 * &b.1, &a.1 * &b.0)
}

pub(crate) struct Knot {
    pub(crate) x: Fraction,
    pub(crate) before: Fraction,
    pub(crate) after: Fraction,
    pub(crate) slope: Fraction,
}

pub(crate) fn sweep(parts: &[V]) -> Result<Vec<Knot>> {
    // At each breakpoint record the jump and change in density.
    let mut events = Map::new();
    for r in parts {
        let (w, a, end) = match op(r)? {
            ("atom", [w, x]) => (w, x, None),
            ("uniform", [w, a, b]) => (w, a, Some(b)),
            _ => bail!("invalid component"),
        };
        let Some(w) = fractions::eval(w)?.filter(|t| !t.0.is_negative()) else {
            return Ok(vec![]);
        };
        if w.0.is_zero() {
            continue;
        }
        let Some(a) = fractions::eval(a)? else {
            return Ok(vec![]);
        };
        if let Some(b) = end {
            let Some(b) = fractions::eval(b)?.filter(|b| a < *b) else {
                return Ok(vec![]);
            };
            let density = div(&w, &sub(&b, &a)?)?;
            let start = events.entry(a).or_insert_with(|| (zero(), zero()));
            start.1 = add(&start.1, &density)?;
            let stop = events.entry(b).or_insert_with(|| (zero(), zero()));
            stop.1 = sub(&stop.1, &density)?;
        } else {
            let point = events.entry(a).or_insert_with(|| (zero(), zero()));
            point.0 = add(&point.0, &w)?;
        }
    }
    let mut knots: Vec<Knot> = Vec::new();
    for (x, (jump, delta)) in events {
        let (before, slope) = if let Some(k) = knots.last() {
            (
                add(&k.after, &mul(&k.slope, &sub(&x, &k.x)?)?)?,
                add(&k.slope, &delta)?,
            )
        } else {
            (zero(), delta)
        };
        let after = add(&before, &jump)?;
        knots.push(Knot {
            x,
            before,
            after,
            slope,
        });
    }
    Ok(knots)
}

fn cut(knots: &[Knot], x: &Fraction, closed: bool) -> Result<Fraction> {
    let n = knots.partition_point(|k| &k.x <= x);
    let Some(k) = knots[..n].last() else {
        return Ok(zero());
    };
    if !closed && &k.x == x {
        return Ok(k.before.clone());
    }
    add(&k.after, &mul(&k.slope, &sub(x, &k.x)?)?)
}

fn query(knots: &[Knot], total: &Fraction, q: &V) -> Result<Option<Fraction>> {
    let (name, args) = op(q)?;
    let [t, rest @ ..] = args else {
        bail!("missing distribution argument")
    };
    let Some(x) = fractions::eval(t)? else {
        return Ok(None);
    };
    let weight = match (name, rest) {
        ("quantile", []) => {
            if !x.0.is_positive() || x.0 > x.1 {
                return Ok(None);
            }
            let target = mul(total, &x)?;
            let n = knots.partition_point(|k| k.after < target);
            let k = knots.get(n).context("unreachable quantile")?;
            if target >= k.before {
                return Ok(Some(k.x.clone()));
            }
            let prev = knots[..n].last().context("missing quantile segment")?;
            return Ok(Some(add(
                &prev.x,
                &div(&sub(&target, &prev.after)?, &prev.slope)?,
            )?));
        }
        ("below" | "cdf", []) => cut(knots, &x, name == "cdf")?,
        ("mass", []) => sub(&cut(knots, &x, true)?, &cut(knots, &x, false)?)?,
        ("open" | "closed" | "leftclosed" | "rightclosed", [y]) => {
            let Some(y) = fractions::eval(y)? else {
                return Ok(None);
            };
            let hi = cut(knots, &y, matches!(name, "closed" | "rightclosed"))?;
            let lo = cut(knots, &x, matches!(name, "open" | "rightclosed"))?;
            sub(&hi, &lo)?.max(zero())
        }
        _ => bail!("invalid distribution query"),
    };
    Ok(Some(div(&weight, total)?))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (parts, queries) = shape(e)?;
    let knots = sweep(parts)?;
    let Some(last) = knots.last() else {
        return Ok(vec![]);
    };
    collect(queries.iter().map(|q| query(&knots, &last.after, q)))
}

#[cfg(test)]
mod tests;
