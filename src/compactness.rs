//! Compactness and open covers on the rational line. Rust merges intervals of
//! integer denominators. Lean checks the initial term and possible ball exits.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined rational results. In the rational line with its usual metric, tails is a union of points and sequences. tail(a,b) contributes a+b/k for each positive integer k. iscompact tests compactness and missinglimits gives points in the closure absent from the union. ball(c,r) contains y when the distance from y to c is strictly less than r. covers tests whether the balls cover the union. gaps gives the first uncovered value of each sequence in increasing k and each uncovered point. Tests return 1 for true and 0 for false. Undefined set data suppress all results and undefined ball data suppress that query.";
pub(crate) const OPERATORS: &[&str] = &[
    "compactness",
    "tails",
    "tail",
    "point",
    "iscompact",
    "missinglimits",
    "covers",
    "gaps",
    "ball",
];

fn parts(e: &V) -> Result<(&[V], &[V])> {
    let ("compactness", [set, qs @ ..]) = op(e)? else {
        bail!("expected a union and compactness queries")
    };
    let ("tails", ts) = op(set)? else {
        bail!("expected tails")
    };
    ensure!(
        ts.len() <= 12 && qs.len() <= 12,
        "at most 12 tails or points and 12 queries"
    );
    Ok((ts, qs))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let (ts, qs) = parts(e)?;
    let mut nodes = 0;
    let mut scalar =
        |x| -> Result<_> { Ok(format!("{}.eval", fractions::term(x, 1, &mut nodes)?)) };
    let terms = collect(ts.iter().map(|t| {
        Ok(match op(t)? {
            ("point", [x]) => format!("(Compact.tail {} (some 0))", scalar(x)?),
            ("tail", [a, b]) => format!("(Compact.tail {} {})", scalar(a)?, scalar(b)?),
            _ => bail!("expected a point or reciprocal tail"),
        })
    }))?;
    let n = ts.len().max(1);
    let mut work = 0;
    let queries = collect(qs.iter().map(|q| {
        let (tag, args) = op(q)?;
        ensure!(args.len() <= 8, "at most 8 balls per query");
        match (tag, args) {
            ("iscompact", []) | ("missinglimits", []) => {
                work += n * n;
                Ok(if tag == "iscompact" {
                    "(some .compact)"
                } else {
                    "(some .missing)"
                }
                .to_string())
            }
            ("covers" | "gaps", bs) => {
                work += n * (bs.len() + 1).pow(2);
                let balls = collect(bs.iter().map(|ball| {
                    let ("ball", [c, r]) = op(ball)? else {
                        bail!("expected a ball with center and radius")
                    };
                    Ok(format!("(Compact.ball {} {})", scalar(c)?, scalar(r)?))
                }))?;
                Ok(format!(
                    "((([{}] : List (Option Compact.Ball)).mapM id).map Compact.Query.{tag})",
                    balls.join(", ")
                ))
            }
            _ => bail!("invalid compactness query"),
        }
    }))?;
    ensure!(
        nodes <= 64 && work <= 256 && n * qs.len() <= 64,
        "compactness problem too large"
    );
    Ok(format!(
        "(Compact.solve [{}] [{}])",
        terms.join(", "),
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::fraction;
    let (ts, qs) = parts(e)?;
    let mut tails = vec![];
    for t in ts {
        let (base, step) = match op(t)? {
            ("point", [x]) => (fraction(x)?, "(some (0 : Rat))".into()),
            ("tail", [x, y]) => (fraction(x)?, fraction(y)?),
            _ => bail!("unknown component"),
        };
        tails.push(format!("(Compact.tail {base} {step})"));
    }
    let mut observations = vec![];
    for q in qs {
        let constructor = match op(q)? {
            ("iscompact", []) => {
                observations.push("(some Compact.Query.compact)".into());
                continue;
            }
            ("missinglimits", []) => {
                observations.push("(some Compact.Query.missing)".into());
                continue;
            }
            ("gaps", _) => "gaps",
            ("covers", _) => "covers",
            _ => bail!("unknown query"),
        };
        let mut balls = vec![];
        for b in op(q)?.1 {
            let ("ball", [center, radius]) = op(b)? else {
                bail!("invalid ball")
            };
            balls.push(format!(
                "(Compact.ball {} {})",
                fraction(center)?,
                fraction(radius)?
            ));
        }
        observations.push(format!(
            "(Option.map Compact.Query.{constructor} (List.mapM id ([{}] : List (Option Compact.Ball))))",
            balls.join(", ")
        ));
    }
    Ok(format!(
        "(Compact.reading [{}] [{}])",
        tails.join(", "),
        observations.join(", ")
    ))
}

type Pair = (Fraction, Fraction);

fn contains((a, b): &Pair, x: &Fraction) -> bool {
    if x == a {
        return b.0.is_zero();
    }
    let num = &b.0 * &a.1 * &x.1;
    let den = (&x.0 * &a.1 - &a.0 * &x.1) * &b.1;
    num.sign() == den.sign() && num.is_multiple_of(&den)
}

// Intersect k >= 1 with (c-r-a)k < b and (a-c-r)k < -b.
// Clearing all four positive denominators leaves strict integer inequalities.
pub(crate) fn interval((a, b): &Pair, (c, r): &Pair) -> Option<(Z, Option<Z>)> {
    let unit = &a.1 * &c.1;
    let offset = (&c.0 * &a.1 - &a.0 * &c.1) * &r.1 * &b.1;
    let radius = &r.0 * &unit * &b.1;
    let step = &b.0 * unit * &r.1;
    let mut lo = Z::one();
    let mut hi = None;
    for (p, q) in [(&offset - &radius, step.clone()), (-offset - radius, -step)] {
        if p.is_positive() {
            let end = q.div_ceil(&p) - Z::one();
            hi = Some(hi.map_or(end.clone(), |x: Z| x.min(end)));
        } else if p.is_negative() {
            lo = lo.max(q.div_floor(&p) + Z::one());
        } else if !q.is_positive() {
            return None;
        }
    }
    hi.as_ref().is_none_or(|end| &lo <= end).then_some((lo, hi))
}

fn first_gap(t: &Pair, balls: &[Pair]) -> Result<Option<Fraction>> {
    let mut intervals: Vec<_> = balls.iter().filter_map(|b| interval(t, b)).collect();
    intervals.sort_unstable();
    let mut k = Z::one();
    for (lo, hi) in intervals {
        if k < lo {
            break;
        }
        let Some(end) = hi else { return Ok(None) };
        k = k.max(end + Z::one());
    }
    let (a, b) = t;
    let den = &b.1 * k;
    let x = Fraction::new(&a.0 * &den + &b.0 * &a.1, &a.1 * den).context("invalid gap")?;
    ensure!(x.0.bits() <= 8192 && x.1.bits() <= 8192, "gap too large");
    Ok(Some(x))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    use fractions::eval;
    let (ts, qs) = parts(e)?;
    let mut tails = vec![];
    for t in ts {
        let pair = match op(t)? {
            ("point", [x]) => eval(x)?.map(|x| (x, Fraction(Z::zero(), Z::one()))),
            ("tail", [a, b]) => eval(a)?.zip(eval(b)?),
            _ => bail!("invalid component"),
        };
        let Some(pair) = pair else { return Ok(vec![]) };
        tails.push(pair);
    }
    let flag = |x| Some(Fraction(Z::from(u8::from(x)), Z::one()));
    let mut out = vec![];
    'query: for q in qs {
        match op(q)? {
            (name @ ("iscompact" | "missinglimits"), []) => {
                let mut limits = tails
                    .iter()
                    .map(|(a, _)| a)
                    .filter(|x| !tails.iter().any(|t| contains(t, x)));
                if name == "iscompact" {
                    out.push(flag(limits.next().is_none()));
                } else {
                    out.extend(limits.cloned().map(Some));
                }
            }
            (name @ ("covers" | "gaps"), bs) => {
                let mut balls = vec![];
                for b in bs {
                    let ("ball", [c, r]) = op(b)? else {
                        bail!("invalid ball")
                    };
                    let Some(pair) = eval(c)?.zip(eval(r)?) else {
                        continue 'query;
                    };
                    balls.push(pair);
                }
                let gaps = collect(tails.iter().map(|t| first_gap(t, &balls)))?;
                if name == "covers" {
                    out.push(flag(gaps.iter().all(Option::is_none)));
                } else {
                    out.extend(gaps);
                }
            }
            _ => bail!("invalid query"),
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
