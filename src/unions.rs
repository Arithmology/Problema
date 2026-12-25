//! Propose maximal intervals by set algebra. Lean independently checks
//! every change of membership against the source, including both tails.
use super::*;
use linear::{Interval, optional};

pub(crate) fn active(e: &V) -> bool {
    match e[0].as_str() {
        Some("or" | "except" | "not") => true,
        Some("and") => active(&e[1]) || active(&e[2]),
        Some("move") => active(&e[2]),
        Some("reflect") => active(&e[1]),
        _ => false,
    }
}

pub(crate) fn join(mut a: Vec<Interval>, b: Vec<Interval>) -> Vec<Interval> {
    a.extend(b);
    a.sort_by(|x, y| x.lo.cmp(&y.lo));
    let mut result: Vec<Interval> = Vec::new();
    for x in a {
        if let Some(last) = result.last_mut() {
            let Some(h) = &last.hi else { break };
            if x.lo.as_ref().is_none_or(|l| l <= &(h + 1)) {
                if x.hi.as_ref().is_none_or(|r| r > h) {
                    last.hi = x.hi;
                }
                continue;
            }
        }
        result.push(x);
    }
    result
}

fn gaps(xs: Vec<Interval>) -> Vec<Interval> {
    let mut result = Vec::new();
    let mut start = None;
    for x in xs {
        if let Some(l) = x.lo {
            result.push(Interval {
                lo: start,
                hi: Some(l - 1),
            });
        }
        let Some(h) = x.hi else { return result };
        start = Some(h + 1);
    }
    result.push(Interval {
        lo: start,
        hi: None,
    });
    result
}

pub(crate) fn runs(e: &V) -> Result<Vec<Interval>> {
    Ok(match op(e)? {
        ("or", [a, b]) => join(runs(a)?, runs(b)?),
        ("and", [a, b]) => gaps(join(gaps(runs(a)?), gaps(runs(b)?))),
        ("except", [a, b]) => gaps(join(gaps(runs(a)?), runs(b)?)),
        ("not", [a]) => gaps(runs(a)?),
        ("move", [k, a]) => {
            let k = int(k)?;
            runs(a)?
                .into_iter()
                .map(|x| Interval {
                    lo: x.lo.map(|y| y + &k),
                    hi: x.hi.map(|y| y + &k),
                })
                .collect()
        }
        ("reflect", [a]) => runs(a)?
            .into_iter()
            .rev()
            .map(|x| Interval {
                lo: x.hi.map(|y| -y),
                hi: x.lo.map(|y| -y),
            })
            .collect(),
        _ => {
            let b = generate::band(e)?;
            if b.empty() { vec![] } else { vec![b] }
        }
    })
}

pub(crate) fn normal(xs: &[Interval]) -> V {
    V::Array(
        xs.iter()
            .map(|x| j!([optional(&x.lo), optional(&x.hi)]))
            .collect(),
    )
}

pub(crate) fn all(xs: &[Interval]) -> V {
    let span = |x: &Interval| j!(["span", optional(&x.lo), optional(&x.hi)]);
    match xs {
        [] => j!(["set"]),
        [x] => span(x),
        _ => V::Array(
            std::iter::once(j!("union"))
                .chain(xs.iter().map(span))
                .collect(),
        ),
    }
}

pub(crate) fn count(xs: &[Interval]) -> V {
    let mut n = Z::zero();
    for x in xs {
        let (Some(l), Some(h)) = (&x.lo, &x.hi) else {
            return j!("infinite");
        };
        n += h - l + Z::one();
    }
    value(n)
}
