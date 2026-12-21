//! Continuity at rational joins and convergence of polynomially weighted powers.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined rational results. A values list gives a polynomial starting at its constant term. over divides two polynomials. extendat(a,f) gives the unique value at a making f continuous there. continuousat(a,z,f) tests the assignment z. Two formulas instead of f give the left and right branches. pointwise(a,b,p) and uniformly(a,b,p) test convergence of p(t) times t to the power k as k tends to infinity on all rationals in [a,b]. An optional polynomial q adds q(t) at every k. pointvalue(a,b,p,q,t) and uniformvalue(a,b,p,q,t) give the limit at t in the interval only if the corresponding convergence holds throughout. Tests give 1 for true and 0 for false. Undefined scalars and reversed intervals give no result.";
pub(crate) const OPERATORS: &[&str] = &[
    "continuity",
    "extendat",
    "continuousat",
    "pointwise",
    "uniformly",
    "pointvalue",
    "uniformvalue",
];

pub(crate) enum Query<'a> {
    Join(&'a V, Option<&'a V>, &'a [V]),
    Sequence {
        uniform: bool,
        a: &'a V,
        b: &'a V,
        p: &'a V,
        q: Option<&'a V>,
        x: Option<&'a V>,
    },
}

pub(crate) fn parse(v: &V) -> Result<Query<'_>> {
    Ok(match op(v)? {
        ("extendat", [a, fs @ ..]) if (1..=2).contains(&fs.len()) => Query::Join(a, None, fs),
        ("continuousat", [a, z, fs @ ..]) if (1..=2).contains(&fs.len()) => {
            Query::Join(a, Some(z), fs)
        }
        (name @ ("pointwise" | "uniformly"), [a, b, p, rest @ ..]) if rest.len() <= 1 => {
            Query::Sequence {
                uniform: name == "uniformly",
                a,
                b,
                p,
                q: rest.first(),
                x: None,
            }
        }
        (name @ ("pointvalue" | "uniformvalue"), [a, b, p, q, x]) => Query::Sequence {
            uniform: name == "uniformvalue",
            a,
            b,
            p,
            q: Some(q),
            x: Some(x),
        },
        _ => bail!("invalid continuity query"),
    })
}

fn coefficients(v: &V) -> Result<&[V]> {
    let ("values", cs) = op(v)? else {
        bail!("expected ascending polynomial coefficients")
    };
    ensure!(cs.len() <= 17, "degree above 16");
    Ok(cs)
}

fn inputs(e: &V) -> Result<&[V]> {
    let ("continuity", qs) = op(e)? else {
        bail!("expected continuity queries")
    };
    ensure!(qs.len() <= 32, "at most 32 continuity queries");
    Ok(qs)
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let (mut nodes, mut work) = (0, 0);
    let mut rows = vec![];
    for v in inputs(e)? {
        let scalar = |x: &V, n: &mut usize| Ok(format!("{}.eval", fractions::term(x, 1, n)?));
        let optional = |x: Option<&V>, n: &mut usize| -> Result<String> {
            Ok(match x {
                Some(t) => format!("(some {})", scalar(t, n)?),
                None => "none".into(),
            })
        };
        let mut poly = |p, n: &mut usize, cost, shift| {
            let cs = coefficients(p)?;
            let d = cs.len().saturating_sub(1);
            work += if shift { d * cs.len() / 2 } else { d };
            ensure!(
                work <= 512 && d * cost <= 48,
                "continuity polynomial budget exceeded"
            );
            let xs = collect(cs.iter().map(|x| scalar(x, n)))?;
            Ok(format!("[{}]", xs.join(", ")))
        };
        rows.push(match parse(v)? {
            Query::Join(a, z, fs) => {
                let before = nodes;
                let point = scalar(a, &mut nodes)?;
                let cost = nodes - before;
                let mut branch = |f| -> Result<String> {
                    Ok(match op(f)? {
                        ("values", _) => {
                            format!("⟨{}, [some 1]⟩", poly(f, &mut nodes, cost, true)?)
                        }
                        ("over", [p, q]) => format!(
                            "⟨{}, {}⟩",
                            poly(p, &mut nodes, cost, true)?,
                            poly(q, &mut nodes, cost, true)?
                        ),
                        _ => bail!("expected a polynomial or quotient"),
                    })
                };
                let f = if let [l, r] = fs {
                    format!(".split {} {}", branch(l)?, branch(r)?)
                } else {
                    format!(".single {}", branch(&fs[0])?)
                };
                format!(
                    "(Continuous.join {point} ({f}) {})",
                    optional(z, &mut nodes)?
                )
            }
            Query::Sequence {
                uniform,
                a,
                b,
                p,
                q,
                x,
            } => {
                let before = nodes;
                let lo = scalar(a, &mut nodes)?;
                let a_cost = nodes - before;
                let hi = scalar(b, &mut nodes)?;
                let before = nodes;
                let point = optional(x, &mut nodes)?;
                let x_cost = nodes - before;
                let p = poly(p, &mut nodes, a_cost, false)?;
                let q = match q {
                    Some(q) => poly(q, &mut nodes, x_cost, false)?,
                    None => "[]".into(),
                };
                format!("(Continuous.sequence {uniform} {lo} {hi} {p} {q} {point})")
            }
        });
    }
    Ok(format!("(Continuous.solve [{}])", rows.join(", ")))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::{column, fraction};
    let poly = |v| column(v, "values");
    let branch = |v| -> Result<String> {
        Ok(match op(v)? {
            ("over", [n, d]) => format!("⟨{}, {}⟩", poly(n)?, poly(d)?),
            ("values", _) => format!("⟨{}, [some 1]⟩", poly(v)?),
            _ => bail!("unknown branch"),
        })
    };
    let mut rows = vec![];
    for v in inputs(e)? {
        let (tag, args) = op(v)?;
        match tag {
            "extendat" | "continuousat" => {
                let (a, target, fs) = match (tag, args) {
                    ("extendat", [a, rest @ ..]) => (a, "none".into(), rest),
                    ("continuousat", [a, z, rest @ ..]) => {
                        (a, format!("(some {})", fraction(z)?), rest)
                    }
                    _ => bail!("missing join point"),
                };
                let f = match fs {
                    [f] => format!(".single {}", branch(f)?),
                    [l, r] => format!(".split {} {}", branch(l)?, branch(r)?),
                    _ => bail!("expected one or two formulas"),
                };
                rows.push(format!("(Continuous.join {} ({f}) {target})", fraction(a)?));
            }
            "pointwise" | "uniformly" | "pointvalue" | "uniformvalue" => {
                let [a, b, p, rest @ ..] = args else {
                    bail!("missing sequence arguments")
                };
                let uniform = matches!(tag, "uniformly" | "uniformvalue");
                let (q, x) = match (tag, rest) {
                    ("pointwise" | "uniformly", []) => ("[]".into(), "none".into()),
                    ("pointwise" | "uniformly", [q]) => (poly(q)?, "none".into()),
                    ("pointvalue" | "uniformvalue", [q, x]) => {
                        (poly(q)?, format!("(some {})", fraction(x)?))
                    }
                    _ => bail!("invalid sequence query"),
                };
                rows.push(format!(
                    "(Continuous.sequence {uniform} {} {} {} {q} {x})",
                    fraction(a)?,
                    fraction(b)?,
                    poly(p)?
                ));
            }
            _ => bail!("unknown continuity query"),
        }
    }
    Ok(format!("(Continuous.reading [{}])", rows.join(", ")))
}

fn integer_fraction(i: i32) -> Fraction {
    Fraction(i.into(), Z::one())
}

fn polynomial(v: &V) -> Result<Option<Vec<Fraction>>> {
    coefficients(v)?.iter().map(fractions::eval).collect()
}

fn reduced(n: Z, d: Z) -> Result<Fraction> {
    let v = Fraction::new(n, d).context("invalid polynomial arithmetic")?;
    ensure!(
        v.0.bits() <= 8192 && v.1.bits() <= 8192,
        "continuity result too large"
    );
    Ok(v)
}

fn eval(cs: &[Fraction], x: &Fraction) -> Result<Fraction> {
    cs.iter().rev().try_fold(integer_fraction(0), |y, c| {
        let d = y.1 * &x.1;
        reduced(y.0 * &x.0 * &c.1 + &c.0 * &d, d * &c.1)
    })
}

fn indicator(b: bool) -> Option<Fraction> {
    Some(integer_fraction(i32::from(b)))
}

// With nonzero amplitude, the whole interval must lie in the closed unit
// ball unless the interval is a single root. The endpoints require separate tests.
fn converges(uniform: bool, a: &Fraction, b: &Fraction, p: &[Fraction]) -> Result<bool> {
    let (lo, hi) = (integer_fraction(-1), integer_fraction(1));
    if p.iter().all(|c| c.0.is_zero()) {
        return Ok(true);
    }
    if a < &lo || b > &hi {
        return Ok(a == b && eval(p, a)?.0.is_zero());
    }
    if a == &lo && !eval(p, a)?.0.is_zero() {
        return Ok(false);
    }
    Ok(!uniform || a == b || b != &hi || eval(p, b)?.0.is_zero())
}

fn evaluate(v: &V) -> Result<Option<Fraction>> {
    match parse(v)? {
        Query::Join(a, z, fs) => {
            if fractions::eval(a)?.is_none() {
                return Ok(None);
            }
            // Reuse the independent derivative-order method for both sides.
            let mut query = vec![j!("limit"), a.clone()];
            for f in fs {
                let defined = match op(f)? {
                    ("over", [p, q]) => polynomial(p)?.is_some() && polynomial(q)?.is_some(),
                    _ => polynomial(f)?.is_some(),
                };
                if !defined {
                    return Ok(None);
                }
                query.push(f.clone());
            }
            let limit = approach::values(&j!(["approach", query]))?
                .pop()
                .context("missing extension")?;
            Ok(match z {
                None => limit,
                Some(y) => fractions::eval(y)?.and_then(|y| indicator(limit == Some(y))),
            })
        }
        Query::Sequence {
            uniform,
            a,
            b,
            p,
            q,
            x,
        } => {
            let (Some(a), Some(b), Some(p)) =
                (fractions::eval(a)?, fractions::eval(b)?, polynomial(p)?)
            else {
                return Ok(None);
            };
            let Some(q) = q.map_or_else(|| Ok(Some(vec![])), polynomial)? else {
                return Ok(None);
            };
            if a > b {
                return Ok(None);
            }
            let ok = converges(uniform, &a, &b, &p)?;
            let Some(x) = x else { return Ok(indicator(ok)) };
            let Some(t) = fractions::eval(x)? else {
                return Ok(None);
            };
            if !ok || t < a || t > b {
                return Ok(None);
            }
            let y = eval(&q, &t)?;
            if t.0 != t.1 {
                return Ok(Some(y));
            }
            let z = eval(&p, &t)?;
            Ok(Some(reduced(y.0 * &z.1 + z.0 * &y.1, y.1 * z.1)?))
        }
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    collect(inputs(e)?.iter().map(evaluate))
}

#[cfg(test)]
mod tests;
