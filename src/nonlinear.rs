//! Integer pairs on one or two parallel lines subject to simultaneous conics.
//! Rust interpolates along each line. Lean substitutes symbolically.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined results for ordered integer pairs (u,v). For z=m*u+v, line(m,t) requires z=t and split(m,b,c) requires z*z+b*z=c. Each conic(a,b,c,d,e,f) requires a*u*u+b*u*v+c*v*v+d*u+e*v=f. Equations and contains require integer arguments. For finite solution sets, project(a,b,c) gives a*u+b*v+c and pairs gives the number of pairs. infinite and contains(u,v) give 1 if true and 0 otherwise.";
pub(crate) const OPERATORS: &[&str] = &[
    "nonlinear",
    "line",
    "split",
    "equations",
    "conic",
    "project",
    "pairs",
    "infinite",
    "contains",
];

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("nonlinear", [level, equations, qs @ ..]) = op(e)? else {
        bail!("expected a nonlinear system")
    };
    let ("equations", rows) = op(equations)? else {
        bail!("expected conic equations")
    };
    ensure!(
        (1..=8).contains(&rows.len()) && qs.len() <= 16,
        "expected 1 to 8 conics and at most 16 queries"
    );
    let mut nodes = 0;
    let mut term =
        |x: &V| -> Result<String> { Ok(format!("{}.eval", fractions::term(x, 1, &mut nodes)?)) };
    let mut column = |xs: &[V]| -> Result<String> {
        Ok(format!(
            "[{}]",
            collect(xs.iter().map(&mut term))?.join(", ")
        ))
    };
    let level = match op(level)? {
        ("line", xs @ [_, _]) | ("split", xs @ [_, _, _]) => column(xs)?,
        _ => bail!("expected a line or quadratic level equation"),
    };
    let rows = collect(rows.iter().map(|r| {
        let ("conic", xs @ [_, _, _, _, _, _]) = op(r)? else {
            bail!("expected six conic coefficients")
        };
        column(xs)
    }))?;
    let qs = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            (name @ ("pairs" | "infinite"), []) => format!(".{name}"),
            ("project", [a, b, c]) => format!("(.project {} {} {})", term(a)?, term(b)?, term(c)?),
            ("contains", [u, v]) => format!("(.contains {} {})", term(u)?, term(v)?),
            _ => bail!("invalid nonlinear query"),
        })
    }))?;
    Ok(format!(
        "(Nonlinear.solve {level} [{}] [{}])",
        rows.join(", "),
        qs.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let ("nonlinear", [l, system, queries @ ..]) = op(e)? else {
        bail!("missing system")
    };
    let level = match op(l)? {
        ("line", [_, _]) => reference::column(l, "line")?,
        ("split", [_, _, _]) => reference::column(l, "split")?,
        _ => bail!("invalid level"),
    };
    let ("equations", rows) = op(system)? else {
        bail!("missing equations")
    };
    let conics = collect(rows.iter().map(|r| reference::column(r, "conic")))?;
    let mut qs = Vec::new();
    for q in queries {
        qs.push(match op(q)? {
            ("pairs", []) => ".pairs".to_owned(),
            ("infinite", []) => ".infinite".to_owned(),
            ("contains", [u, v]) => format!(
                "(.contains {} {})",
                reference::fraction(u)?,
                reference::fraction(v)?
            ),
            ("project", [a, b, c]) => format!(
                "(.project {} {} {})",
                reference::fraction(a)?,
                reference::fraction(b)?,
                reference::fraction(c)?
            ),
            _ => bail!("invalid observation"),
        });
    }
    Ok(format!(
        "(Nonlinear.reading {level} [{}] [{}])",
        conics.join(", "),
        qs.join(", ")
    ))
}

pub(crate) fn integer_term(v: &V) -> Result<Option<Z>> {
    Ok(fractions::eval(v)?.and_then(|x| x.1.is_one().then_some(x.0)))
}

fn whole(n: impl Into<Z>) -> Option<Fraction> {
    Some(Fraction(n.into(), Z::one()))
}

pub(crate) fn roots(a: Z, b: Z, c: Z) -> Vec<Z> {
    if a.is_zero() {
        return if !b.is_zero() && c.is_multiple_of(&b) {
            vec![-c / b]
        } else {
            vec![]
        };
    }
    let d: Z = &b * &b - 4 * &a * c;
    if d.is_negative() {
        return vec![];
    }
    let k = d.sqrt();
    if &k * &k != d {
        return vec![];
    }
    let divisor = a * 2;
    let mut out = vec![];
    for n in [&k - &b, -k - &b] {
        if n.is_multiple_of(&divisor) {
            out.push(n / &divisor);
        }
    }
    out.dedup();
    out
}

type Conic = [Z; 6];

pub(crate) fn residual([a, b, c, d, e, f]: &Conic, u: &Z, v: &Z) -> Z {
    (a * u + b * v + d) * u + (c * v + e) * v - f
}

fn pairs(m: &Z, levels: &[Z], rows: &[Conic]) -> Option<Set<(Z, Z)>> {
    let mut points = Set::new();
    for t in levels {
        // Three samples determine the restriction. If every row vanishes
        // identically, the entire integer line is a component.
        let us = rows.iter().find_map(|q| {
            let at = |u: Z| residual(q, &u, &(t - m * &u));
            let (left, mid, right) = (at(-Z::one()), at(Z::zero()), at(Z::one()));
            if left.is_zero() && mid.is_zero() && right.is_zero() {
                return None;
            }
            Some(roots((&left + &right) / 2 - &mid, (right - left) / 2, mid))
        })?;
        for u in us {
            let v = t - m * &u;
            if rows.iter().all(|q| residual(q, &u, &v).is_zero()) {
                points.insert((u, v));
            }
        }
    }
    Some(points)
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("nonlinear", [level, equations, qs @ ..]) = op(e)? else {
        bail!("missing system")
    };
    let Some(level) = op(level)?
        .1
        .iter()
        .map(integer_term)
        .collect::<Result<Option<Vec<_>>>>()?
    else {
        return Ok(vec![]);
    };
    let (m, ts) = match level.as_slice() {
        [m, s] => (m, vec![s.clone()]),
        [m, b, c] => (m, roots(Z::one(), b.clone(), -c)),
        _ => bail!("invalid level equation"),
    };
    let mut rows = vec![];
    for row in op(equations)?.1 {
        let Some(xs) = op(row)?
            .1
            .iter()
            .map(integer_term)
            .collect::<Result<Option<Vec<_>>>>()?
        else {
            return Ok(vec![]);
        };
        rows.push(
            xs.try_into()
                .map_err(|_| anyhow::anyhow!("invalid conic"))?,
        );
    }
    let points = pairs(m, &ts, &rows);
    let mut out = vec![];
    for q in qs {
        match op(q)? {
            ("pairs", []) => out.push(points.as_ref().and_then(|xs| whole(xs.len()))),
            ("infinite", []) => out.push(whole(points.is_none())),
            ("contains", [u, v]) => {
                let (Some(u), Some(v)) = (integer_term(u)?, integer_term(v)?) else {
                    out.push(None);
                    continue;
                };
                out.push(whole(
                    ts.contains(&(m * &u + &v))
                        && rows.iter().all(|r| residual(r, &u, &v).is_zero()),
                ));
            }
            ("project", [a, b, c]) => {
                let Some(xs) = &points else { continue };
                let (Some(a), Some(b), Some(c)) = (
                    fractions::eval(a)?,
                    fractions::eval(b)?,
                    fractions::eval(c)?,
                ) else {
                    out.extend(xs.iter().map(|_| None));
                    continue;
                };
                let den = &a.1 * &b.1 * &c.1;
                for (u, v) in xs {
                    let n = &a.0 * u * &b.1 * &c.1 + &b.0 * v * &a.1 * &c.1 + &c.0 * &a.1 * &b.1;
                    let z = Fraction::new(n, den.clone()).context("invalid projection")?;
                    ensure!(
                        z.0.bits() <= 8192 && z.1.bits() <= 8192,
                        "projection too large"
                    );
                    out.push(Some(z));
                }
            }
            _ => bail!("unknown nonlinear query"),
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
