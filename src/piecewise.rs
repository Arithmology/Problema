//! Continuous piecewise affine level sets. Rust sweeps slope changes in
//! scaled integers. Lean solves each closed interval in exact rationals.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined rational observations of real level sets. Start with ax + b. Add w times the distance to c for absolute(w,c), and the broken line through (c,0) with slopes l and r for bend(l,c,r). The roots query requires a finite level set. Points are solutions on nonconstant cells. Starts and ends are finite bounds of flat solution cells. Flat and the two unbounded tail tests give 1 if present and 0 otherwise.";
pub(crate) const OPERATORS: &[&str] = &[
    "piecewise",
    "knots",
    "absolute",
    "bend",
    "roots",
    "points",
    "starts",
    "ends",
    "flat",
    "lefttail",
    "righttail",
];

fn parts(e: &V) -> Result<(&V, &V, &[V], &[V])> {
    let ("piecewise", [a, b, list, qs @ ..]) = op(e)? else {
        bail!("expected a slope, an offset, knots and level queries")
    };
    let ("knots", ks) = op(list)? else {
        bail!("expected knots")
    };
    ensure!(ks.len() <= 16, "at most 16 knots");
    ensure!(
        qs.len() <= 32 && (ks.len() + 1) * qs.len() <= 64,
        "too many piecewise queries or cells"
    );
    Ok((a, b, ks, qs))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let (a, b, ks, qs) = parts(e)?;
    let mut nodes = 0;
    let mut scalar =
        |x| -> Result<_> { Ok(format!("{}.eval", fractions::term(x, 1, &mut nodes)?)) };
    let base = format!("{} {}", scalar(a)?, scalar(b)?);
    let knots = collect(ks.iter().map(|k| {
        Ok(match op(k)? {
            ("absolute", [w, c]) => format!("(Piecewise.absolute {} {})", scalar(w)?, scalar(c)?),
            ("bend", [l, c, r]) => format!(
                "(Piecewise.bend {} {} {})",
                scalar(l)?,
                scalar(c)?,
                scalar(r)?
            ),
            _ => bail!("invalid piecewise knot"),
        })
    }))?;
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            (
                tag @ ("roots" | "points" | "starts" | "ends" | "flat" | "lefttail" | "righttail"),
                [t],
            ) => format!("(.{tag}, {})", scalar(t)?),
            _ => bail!("invalid level query"),
        })
    }))?;
    Ok(format!(
        "(Piecewise.solve {base} [{}] [{}])",
        knots.join(", "),
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let (slope, offset, knots, levels) = parts(e)?;
    let mut ks = vec![];
    for k in knots {
        let (tag, args) = op(k)?;
        ensure!(
            matches!((tag, args), ("absolute", [_, _]) | ("bend", [_, _, _])),
            "invalid absolute term or bend"
        );
        let fields = collect(args.iter().map(reference::fraction))?;
        ks.push(format!("(Piecewise.{tag} {})", fields.join(" ")));
    }
    let mut qs = vec![];
    for q in levels {
        let (name, [y]) = op(q)? else {
            bail!("expected one level")
        };
        ensure!(
            matches!(
                name,
                "roots" | "points" | "starts" | "ends" | "flat" | "lefttail" | "righttail"
            ),
            "unknown observation"
        );
        qs.push(format!("(.{name}, {})", reference::fraction(y)?));
    }
    Ok(format!(
        "(Piecewise.reading {} {} [{}] [{}])",
        reference::fraction(slope)?,
        reference::fraction(offset)?,
        ks.join(", "),
        qs.join(", ")
    ))
}

fn solution(n: Z, d: Z) -> Result<Fraction> {
    let q = Fraction::new(n, d).context("zero denominator")?;
    ensure!(q.0.bits() <= 8192 && q.1.bits() <= 8192, "root too large");
    Ok(q)
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (a, b, ks, qs) = parts(e)?;
    let (Some(a), Some(b)) = (fractions::eval(a)?, fractions::eval(b)?) else {
        return Ok(vec![]);
    };
    let mut d = a.1.lcm(&b.1);
    let mut knots = vec![];
    for k in ks {
        let (l, c, r) = match op(k)? {
            ("absolute", [w, c]) => {
                let (Some(w), Some(c)) = (fractions::eval(w)?, fractions::eval(c)?) else {
                    return Ok(vec![]);
                };
                (Fraction(-&w.0, w.1.clone()), c, w)
            }
            ("bend", [l, c, r]) => {
                let (Some(l), Some(c), Some(r)) = (
                    fractions::eval(l)?,
                    fractions::eval(c)?,
                    fractions::eval(r)?,
                ) else {
                    return Ok(vec![]);
                };
                (l, c, r)
            }
            _ => bail!("invalid knot"),
        };
        d = d.lcm(&l.1).lcm(&c.1).lcm(&r.1);
        knots.push((l, c, r));
    }

    // On each cell f(x) = m*x/d + h/d². Keep even a zero jump, since
    // the displayed knot still separates two cells for endpoint queries.
    let scale = |x: Fraction| x.0 * (&d / x.1);
    let (mut m, mut h) = (scale(a), scale(b) * &d);
    let mut jumps: Map<Z, Z> = Map::new();
    for (l, c, r) in knots {
        let (l, c, r) = (scale(l), scale(c), scale(r));
        m += &l;
        h -= &l * &c;
        *jumps.entry(c).or_default() += r - l;
    }
    let mut answers = vec![];
    for q in qs {
        let (name, [t]) = op(q)? else {
            bail!("expected a level")
        };
        let Some(y) = fractions::eval(t)? else {
            continue;
        };
        let (mut slope, mut offset) = (m.clone(), h.clone());
        let target = &d * &d * y.0;
        let mut lo: Option<&Z> = None;
        let mut any_flat = false;
        let mut left = false;
        let mut right = false;
        let mut found = vec![];
        for hi in jumps.keys().map(Some).chain([None]) {
            let remainder = &target - &offset * &y.1;
            if slope.is_zero() {
                if remainder.is_zero() {
                    any_flat = true;
                    left |= lo.is_none();
                    right |= hi.is_none();
                    if let ("starts", Some(edge), _) | ("ends", _, Some(edge)) = (name, lo, hi) {
                        found.push(solution(edge.clone(), d.clone())?);
                    }
                }
            } else if matches!(name, "points" | "roots") {
                // Compare d*x with the scaled endpoints before division.
                let den = slope.abs() * &y.1;
                let num = remainder * slope.signum();
                if lo.is_none_or(|z| z * &den <= num) && hi.is_none_or(|z| num <= z * &den) {
                    found.push(solution(num, den * &d)?);
                }
            }
            if let Some(c) = hi {
                slope += &jumps[c];
                offset -= &jumps[c] * c;
            }
            lo = hi;
        }
        let bit = |b: bool| Fraction(Z::from(u8::from(b)), Z::one());
        match name {
            "roots" if any_flat => found.clear(),
            "roots" | "points" | "starts" | "ends" => (),
            "flat" => found.push(bit(any_flat)),
            "lefttail" => found.push(bit(left)),
            "righttail" => found.push(bit(right)),
            _ => bail!("invalid level observation"),
        }
        answers.extend(found.into_iter().map(Some));
    }
    Ok(answers)
}

#[cfg(test)]
mod tests;
