//! Simultaneous sine and cosine equations in turns. Rust clears
//! denominators and compares arc lengths by Euclidean remainders.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the rational turns in the indicated interval satisfying every equation. sin(a,b) and cos(a,b) take the angle a times $x plus b turns. leftopen excludes only the left endpoint and rightopen only the right. Every scalar must be defined.";
pub(crate) const OPERATORS: &[&str] = &[
    "rotations",
    "sin",
    "cos",
    "closed",
    "open",
    "leftopen",
    "rightopen",
];

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("rotations", [window, first, rest @ ..]) = op(e)? else {
        bail!("expected an interval and at least one equation")
    };
    ensure!(rest.len() < 16, "at most 16 rotation equations");
    let (ends, [lo, hi]) = op(window)? else {
        bail!("expected two endpoints")
    };
    let flags = match ends {
        "closed" => "true true",
        "leftopen" => "false true",
        "rightopen" => "true false",
        "open" => "false false",
        _ => bail!("invalid interval"),
    };
    let mut nodes = 0;
    let mut scalar =
        |v: &V| -> Result<_> { Ok(format!("{}.eval", fractions::term(v, 1, &mut nodes)?)) };
    let (lo, hi) = (scalar(lo)?, scalar(hi)?);
    let mut side = |s: &V| -> Result<_> {
        let (w @ ("sin" | "cos"), [a, b]) = op(s)? else {
            bail!("expected sin or cos with a rate and phase")
        };
        Ok(format!(
            "(Rotation.side .{w} {} {})",
            scalar(a)?,
            scalar(b)?
        ))
    };
    let mut equation = |eq: &V| -> Result<_> {
        let ("eq", [s, t]) = op(eq)? else {
            bail!("expected equality of two waves")
        };
        Ok(format!("(Rotation.equation {} {})", side(s)?, side(t)?))
    };
    let anchor = equation(first)?;
    ensure!(
        small(&first[1][1])?.abs() != small(&first[2][1])?.abs(),
        "the first equation requires fixed integer harmonics of different absolute values"
    );
    let others = collect(rest.iter().map(equation))?.join(", ");
    Ok(format!(
        "(Rotation.solve (Rotation.problem {flags} {lo} {hi} {anchor} [{others}]))"
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::fraction;
    fn wave(t: &V) -> Result<String> {
        let (tag, [rate, phase]) = op(t)? else {
            bail!("invalid angle")
        };
        let f = match tag {
            "sin" => ".sin",
            "cos" => ".cos",
            _ => bail!("invalid projection"),
        };
        Ok(format!(
            "(Rotation.side {f} {} {})",
            fraction(rate)?,
            fraction(phase)?
        ))
    }
    let ("rotations", [interval, eqs @ ..]) = op(e)? else {
        bail!("missing interval")
    };
    let (kind @ ("open" | "closed" | "leftopen" | "rightopen"), [l, r]) = op(interval)? else {
        bail!("invalid interval")
    };
    let left = matches!(kind, "closed" | "rightopen");
    let right = matches!(kind, "closed" | "leftopen");
    let mut constraints = vec![];
    for e in eqs {
        let ("eq", [lhs, rhs]) = op(e)? else {
            bail!("invalid equation")
        };
        constraints.push(format!("(Rotation.equation {} {})", wave(lhs)?, wave(rhs)?));
    }
    let [first, rest @ ..] = &constraints[..] else {
        bail!("missing equation")
    };
    Ok(format!(
        "(Rotation.reading (Rotation.problem {left} {right} {} {} {first} [{}]))",
        fraction(l)?,
        fraction(r)?,
        rest.join(", ")
    ))
}

pub(crate) struct Phase {
    pub(crate) rate: Fraction,
    pub(crate) offset: Fraction,
}

impl Phase {
    pub(crate) fn parse(t: &V) -> Result<Option<Self>> {
        let (kind @ ("sin" | "cos"), [a, b]) = op(t)? else {
            bail!("invalid phase")
        };
        let (Some(rate), Some(mut offset)) = (fractions::eval(a)?, fractions::eval(b)?) else {
            return Ok(None);
        };
        if kind == "sin" {
            offset =
                Fraction::new(&offset.0 * 4 - &offset.1, offset.1 * 4).context("invalid offset")?;
        }
        Ok(Some(Self { rate, offset }))
    }

    fn arc(&self, x: &Fraction) -> (Z, Z) {
        let den = &self.rate.1 * &x.1;
        let n = &self.rate.0 * &x.0 * &self.offset.1 + &self.offset.0 * &den;
        let d = den * &self.offset.1;
        let r = n.mod_floor(&d);
        ((&d - &r).min(r), d)
    }
}

fn agrees(x: &Fraction, a: &Phase, b: &Phase) -> bool {
    let (r, d) = a.arc(x);
    let (s, e) = b.arc(x);
    r * e == s * d
}

// Solve A*x+B = k*D. Enumerate k in the closed hull before testing
// open ends. Test the budget while the count is still a big integer.
fn branch(
    a: Z,
    b: Z,
    d: &Z,
    lo: &Fraction,
    hi: &Fraction,
    roots: &mut Vec<Fraction>,
) -> Result<()> {
    ensure!(!a.is_zero(), "constant phase");
    let (l, r) = if a.is_positive() { (lo, hi) } else { (hi, lo) };
    let mut k = (&a * &l.0 + &b * &l.1).div_ceil(&(d * &l.1));
    let last = (&a * &r.0 + &b * &r.1).div_floor(&(d * &r.1));
    ensure!(
        &last - &k < Z::from(64 - roots.len()),
        "more than 64 rotation phases"
    );
    while k <= last {
        roots.push(Fraction::new(&k * d - &b, a.clone()).context("invalid phase")?);
        k += 1;
    }
    Ok(())
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("rotations", [w, eqs @ ..]) = op(e)? else {
        bail!("missing interval")
    };
    let (kind @ ("closed" | "open" | "leftopen" | "rightopen"), [l, r]) = op(w)? else {
        bail!("invalid interval")
    };
    let (Some(lo), Some(hi)) = (fractions::eval(l)?, fractions::eval(r)?) else {
        return Ok(vec![]);
    };
    if lo > hi {
        return Ok(vec![]);
    }
    let mut phases = vec![];
    for eq in eqs {
        let ("eq", [s, t]) = op(eq)? else {
            bail!("invalid equation")
        };
        let (Some(a), Some(b)) = (Phase::parse(s)?, Phase::parse(t)?) else {
            return Ok(vec![]);
        };
        phases.push((a, b));
    }
    let (u, v) = phases.first().context("missing anchor")?;
    ensure!(
        u.rate.1.is_one() && v.rate.1.is_one(),
        "noninteger harmonic"
    );
    let d = &u.offset.1 * &v.offset.1;
    let b = &u.offset.0 * &v.offset.1;
    let c = &v.offset.0 * &u.offset.1;
    let mut roots = vec![];
    branch(
        (&u.rate.0 - &v.rate.0) * &d,
        &b - &c,
        &d,
        &lo,
        &hi,
        &mut roots,
    )?;
    branch(
        (&u.rate.0 + &v.rate.0) * &d,
        b + c,
        &d,
        &lo,
        &hi,
        &mut roots,
    )?;
    ensure!(roots.len() * phases.len() <= 256, "too many phase tests");
    roots.sort();
    roots.dedup();
    roots.retain(|x| {
        (x != &lo || !matches!(kind, "open" | "leftopen"))
            && (x != &hi || !matches!(kind, "open" | "rightopen"))
            && phases.iter().all(|(a, b)| agrees(x, a, b))
    });
    Ok(roots.into_iter().map(Some).collect())
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e)?;
    Ok(())
}

#[cfg(test)]
mod tests;
