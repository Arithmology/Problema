//! A finite weighted space with zero-based outcome indices. Compile events
//! to predicates for Lean. The candidate solver uses masks over the outcomes.
use super::*;
use fractions::Fraction;

fn event(e: &V, len: usize, depth: usize, size: &mut usize) -> Result<String> {
    *size += 1;
    ensure!(depth <= 12 && *size <= 127, "event expression too large");
    let mut child = |v| event(v, len, depth + 1, size);
    Ok(match op(e)? {
        ("event", ids) => {
            ensure!(ids.len() <= 64, "too many event indices");
            let indices = collect(ids.iter().map(|x| {
                let i = x.as_u64().context("expected a fixed outcome index")?;
                ensure!(i < len as u64, "outcome index outside the space");
                Ok(i.to_string())
            }))?;
            format!("(fun i => decide (i ∈ [{}]))", indices.join(", "))
        }
        ("full", []) => "Probability.whole".into(),
        ("intersection", [a, b]) => format!("(Probability.meet {} {})", child(a)?, child(b)?),
        ("union", [a, b]) => format!("(fun i => {} i || {} i)", child(a)?, child(b)?),
        ("difference", [a, b]) => format!("(fun i => {} i && !({} i))", child(a)?, child(b)?),
        ("complement", [a]) => format!("(fun i => !({} i))", child(a)?),
        _ => bail!("invalid event"),
    })
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("probabilities", [space, qs @ ..]) = op(e)? else {
        bail!("expected a weighted space")
    };
    let ("weights", ws) = op(space)? else {
        bail!("expected weights")
    };
    ensure!(
        ws.len() <= 64 && qs.len() <= 64,
        "at most 64 outcomes and 64 queries"
    );
    let mut size = 0;
    let weights = collect(
        ws.iter()
            .map(|v| Ok(format!("{}.eval", fractions::term(v, 1, &mut size)?))),
    )?;
    let queries = collect(qs.iter().map(|q| {
        size += 1;
        let mut pred = |x| event(x, ws.len(), 1, &mut size);
        let (name, args) = op(q)?;
        let (request, condition) = match (name, args) {
            ("chance", [a, tail @ ..]) => (format!("chance {}", pred(a)?), tail),
            ("independent", [a, b, tail @ ..]) => {
                (format!("independent {} {}", pred(a)?, pred(b)?), tail)
            }
            _ => bail!("invalid probability query"),
        };
        let given = match condition {
            [] => "Probability.whole".into(),
            [g] => pred(g)?,
            _ => bail!("expected at most one conditioning event"),
        };
        Ok(format!("(.{request} {given})"))
    }))?;
    Ok(format!(
        "(Probability.solve [{}] [{}])",
        weights.join(", "),
        queries.join(", ")
    ))
}

pub(crate) fn mask(e: &V) -> Result<u64> {
    Ok(match op(e)? {
        ("event", ids) => {
            let mut bits = 0;
            for x in ids {
                let i = x
                    .as_u64()
                    .filter(|&i| i < 64)
                    .context("invalid outcome index")?;
                bits |= 1u64 << i;
            }
            bits
        }
        ("full", []) => u64::MAX,
        ("union", [a, b]) => mask(a)? | mask(b)?,
        ("intersection", [a, b]) => mask(a)? & mask(b)?,
        ("difference", [a, b]) => mask(a)? & !mask(b)?,
        ("complement", [a]) => !mask(a)?,
        _ => bail!("invalid event"),
    })
}

fn mass(weights: &[Fraction], bits: u64) -> Fraction {
    let mut sum = Fraction(Z::zero(), Z::one());
    for (i, w) in weights.iter().enumerate() {
        if bits & (1u64 << i) != 0 {
            sum = Fraction::new(&sum.0 * &w.1 + &w.0 * &sum.1, sum.1 * &w.1)
                .expect("product of positive denominators");
        }
    }
    sum
}

fn query(ws: &[Fraction], q: &V) -> Result<Option<Fraction>> {
    let (a, b, g) = match op(q)? {
        ("chance", [a]) => (a, None, None),
        ("chance", [a, g]) => (a, None, Some(g)),
        ("independent", [a, b]) => (a, Some(b), None),
        ("independent", [a, b, g]) => (a, Some(b), Some(g)),
        _ => bail!("invalid probability query"),
    };
    let given = g.map(mask).transpose()?.unwrap_or(u64::MAX);
    let total = mass(ws, given);
    if total.0.is_zero() {
        return Ok(None);
    }
    let left = mask(a)? & given;
    let x = mass(ws, left);
    if let Some(b) = b {
        let right = mask(b)? & given;
        let y = mass(ws, right);
        let z = mass(ws, left & right);
        let independent = z.0 * total.0 * x.1 * y.1 == x.0 * y.0 * z.1 * total.1;
        Ok(Some(Fraction(Z::from(independent), Z::one())))
    } else {
        Ok(Fraction::new(x.0 * total.1, x.1 * total.0))
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let [space, qs @ ..] = op(e)?.1 else {
        bail!("expected weights")
    };
    let mut weights = Vec::new();
    for v in op(space)?.1 {
        let Some(w) = fractions::eval(v)?.filter(|x| !x.0.is_negative()) else {
            return Ok(vec![]);
        };
        weights.push(w);
    }
    collect(qs.iter().map(|q| query(&weights, q)))
}
