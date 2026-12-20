//! Exact population moments. For the untrusted candidate, clear each
//! column's denominators independently and accumulate integer products.
use super::*;
use fractions::Fraction;

// Moments and regression share the same aligned, partial column grammar.
pub(crate) fn terms(xs: &[V], len: usize, size: &mut usize) -> Result<String> {
    ensure!(xs.len() == len, "one value required per outcome");
    let mut nodes = 0;
    let ts = collect(xs.iter().map(|x| fractions::term(x, 1, &mut nodes)))?;
    *size += nodes;
    ensure!(*size <= 256, "weighted expressions too large");
    Ok(format!("([{}].map Fraction.Term.eval)", ts.join(", ")))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("moments", [space, qs @ ..]) = op(e)? else {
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
    let weights = terms(ws, ws.len(), &mut size)?;
    let mut column = |v| {
        let ("values", xs) = op(v)? else {
            bail!("expected an outcome column")
        };
        terms(xs, ws.len(), &mut size)
    };
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            (stat @ ("expectation" | "variance"), [x]) => format!("(.{stat} {})", column(x)?),
            ("covariance", [x, y]) => format!("(.covariance {} {})", column(x)?, column(y)?),
            _ => bail!("invalid moment query"),
        })
    }))?;
    Ok(format!("(Moment.solve {weights} [{}])", queries.join(", ")))
}

// The common denominator is positive, including for an empty column.
fn clear(xs: Vec<Fraction>) -> (Vec<Z>, Z) {
    let d = xs.iter().fold(Z::one(), |d, x| d.lcm(&x.1));
    (xs.into_iter().map(|x| x.0 * (&d / x.1)).collect(), d)
}

pub(crate) fn column(v: &V, weights: &[Z]) -> Result<Option<(Vec<Z>, Z)>> {
    let mut xs = Vec::new();
    for (term, w) in op(v)?.1.iter().zip(weights) {
        if w.is_zero() {
            xs.push(Fraction(Z::zero(), Z::one()));
        } else if let Some(x) = fractions::eval(term)? {
            xs.push(x);
        } else {
            return Ok(None);
        }
    }
    Ok(Some(clear(xs)))
}

fn query(q: &V, ws: &[Z], total: &Z) -> Result<Option<Fraction>> {
    let (left, right) = match op(q)? {
        ("expectation", [x]) => (x, None),
        ("variance", [x]) => (x, Some(x)),
        ("covariance", [x, y]) => (x, Some(y)),
        _ => bail!("invalid moment query"),
    };
    let Some((x, dx)) = column(left, ws)? else {
        return Ok(None);
    };
    let sum = |v: &[Z]| ws.iter().zip(v).map(|(w, x)| w * x).sum::<Z>();
    let a = sum(&x);
    let Some(right) = right else {
        return Ok(Fraction::new(a, total * dx));
    };
    let other;
    let (y, dy) = if right == left {
        (&x, &dx)
    } else {
        let Some(col) = column(right, ws)? else {
            return Ok(None);
        };
        other = col;
        (&other.0, &other.1)
    };
    let cross: Z = ws.iter().zip(&x).zip(y).map(|((w, x), y)| w * x * y).sum();
    Ok(Fraction::new(
        total * cross - a * sum(y),
        total * total * &dx * dy,
    ))
}

pub(crate) struct Weights {
    pub entries: Vec<Z>,
    pub denominator: Z,
    pub total: Z,
}

pub(crate) fn weights(space: &V) -> Result<Option<Weights>> {
    let mut weights = Vec::new();
    for entry in op(space)?.1 {
        let Some(w) = fractions::eval(entry)?.filter(|x| !x.0.is_negative()) else {
            return Ok(None);
        };
        weights.push(w);
    }
    let (entries, denominator) = clear(weights);
    let total: Z = entries.iter().sum();
    Ok((!total.is_zero()).then_some(Weights {
        entries,
        denominator,
        total,
    }))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let [space, qs @ ..] = op(e)?.1 else {
        bail!("expected weights")
    };
    let Some(w) = weights(space)? else {
        return Ok(vec![]);
    };
    collect(qs.iter().map(|q| query(q, &w.entries, &w.total)))
}
