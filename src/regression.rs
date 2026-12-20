//! Exact affine least squares. The untrusted candidate uses integer
//! determinants. Only quantities common to all minimizing lines survive.
use super::*;
use fractions::Fraction;

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("regression", [space, x, y, qs @ ..]) = op(e)? else {
        bail!("expected weights, predictor and response")
    };
    let (("weights", ws), ("values", xs), ("values", ys)) = (op(space)?, op(x)?, op(y)?) else {
        bail!("expected weights and two value columns")
    };
    ensure!(
        ws.len() <= 64 && qs.len() <= 64,
        "at most 64 observations and 64 queries"
    );
    let mut size = 0;
    let columns = collect([ws, xs, ys].map(|vs| moments::terms(vs, ws.len(), &mut size)))?;
    let mut arg = |v| {
        let mut nodes = 0;
        let term = fractions::term(v, 1, &mut nodes)?;
        size += nodes;
        ensure!(size <= 256, "regression expressions too large");
        Ok(format!("{term}.eval"))
    };
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            (name @ ("slope" | "intercept" | "mse" | "rss" | "rsquared"), []) => format!(".{name}"),
            ("predict", [x]) => format!("(.predict {})", arg(x)?),
            ("residual", [x, y]) => format!("(.residual {} {})", arg(x)?, arg(y)?),
            _ => bail!("invalid regression query"),
        })
    }))?;
    Ok(format!(
        "(Regression.solve {} [{}])",
        columns.join(" "),
        queries.join(", ")
    ))
}

fn difference(a: &Fraction, b: &Fraction) -> Fraction {
    Fraction::new(&a.0 * &b.1 - &b.0 * &a.1, &a.1 * &b.1).expect("positive denominators")
}

struct Fit {
    mx: Fraction,
    my: Fraction,
    slope: Option<Fraction>,
    mse: Fraction,
    rss: Fraction,
    rsquared: Option<Fraction>,
}

impl Fit {
    fn predict(&self, t: &Fraction) -> Option<Fraction> {
        let Some(b) = &self.slope else {
            // Every slope is optimal. All lines meet at the weighted means.
            return (t == &self.mx).then(|| self.my.clone());
        };
        let offset = difference(&self.mx, t);
        let adjustment = Fraction::new(&b.0 * offset.0, &b.1 * offset.1)?;
        Some(difference(&self.my, &adjustment))
    }

    fn query(&self, q: &V) -> Result<Option<Fraction>> {
        Ok(match op(q)? {
            ("slope", []) => self.slope.clone(),
            ("intercept", []) => self.predict(&Fraction(Z::zero(), Z::one())),
            ("predict", [t]) => fractions::eval(t)?.and_then(|v| self.predict(&v)),
            ("residual", [t, y]) => {
                let (Some(p), Some(v)) = (
                    fractions::eval(t)?.and_then(|v| self.predict(&v)),
                    fractions::eval(y)?,
                ) else {
                    return Ok(None);
                };
                Some(difference(&v, &p))
            }
            ("mse", []) => Some(self.mse.clone()),
            ("rss", []) => Some(self.rss.clone()),
            ("rsquared", []) => self.rsquared.clone(),
            _ => bail!("invalid regression query"),
        })
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let [space, x, y, qs @ ..] = op(e)?.1 else {
        bail!("missing regression data")
    };
    let Some(w) = moments::weights(space)? else {
        return Ok(vec![]);
    };
    let (Some((xs, dx)), Some((ys, dy))) = (
        moments::column(x, &w.entries)?,
        moments::column(y, &w.entries)?,
    ) else {
        return Ok(vec![]);
    };
    let total = &w.total;
    let sum = |a: &[Z]| w.entries.iter().zip(a).map(|(w, x)| w * x).sum::<Z>();
    let cross = |a: &[Z], b: &[Z]| {
        total
            * w.entries
                .iter()
                .zip(a)
                .zip(b)
                .map(|((w, x), y)| w * x * y)
                .sum::<Z>()
    };
    let (sx, sy) = (sum(&xs), sum(&ys));
    let xx = cross(&xs, &xs) - &sx * &sx;
    let yy = cross(&ys, &ys) - &sy * &sy;
    let xy = cross(&xs, &ys) - &sx * &sy;
    let slope = Fraction::new(&xy * &dx, &xx * &dy);
    // Loss is Var(Y) minus the explained variance. A constant predictor
    // explains nothing, but still has a well-defined minimum loss.
    let scale = if xx.is_zero() { Z::one() } else { xx };
    let residual = &scale * &yy - &xy * &xy;
    let denom = &scale * total * &dy * &dy;
    let fit = Fit {
        mx: Fraction::new(sx, total * dx).context("invalid predictor mean")?,
        my: Fraction::new(sy, total * dy).context("invalid response mean")?,
        slope,
        mse: Fraction::new(residual.clone(), &denom * total)
            .context("invalid mean squared error")?,
        rss: Fraction::new(residual, denom * w.denominator)
            .context("invalid weighted residual sum")?,
        rsquared: Fraction::new(&xy * &xy, scale * yy),
    };
    collect(qs.iter().map(|q| fit.query(q)))
}
