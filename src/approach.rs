//! Finite limits on the rational line. Rust compares formal derivatives
//! at the point. Lean translates the origin and cancels common factors.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct finite limits on the rational line. Each query gives the point, then one formula or a left and right pair. A values list starts with the constant coefficient. Use over to divide polynomials. The leftlimit and rightlimit queries use only the indicated side. A limit requires both sides to agree. Required coefficients must be defined and denominators must be nonzero sufficiently close to the point on the requested side, excluding the point itself.";
pub(crate) const OPERATORS: &[&str] = &["approach", "limit", "leftlimit", "rightlimit"];

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("approach", qs) = op(e)? else {
        bail!("expected limit queries")
    };
    ensure!(qs.len() <= 32, "at most 32 limits");
    let (mut nodes, mut work) = (0, 0);
    let mut queries = Vec::new();
    for q in qs {
        let (name, [a, fs @ ..]) = op(q)? else {
            bail!("missing limit point")
        };
        let side = match name {
            "limit" => "both",
            "leftlimit" => "left",
            "rightlimit" => "right",
            _ => bail!("invalid direction"),
        };
        let before = nodes;
        let x = fractions::term(a, 1, &mut nodes)?;
        let cost = nodes - before;
        let mut polynomial = |p| -> Result<String> {
            let ("values", cs) = op(p)? else {
                bail!("expected polynomial coefficients")
            };
            let n = cs.len();
            ensure!(n <= 17, "degree above 16");
            let degree = n.saturating_sub(1);
            work += n * degree / 2;
            ensure!(work <= 512 && degree * cost <= 48, "limit shift too large");
            let terms = collect(cs.iter().map(|c| fractions::term(c, 1, &mut nodes)))?;
            Ok(format!("([{}].map Fraction.Term.eval)", terms.join(", ")))
        };
        let mut branch = |f| -> Result<String> {
            Ok(match op(f)? {
                ("values", _) => format!("⟨{}, [some 1]⟩", polynomial(f)?),
                ("over", [p, q]) => format!("⟨{}, {}⟩", polynomial(p)?, polynomial(q)?),
                _ => bail!("invalid limit formula"),
            })
        };
        let formula = match fs {
            [f] => format!(".single {}", branch(f)?),
            [l, r] => format!(".split {} {}", branch(l)?, branch(r)?),
            _ => bail!("expected a formula or a pair of branches"),
        };
        queries.push(format!("⟨.{side}, {x}.eval, {formula}⟩"));
    }
    Ok(format!("(FunctionLimit.solve [{}])", queries.join(", ")))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    fn formula(v: &V) -> Result<String> {
        let column = |p| reference::column(p, "values");
        Ok(match op(v)? {
            ("over", [a, b]) => format!("⟨{}, {}⟩", column(a)?, column(b)?),
            ("values", _) => format!("⟨{}, [some 1]⟩", column(v)?),
            _ => bail!("unknown branch"),
        })
    }
    let ("approach", items) = op(e)? else {
        bail!("expected limits")
    };
    let mut rows = vec![];
    for item in items {
        let (dir, args) = op(item)?;
        let (point, f) = match args {
            [a, l, r] => (a, format!(".split {} {}", formula(l)?, formula(r)?)),
            [a, g] => (a, format!(".single {}", formula(g)?)),
            _ => bail!("invalid limit query"),
        };
        let s = match dir {
            "leftlimit" => ".left",
            "rightlimit" => ".right",
            "limit" => ".both",
            _ => bail!("invalid limit side"),
        };
        rows.push(format!("⟨{s}, {}, {f}⟩", reference::fraction(point)?));
    }
    Ok(format!("(FunctionLimit.reading [{}])", rows.join(", ")))
}

fn coefficients(v: &V) -> Result<Option<Vec<Fraction>>> {
    let ("values", cs) = op(v)? else {
        bail!("expected polynomial")
    };
    cs.iter().map(fractions::eval).collect()
}

fn derivative(cs: Vec<Fraction>) -> Result<Vec<Fraction>> {
    collect(
        cs.into_iter()
            .enumerate()
            .skip(1)
            .map(|(i, c)| Fraction::new(c.0 * i, c.1).context("invalid derivative coefficient")),
    )
}

// The first order for which either derivative is nonzero decides the
// limit. Equal orders cancel the same factorial in the quotient.
fn branch(v: &V, a: &Fraction) -> Result<Option<Fraction>> {
    let (p, q) = match op(v)? {
        ("values", _) => (coefficients(v)?, Some(vec![Fraction(Z::one(), Z::one())])),
        ("over", [u, w]) => (coefficients(u)?, coefficients(w)?),
        _ => bail!("expected rational function"),
    };
    let (Some(mut p), Some(mut q)) = (p, q) else {
        return Ok(None);
    };
    let eval = |cs: &[Fraction]| {
        cs.iter()
            .rev()
            .try_fold(Fraction(Z::zero(), Z::one()), |x, c| {
                let d = x.1 * &a.1;
                Fraction::new(x.0 * &a.0 * &c.1 + &c.0 * &d, d * &c.1)
                    .context("invalid polynomial arithmetic")
            })
    };
    while !q.is_empty() {
        let (x, y) = (eval(&p)?, eval(&q)?);
        if !x.0.is_zero() || !y.0.is_zero() {
            let r = Fraction::new(x.0 * y.1, x.1 * y.0);
            if let Some(v) = &r {
                ensure!(v.0.bits() <= 8192 && v.1.bits() <= 8192, "limit too large");
            }
            return Ok(r);
        }
        p = derivative(p)?;
        q = derivative(q)?;
    }
    Ok(None)
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("approach", qs) = op(e)? else {
        bail!("expected limits")
    };
    collect(qs.iter().map(|v| {
        let (side, [point, fs @ ..]) = op(v)? else {
            bail!("missing point")
        };
        let Some(a) = fractions::eval(point)? else {
            return Ok(None);
        };
        match (side, fs) {
            ("limit" | "leftlimit" | "rightlimit", [f])
            | ("leftlimit", [f, _])
            | ("rightlimit", [_, f]) => branch(f, &a),
            ("limit", [l, r]) => {
                let x = branch(l, &a)?;
                Ok(if x == branch(r, &a)? { x } else { None })
            }
            _ => bail!("invalid limit"),
        }
    }))
}

#[cfg(test)]
mod tests;
