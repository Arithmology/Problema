//! Univariate rational polynomials. Rust stores ascending coefficients
//! and detects multiplicities with successive formal derivatives.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined rational results for the first polynomial. Each values list starts with the constant coefficient. Quotient and remainder give the coefficient at the specified power after Euclidean division by the given nonzero polynomial. Divisible tests zero remainder. Residue at a gives the remainder on division by X minus a. Multiplicity at a counts factors X minus a and excludes the zero polynomial. Reconstruct tests equality to the product of the listed polynomials. Tests give 1 if true and 0 otherwise. Each result requires defined operands.";
pub(crate) const OPERATORS: &[&str] = &[
    "factors",
    "quotient",
    "remainder",
    "divisible",
    "residue",
    "multiplicity",
    "reconstruct",
];

fn exponent(v: &V) -> Result<usize> {
    v.as_u64()
        .filter(|&j| j <= 32)
        .map(|j| j as usize)
        .context("expected a fixed exponent from 0 to 32")
}

fn coefficients(v: &V) -> Result<&[V]> {
    let ("values", xs) = op(v)? else {
        bail!("expected ascending coefficients")
    };
    ensure!(xs.len() <= 33, "degree above 32");
    Ok(xs)
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("factors", [p, qs @ ..]) = op(e)? else {
        bail!("expected a polynomial and factor queries")
    };
    ensure!(qs.len() <= 32, "at most 32 factor queries");
    let mut nodes = 0;
    let column = |v, nodes: &mut usize| -> Result<String> {
        let terms = collect(
            coefficients(v)?
                .iter()
                .map(|x| fractions::term(x, 1, nodes)),
        )?;
        Ok(format!("([{}].map Fraction.Term.eval)", terms.join(", ")))
    };
    let n = coefficients(p)?.len();
    let poly = column(p, &mut nodes)?;
    let mut work = 0;
    let mut queries = vec![];
    for q in qs {
        let query = match op(q)? {
            (name @ ("quotient" | "remainder"), [d, j]) => {
                work += n * coefficients(d)?.len();
                format!(".{name} {} {}", column(d, &mut nodes)?, exponent(j)?)
            }
            ("divisible", [d]) => {
                work += n * coefficients(d)?.len();
                format!(".divisible {}", column(d, &mut nodes)?)
            }
            (name @ ("residue" | "multiplicity"), [a]) => {
                work += if name == "residue" {
                    n
                } else {
                    n * (n + 1) / 2
                };
                format!(".{name} {}.eval", fractions::term(a, 1, &mut nodes)?)
            }
            ("reconstruct", ps) => {
                ensure!(ps.len() <= 16, "at most 16 factors");
                let mut degree = 0;
                for d in ps.iter().rev() {
                    let len = coefficients(d)?.len();
                    work += len * (degree + 1);
                    degree += len.saturating_sub(1);
                }
                ensure!(degree <= 32, "product degree above 32");
                let ds = collect(ps.iter().map(|v| column(v, &mut nodes)))?;
                format!(".reconstruct [{}]", ds.join(", "))
            }
            _ => bail!("invalid factor query"),
        };
        ensure!(work <= 1152, "factor queries too large");
        queries.push(query);
    }
    Ok(format!("(Factors.solve {poly} [{}])", queries.join(", ")))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let ("factors", [p, qs @ ..]) = op(e)? else {
        bail!("expected a polynomial")
    };
    let column = |v| reference::column(v, "values");
    let mut items = vec![];
    for q in qs {
        items.push(match op(q)? {
            ("quotient", [d, i]) => format!(".quotient {} {}", column(d)?, exponent(i)?),
            ("remainder", [d, i]) => format!(".remainder {} {}", column(d)?, exponent(i)?),
            ("divisible", [d]) => format!(".divisible {}", column(d)?),
            ("residue", [x]) => format!(".residue {}", reference::fraction(x)?),
            ("multiplicity", [x]) => format!(".multiplicity {}", reference::fraction(x)?),
            ("reconstruct", ds) => {
                let ps = collect(ds.iter().map(column))?;
                format!(".reconstruct [{}]", ps.join(", "))
            }
            _ => bail!("unknown polynomial factor query"),
        });
    }
    Ok(format!(
        "(Factors.reading {} [{}])",
        column(p)?,
        items.join(", ")
    ))
}

type Poly = Vec<Fraction>;

fn whole(n: usize) -> Fraction {
    Fraction(n.into(), Z::one())
}

fn ratio(num: Z, den: Z) -> Result<Fraction> {
    let x = Fraction::new(num, den).context("invalid factor denominator")?;
    ensure!(
        x.0.bits() <= 8192 && x.1.bits() <= 8192,
        "factor arithmetic too large"
    );
    Ok(x)
}

fn accumulate(x: &Fraction, y: &Fraction, z: &Fraction) -> Result<Fraction> {
    let den = &x.1 * &y.1;
    ratio(&x.0 * &y.0 * &z.1 + &z.0 * &den, den * &z.1)
}

fn trim(p: &mut Poly) {
    while p.last().is_some_and(|c| c.0.is_zero()) {
        p.pop();
    }
}

pub(crate) fn polynomial(v: &V) -> Result<Option<Poly>> {
    let Some(mut p) = coefficients(v)?
        .iter()
        .map(fractions::eval)
        .collect::<Result<Option<Poly>>>()?
    else {
        return Ok(None);
    };
    trim(&mut p);
    Ok(Some(p))
}

pub(crate) fn divide(p: &Poly, d: &Poly) -> Result<(Poly, Poly)> {
    let lead = d.last().context("zero factor")?;
    let mut r = p.clone();
    let mut q = vec![whole(0); (p.len() + 1).saturating_sub(d.len())];
    for i in (0..q.len()).rev() {
        let top = r.pop().context("missing leading coefficient")?;
        q[i] = ratio(&top.0 * &lead.1, &top.1 * &lead.0)?;
        let neg = Fraction(-&q[i].0, q[i].1.clone());
        for (c, b) in r[i..].iter_mut().zip(d) {
            *c = accumulate(&neg, b, c)?;
        }
    }
    trim(&mut r);
    Ok((q, r))
}

fn value_at(p: &Poly, x: &Fraction) -> Result<Fraction> {
    p.iter()
        .rev()
        .try_fold(whole(0), |v, c| accumulate(&v, x, c))
}

fn order(p: &Poly, x: &Fraction) -> Result<Option<Fraction>> {
    let mut row = p.clone();
    for k in 0..p.len() {
        if !value_at(&row, x)?.0.is_zero() {
            return Ok(Some(whole(k)));
        }
        row = collect(
            row.into_iter()
                .enumerate()
                .skip(1)
                .map(|(i, c)| ratio(c.0 * i, c.1)),
        )?;
    }
    Ok(None)
}

pub(crate) fn multiply(p: &Poly, q: &Poly) -> Result<Poly> {
    if p.is_empty() || q.is_empty() {
        return Ok(vec![]);
    }
    let mut product = vec![whole(0); p.len() + q.len() - 1];
    for (i, a) in p.iter().enumerate() {
        for (j, b) in q.iter().enumerate() {
            product[i + j] = accumulate(a, b, &product[i + j])?;
        }
    }
    Ok(product)
}

fn query(p: &Poly, q: &V) -> Result<Option<Fraction>> {
    let (name, args) = op(q)?;
    Ok(Some(match (name, args) {
        ("quotient" | "remainder", [d, _]) | ("divisible", [d]) => {
            let Some(d) = polynomial(d)?.filter(|v| !v.is_empty()) else {
                return Ok(None);
            };
            let (quot, rem) = divide(p, &d)?;
            if name == "divisible" {
                whole(rem.is_empty() as usize)
            } else {
                let cs = if name == "quotient" { quot } else { rem };
                cs.get(exponent(&args[1])?)
                    .cloned()
                    .unwrap_or_else(|| whole(0))
            }
        }
        ("residue" | "multiplicity", [x]) => {
            let Some(x) = fractions::eval(x)? else {
                return Ok(None);
            };
            if name == "multiplicity" {
                return order(p, &x);
            }
            value_at(p, &x)?
        }
        ("reconstruct", ds) => {
            let mut product = vec![whole(1)];
            for v in ds.iter().rev() {
                let Some(d) = polynomial(v)? else {
                    return Ok(None);
                };
                product = multiply(&product, &d)?;
            }
            whole((*p == product) as usize)
        }
        _ => bail!("invalid factor query"),
    }))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("factors", [p, qs @ ..]) = op(e)? else {
        bail!("expected polynomial factor queries")
    };
    let Some(p) = polynomial(p)? else {
        return Ok(vec![]);
    };
    collect(qs.iter().map(|q| query(&p, q)))
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(drop)
}

#[cfg(test)]
mod tests;
