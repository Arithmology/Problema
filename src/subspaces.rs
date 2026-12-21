//! Orthogonal projections over Q. Rust updates integer numerators in place
//! with a common denominator. Lean checks classical Gram–Schmidt over Rat.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined results for the rational span. The ambient dimension precedes the generators. All generators must be defined. Use the usual dot product and zero-based indices. Take orthogonal remainders in input order, dropping zeros without normalizing. Missing basis vectors give no value. Indicators are 1 for true and 0 for false.";
pub(crate) const OPERATORS: &[&str] = &[
    "subspaces",
    "span",
    "vector",
    "dimension",
    "independent",
    "basis",
    "contains",
    "perpendicular",
    "project",
    "residual",
    "distancesq",
];

fn fixed(v: &V, limit: usize) -> Result<usize> {
    v.as_u64()
        .filter(|&i| i < limit as u64)
        .map(|i| i as usize)
        .context("subspace index or dimension out of range")
}

pub(crate) fn span(e: &V) -> Result<(usize, &[V], &[V])> {
    let ("subspaces", [s, qs @ ..]) = op(e)? else {
        bail!("expected a span and its queries")
    };
    let ("span", [dim, vs @ ..]) = op(s)? else {
        bail!("expected an ambient dimension and generators")
    };
    ensure!(
        vs.len() <= 16 && qs.len() <= 32,
        "at most 16 generators and 32 queries"
    );
    Ok((fixed(dim, 13)?, vs, qs))
}

fn entries(v: &V, n: usize) -> Result<&[V]> {
    let ("vector", xs) = op(v)? else {
        bail!("expected a vector")
    };
    ensure!(
        xs.len() == n,
        "vector dimension differs from ambient dimension"
    );
    Ok(xs)
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let (n, vs, qs) = span(e)?;
    let mut nodes = 0;
    let mut column = |v| -> Result<String> {
        let terms = collect(entries(v, n)?.iter().map(|x| {
            let mut size = 0;
            let t = fractions::term(x, 1, &mut size)?;
            nodes += size;
            ensure!(nodes <= 256, "subspace expressions too large");
            Ok(t)
        }))?;
        Ok(format!("([{}].map Fraction.Term.eval)", terms.join(", ")))
    };
    let rows = collect(vs.iter().map(&mut column))?;
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            (name @ ("dimension" | "independent"), []) => format!(".{name}"),
            ("basis", [k, i]) => format!(
                "(.basis {} ⟨{}, by decide⟩)",
                fixed(k, vs.len())?,
                fixed(i, n)?
            ),
            (name @ ("contains" | "perpendicular" | "distancesq"), [v]) => {
                format!("(.{name} {})", column(v)?)
            }
            (name @ ("project" | "residual"), [v, i]) => {
                format!("(.{name} {} ⟨{}, by decide⟩)", column(v)?, fixed(i, n)?)
            }
            _ => bail!("invalid subspace query"),
        })
    }))?;
    Ok(format!(
        "(Subspace.solve {n} [{}] [{}])",
        rows.join(", "),
        queries.join(", ")
    ))
}

// Read the displayed columns as partial rational operations independently
// of the expression compiler. The model has validated all scalar syntax.
pub(crate) fn reading(e: &V) -> Result<String> {
    let (n, vs, qs) = span(e)?;
    let vector = |v| {
        entries(v, n)?;
        reference::column(v, "vector")
    };
    let gs = collect(vs.iter().map(vector))?;
    let mut terms = vec![];
    for q in qs {
        terms.push(match op(q)? {
            ("dimension", []) => ".dimension".to_owned(),
            ("independent", []) => ".independent".to_owned(),
            ("basis", [k, i]) => format!(
                "(.basis {} ⟨{}, by decide⟩)",
                fixed(k, vs.len())?,
                fixed(i, n)?
            ),
            ("contains", [v]) => format!("(.contains {})", vector(v)?),
            ("perpendicular", [v]) => format!("(.perpendicular {})", vector(v)?),
            ("distancesq", [v]) => format!("(.distancesq {})", vector(v)?),
            ("project", [v, i]) => {
                format!("(.project {} ⟨{}, by decide⟩)", vector(v)?, fixed(i, n)?)
            }
            ("residual", [v, i]) => {
                format!("(.residual {} ⟨{}, by decide⟩)", vector(v)?, fixed(i, n)?)
            }
            _ => bail!("invalid subspace observation"),
        });
    }
    Ok(format!(
        "(Subspace.reading {n} [{}] [{}])",
        gs.join(", "),
        terms.join(", ")
    ))
}

#[derive(PartialEq)]
pub(crate) struct Row {
    pub(crate) xs: Vec<Z>,
    pub(crate) den: Z,
}

pub(crate) fn dot(x: &[Z], y: &[Z]) -> Z {
    x.iter().zip(y).map(|(a, b)| a * b).sum()
}

fn ratio(p: Z, q: Z) -> Result<Fraction> {
    let v = Fraction::new(p, q).context("zero denominator")?;
    ensure!(
        v.0.bits() <= 8192 && v.1.bits() <= 8192,
        "subspace result too large"
    );
    Ok(v)
}

impl Row {
    pub(crate) fn read(v: &V, n: usize) -> Result<Option<Self>> {
        let mut den = Z::one();
        let mut values = vec![];
        for x in entries(v, n)? {
            let Some(v) = fractions::eval(x)? else {
                return Ok(None);
            };
            den = den.lcm(&v.1);
            ensure!(den.bits() <= 8192, "vector denominator too large");
            values.push(v);
        }
        let xs = values.into_iter().map(|v| v.0 * (&den / v.1)).collect();
        let row = Self { xs, den };
        row.check()?;
        Ok(Some(row))
    }

    fn check(&self) -> Result<()> {
        ensure!(
            self.den.bits() <= 8192 && self.xs.iter().all(|x| x.bits() <= 8192),
            "subspace vector too large"
        );
        Ok(())
    }

    pub(crate) fn zero(&self) -> bool {
        self.xs.iter().all(Zero::is_zero)
    }

    // The direction's denominator cancels in the projection. Divide
    // out the common factor after each elimination, preserving scale.
    pub(crate) fn residual(&self, basis: &[Self]) -> Result<Self> {
        let mut r = Self {
            xs: self.xs.clone(),
            den: self.den.clone(),
        };
        for b in basis {
            let p = dot(&r.xs, &b.xs);
            if p.is_zero() {
                continue;
            }
            let q = dot(&b.xs, &b.xs);
            r.den *= &q;
            let mut g = r.den.clone();
            for (x, y) in r.xs.iter_mut().zip(&b.xs) {
                *x = &*x * &q - &p * y;
                g = g.gcd(x);
            }
            r.den /= &g;
            for x in &mut r.xs {
                *x /= &g;
            }
            r.check()?;
        }
        Ok(r)
    }

    fn entry(&self, i: usize) -> Result<Fraction> {
        ratio(self.xs[i].clone(), self.den.clone())
    }
}

fn scalar(v: usize) -> Fraction {
    Fraction(v.into(), Z::one())
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (n, vs, qs) = span(e)?;
    let mut basis = vec![];
    for v in vs {
        let Some(row) = Row::read(v, n)? else {
            return Ok(vec![]);
        };
        let r = row.residual(&basis)?;
        if !r.zero() {
            basis.push(r);
        }
    }
    collect(qs.iter().map(|q| {
        Ok(Some(match op(q)? {
            ("dimension", []) => scalar(basis.len()),
            ("independent", []) => scalar(usize::from(vs.len() == basis.len())),
            ("basis", [k, i]) => {
                let i = fixed(i, n)?;
                return basis
                    .get(fixed(k, vs.len())?)
                    .map(|b| b.entry(i))
                    .transpose();
            }
            (name, [v, args @ ..]) => {
                let Some(x) = Row::read(v, n)? else {
                    return Ok(None);
                };
                let r = x.residual(&basis)?;
                match (name, args) {
                    ("contains", []) => scalar(usize::from(r.zero())),
                    ("perpendicular", []) => scalar(usize::from(x == r)),
                    ("distancesq", []) => ratio(dot(&r.xs, &r.xs), &r.den * &r.den)?,
                    ("residual", [i]) => r.entry(fixed(i, n)?)?,
                    ("project", [i]) => {
                        let j = fixed(i, n)?;
                        ratio(&x.xs[j] * &r.den - &r.xs[j] * &x.den, x.den * r.den)?
                    }
                    _ => bail!("invalid vector query"),
                }
            }
            _ => bail!("invalid subspace query"),
        }))
    }))
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(drop)
}

#[cfg(test)]
mod tests;
