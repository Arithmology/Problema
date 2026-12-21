//! Rational spectra of 2×2 matrices. The candidate solver clears denominators
//! once, then works with integer eigenvectors and the inverse eigenbasis.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined rational spectral results for the two-by-two matrix. Indices start at zero. Tests give 1 if true and 0 if false. For rows (a,b), (c,d) and eigenvalue t, use the first nonzero vector among (b,t-a), (t-d,c), (1,0). Order columns by increasing eigenvalue and use the standard basis for scalar matrices. A missing matrix entry makes every result undefined.";
pub(crate) const OPERATORS: &[&str] = &[
    "spectrum",
    "eigenvalues",
    "eigenpair",
    "eigenvector",
    "diagonalizable",
    "basis",
    "diagonal",
    "projector",
];

fn fixed(i: &V) -> Result<usize> {
    match i.as_u64() {
        Some(i @ 0..=1) => Ok(i as usize),
        _ => bail!("expected a fixed spectral index 0 or 1"),
    }
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("spectrum", [m, qs @ ..]) = op(e)? else {
        bail!("expected a spectrum")
    };
    let ("matrix", [first, second]) = op(m)? else {
        bail!("expected a two-by-two matrix")
    };
    let mut size = 0;
    let mut row = |r| {
        let ("row", [x, y]) = op(r)? else {
            bail!("expected two matrix entries per row")
        };
        let x = fractions::term(x, 1, &mut size)?;
        let y = fractions::term(y, 1, &mut size)?;
        Ok(format!("[{x}.eval, {y}.eval]"))
    };
    let matrix = format!("[{}, {}]", row(first)?, row(second)?);
    let mut term =
        |x| -> Result<String> { Ok(format!("{}.eval", fractions::term(x, 1, &mut size)?)) };
    let mut count = 0;
    let mut queries = Vec::new();
    for q in qs {
        count += 1;
        queries.push(match op(q)? {
            ("eigenvalues", []) => {
                count += 1;
                ".eigenvalues".into()
            }
            ("diagonalizable", []) => ".diagonalizable".into(),
            ("eigenpair", [t, x, y]) => {
                format!("(.eigenpair {} {} {})", term(t)?, term(x)?, term(y)?)
            }
            ("eigenvector", [t, i]) => format!("(.eigenvector {} {})", term(t)?, fixed(i)?),
            ("basis", [i, j]) => format!("(.basis {} {})", fixed(i)?, fixed(j)?),
            ("diagonal", [i]) => format!("(.diagonal {})", fixed(i)?),
            ("projector", [t, i, j]) => {
                format!("(.projector {} {} {})", term(t)?, fixed(i)?, fixed(j)?)
            }
            _ => bail!("unknown spectrum query or invalid arguments"),
        });
        ensure!(
            count <= 64,
            "at most 64 spectral results before deduplication"
        );
    }
    Ok(format!(
        "(Spectrum.solve {matrix} [{}])",
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let ("spectrum", [m, qs @ ..]) = op(e)? else {
        bail!("missing spectral data")
    };
    let ("matrix", [a, b]) = op(m)? else {
        bail!("missing matrix rows")
    };
    let a = reference::column(a, "row")?;
    let b = reference::column(b, "row")?;
    let index = |v| -> Result<String> { Ok(format!("⟨{}, by decide⟩", fixed(v)?)) };
    let queries = collect(qs.iter().map(|q| {
        let code = match op(q)? {
            ("eigenvalues", []) => "eigenvalues".into(),
            ("eigenpair", [t, x, y]) => format!(
                "eigenpair {} {} {}",
                reference::fraction(t)?,
                reference::fraction(x)?,
                reference::fraction(y)?
            ),
            ("eigenvector", [t, i]) => {
                format!("eigenvector {} {}", reference::fraction(t)?, index(i)?)
            }
            ("diagonalizable", []) => "diagonalizable".into(),
            ("diagonal", [i]) => format!("diagonal {}", index(i)?),
            ("basis", [i, j]) => format!("basis {} {}", index(i)?, index(j)?),
            ("projector", [t, i, j]) => format!(
                "projector {} {} {}",
                reference::fraction(t)?,
                index(i)?,
                index(j)?
            ),
            _ => bail!("invalid spectral observation"),
        };
        Ok(format!("(.{code})"))
    }))?;
    Ok(format!(
        "(Spectrum.reading [{a}, {b}] [{}])",
        queries.join(", ")
    ))
}

// The eigenvalues of an integer matrix, when rational, are integers.
// A square discriminant has the same parity as the trace.
pub(crate) struct Plane {
    pub(crate) a: Z,
    pub(crate) b: Z,
    pub(crate) c: Z,
    pub(crate) d: Z,
    pub(crate) scale: Z,
}

impl Plane {
    pub(crate) fn new(rows: [&V; 2]) -> Result<Option<Self>> {
        let (("row", [a, b]), ("row", [c, d])) = (op(rows[0])?, op(rows[1])?) else {
            bail!("invalid spectral rows")
        };
        let (Some(a), Some(b), Some(c), Some(d)) = (
            fractions::eval(a)?,
            fractions::eval(b)?,
            fractions::eval(c)?,
            fractions::eval(d)?,
        ) else {
            return Ok(None);
        };
        let scale = a.1.lcm(&b.1).lcm(&c.1).lcm(&d.1);
        let [a, b, c, d] = [a, b, c, d].map(|f| f.0 * (&scale / f.1));
        Ok(Some(Self { a, b, c, d, scale }))
    }

    pub(crate) fn roots(&self) -> Option<[Z; 2]> {
        let tr = &self.a + &self.d;
        let det = &self.a * &self.d - &self.b * &self.c;
        let disc = &tr * &tr - det * 4u8;
        if disc.is_negative() {
            return None;
        }
        let r = disc.sqrt();
        (&r * &r == disc).then(|| [(&tr - &r) / 2, (tr + r) / 2])
    }

    pub(crate) fn vector(&self, t: &Z) -> [Z; 2] {
        if !self.b.is_zero() || t != &self.a {
            [self.b.clone(), t - &self.a]
        } else if t != &self.d || !self.c.is_zero() {
            [t - &self.d, self.c.clone()]
        } else {
            [self.scale.clone(), Z::zero()]
        }
    }

    fn eigenpair(&self, t: Fraction, x: Fraction, y: Fraction) -> bool {
        let (u, v) = (x.0 * y.1, y.0 * x.1);
        let k = t.0 * &self.scale;
        !(u.is_zero() && v.is_zero())
            && (&self.a * &u + &self.b * &v) * &t.1 == &k * &u
            && (&self.c * &u + &self.d * &v) * t.1 == k * v
    }

    fn rational(&self, z: &Z) -> Option<Fraction> {
        Fraction::new(z.clone(), self.scale.clone())
    }
}

fn indicator(b: bool) -> Option<Fraction> {
    Some(Fraction(Z::from(u8::from(b)), Z::one()))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("spectrum", [m, qs @ ..]) = op(e)? else {
        bail!("missing spectrum")
    };
    let ("matrix", [a, b]) = op(m)? else {
        bail!("missing matrix")
    };
    let Some(p) = Plane::new([a, b])? else {
        return Ok(vec![]);
    };
    let roots = p.roots();
    let locate = |t: &V| -> Result<Option<usize>> {
        let Some(f) = fractions::eval(t)? else {
            return Ok(None);
        };
        let n = f.0 * &p.scale;
        Ok(roots
            .as_ref()
            .and_then(|r| r.iter().position(|x| x * &f.1 == n)))
    };
    // Columns of scale * P. A vanishing determinant detects a defective root.
    let basis = roots.as_ref().and_then(|[x, y]| {
        let [v, w] = if p.a == p.d && p.b.is_zero() && p.c.is_zero() {
            [[p.scale.clone(), Z::zero()], [Z::zero(), p.scale.clone()]]
        } else {
            [p.vector(x), p.vector(y)]
        };
        let det = &v[0] * &w[1] - &v[1] * &w[0];
        (!det.is_zero()).then_some(([v, w], det))
    });
    let mut out = vec![];
    for q in qs {
        out.push(match op(q)? {
            ("eigenvalues", []) => {
                if let Some(r) = &roots {
                    out.extend(r.iter().map(|x| p.rational(x)));
                }
                continue;
            }
            ("eigenpair", [t, x, y]) => match (
                fractions::eval(t)?,
                fractions::eval(x)?,
                fractions::eval(y)?,
            ) {
                (Some(t), Some(x), Some(y)) => indicator(p.eigenpair(t, x, y)),
                _ => None,
            },
            ("eigenvector", [t, i]) => {
                let i = fixed(i)?;
                locate(t)?.and_then(|k| p.rational(&p.vector(&roots.as_ref()?[k])[i]))
            }
            ("diagonalizable", []) => indicator(basis.is_some()),
            ("diagonal", [i]) => {
                let i = fixed(i)?;
                basis.as_ref().and_then(|_| p.rational(&roots.as_ref()?[i]))
            }
            ("basis", [i, j]) => {
                let (i, j) = (fixed(i)?, fixed(j)?);
                basis.as_ref().and_then(|(cols, _)| p.rational(&cols[j][i]))
            }
            ("projector", [t, i, j]) => {
                let (i, j) = (fixed(i)?, fixed(j)?);
                match (locate(t)?, &basis, &roots) {
                    (Some(_), Some(_), Some([x, y])) if x == y => indicator(i == j),
                    (Some(k), Some((cols, det)), _) => {
                        // P Eₖ P⁻¹, with the adjugate indexed by column first.
                        let n = &cols[k][i] * &cols[1 - k][1 - j];
                        Fraction::new(if k == j { n } else { -n }, det.clone())
                    }
                    _ => None,
                }
            }
            _ => bail!("invalid spectral query"),
        });
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
