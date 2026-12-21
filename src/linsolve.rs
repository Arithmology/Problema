//! Simultaneous rational equations. The candidate solver uses Gauss-Jordan
//! reduction. Lean proves an independent forward elimination and back solve.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined results of the rational linear system. Each equation lists its right-hand side first. Coordinates start at zero. Indicators are 1 for true and 0 for false. The solution query requires a unique solution. Particular solutions set free coordinates to zero. Specified solutions use the supplied free coordinates. Kernel entries name a free column then a coordinate.";
pub(crate) const OPERATORS: &[&str] = &[
    "linsolve",
    "equations",
    "equation",
    "rank",
    "nullity",
    "consistent",
    "determined",
    "isfree",
    "solution",
    "particular",
    "specified",
    "kernel",
];

fn width(v: &V) -> Result<usize> {
    let n = small(v)?;
    ensure!((0..=12).contains(&n), "expected 0 to 12 unknowns");
    Ok(n as usize)
}

fn coordinate(v: &V, n: usize) -> Result<usize> {
    let i = small(v)?;
    ensure!((0..n as i128).contains(&i), "coordinate outside system");
    Ok(i as usize)
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("linsolve", [size, equations, qs @ ..]) = op(e)? else {
        bail!("expected a linear system")
    };
    let n = width(size)?;
    let ("equations", rows) = op(equations)? else {
        bail!("expected equations")
    };
    ensure!(
        rows.len() <= 16 && qs.len() <= 64,
        "at most 16 rows and 64 queries"
    );
    let mut nodes = 0;
    let mut column = |v, tag, len| -> Result<String> {
        let (name, xs) = op(v)?;
        ensure!(name == tag && xs.len() == len, "invalid {tag} width or tag");
        let terms = collect(xs.iter().map(|x| {
            let mut size = 0;
            let t = fractions::term(x, 1, &mut size)?;
            nodes += size;
            ensure!(nodes <= 256, "linear system expressions too large");
            Ok(t)
        }))?;
        Ok(format!("([{}].map Fraction.Term.eval)", terms.join(", ")))
    };
    let rows = collect(rows.iter().map(|r| column(r, "equation", n + 1)))?;
    let index = |v| coordinate(v, n);
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            (tag @ ("rank" | "nullity" | "consistent" | "determined"), []) => format!(".{tag}"),
            (tag @ ("solution" | "particular"), [i]) => format!(".{tag} {}", index(i)?),
            ("isfree", [i]) => format!(".isFree {}", index(i)?),
            ("kernel", [j, i]) => format!(".kernel {} {}", index(j)?, index(i)?),
            ("specified", [i, v]) => {
                format!(".specified {} {}", index(i)?, column(v, "values", n)?)
            }
            _ => bail!("invalid linear system query"),
        })
    }))?;
    Ok(format!(
        "(LinearSystem.solve {n} [{}] [{}])",
        rows.join(", "),
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let ("linsolve", [size, equations, qs @ ..]) = op(e)? else {
        bail!("missing system")
    };
    let n = width(size)?;
    let ("equations", rows) = op(equations)? else {
        bail!("missing equations")
    };
    let rows = collect(rows.iter().map(|r| reference::column(r, "equation")))?;
    let mut queries = vec![];
    for q in qs {
        queries.push(match op(q)? {
            ("rank", []) => ".rank".into(),
            ("nullity", []) => ".nullity".into(),
            ("consistent", []) => ".consistent".into(),
            ("determined", []) => ".determined".into(),
            ("isfree", [i]) => format!(".isFree {}", coordinate(i, n)?),
            ("solution", [i]) => format!(".solution {}", coordinate(i, n)?),
            ("particular", [i]) => format!(".particular {}", coordinate(i, n)?),
            ("specified", [i, v]) => format!(
                ".specified {} {}",
                coordinate(i, n)?,
                reference::column(v, "values")?
            ),
            ("kernel", [j, i]) => format!(".kernel {} {}", coordinate(j, n)?, coordinate(i, n)?),
            _ => bail!("invalid observation"),
        });
    }
    Ok(format!(
        "(LinearSystem.reading {n} [{}] [{}])",
        rows.join(", "),
        queries.join(", ")
    ))
}

type Row = Vec<Fraction>;

fn column(v: &V) -> Result<Option<Row>> {
    op(v)?.1.iter().map(fractions::eval).collect()
}

fn scalar(n: usize) -> Fraction {
    Fraction(n.into(), Z::one())
}

fn ratio(a: Z, b: Z) -> Result<Fraction> {
    let x = Fraction::new(a, b).context("zero pivot")?;
    ensure!(
        x.0.bits() <= 8192 && x.1.bits() <= 8192,
        "linear system value too large"
    );
    Ok(x)
}

fn subtract(x: &Fraction, c: &Fraction, y: &Fraction) -> Result<Fraction> {
    let d = &c.1 * &y.1;
    ratio(&x.0 * &d - &c.0 * &y.0 * &x.1, &x.1 * d)
}

// Reduce the augmented system [b | A] in place. Each pivot column
// contains a single 1 after reduction. All nonpivot rows have A = 0.
pub(crate) fn reduce(rows: &mut [Row], n: usize) -> Result<(Vec<Option<usize>>, usize)> {
    let mut pivots = vec![None; n];
    let mut rank = 0;
    for (j, slot) in pivots.iter_mut().enumerate() {
        let Some(p) = (rank..rows.len()).find(|&r| !rows[r][j + 1].0.is_zero()) else {
            continue;
        };
        rows.swap(p, rank);
        let divisor = rows[rank][j + 1].clone();
        for v in &mut rows[rank] {
            *v = ratio(&v.0 * &divisor.1, &v.1 * &divisor.0)?;
        }
        let pivot = rows[rank].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i == rank || row[j + 1].0.is_zero() {
                continue;
            }
            let factor = row[j + 1].clone();
            for (x, y) in row.iter_mut().zip(&pivot) {
                *x = subtract(x, &factor, y)?;
            }
        }
        *slot = Some(rank);
        rank += 1;
    }
    Ok((pivots, rank))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("linsolve", [size, equations, qs @ ..]) = op(e)? else {
        bail!("missing linear system")
    };
    let n = width(size)?;
    let mut rows = vec![];
    for r in op(equations)?.1 {
        let Some(row) = column(r)? else {
            return Ok(vec![]);
        };
        ensure!(row.len() == n + 1, "invalid system width");
        rows.push(row);
    }
    let (pivots, rank) = reduce(&mut rows, n)?;
    let consistent = rows[rank..].iter().all(|r| r[0].0.is_zero());
    let unique = consistent && rank == n;
    let index = |v| coordinate(v, n);
    let particular = |i: usize| pivots[i].map_or_else(|| scalar(0), |r| rows[r][0].clone());
    collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("rank", []) => Some(scalar(rank)),
            ("nullity", []) => Some(scalar(n - rank)),
            ("consistent", []) => Some(scalar(consistent.into())),
            ("determined", []) => Some(scalar(unique.into())),
            ("isfree", [i]) => Some(scalar(pivots[index(i)?].is_none().into())),
            ("solution", [i]) => unique.then_some(particular(index(i)?)),
            ("particular", [i]) => consistent.then_some(particular(index(i)?)),
            ("specified", [i, v]) => {
                let i = index(i)?;
                let Some(u) = column(v)? else { return Ok(None) };
                ensure!(u.len() == n, "invalid assignment width");
                if !consistent {
                    None
                } else if let Some(r) = pivots[i] {
                    let mut x = rows[r][0].clone();
                    for (j, a) in u.iter().enumerate() {
                        if pivots[j].is_none() {
                            x = subtract(&x, &rows[r][j + 1], a)?;
                        }
                    }
                    Some(x)
                } else {
                    Some(u[i].clone())
                }
            }
            ("kernel", [j, i]) => {
                let (j, i) = (index(j)?, index(i)?);
                if pivots[j].is_some() {
                    None
                } else if let Some(r) = pivots[i] {
                    let a = &rows[r][j + 1];
                    Some(Fraction(-&a.0, a.1.clone()))
                } else {
                    Some(scalar((i == j).into()))
                }
            }
            _ => bail!("invalid linear system observation"),
        })
    }))
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests;
