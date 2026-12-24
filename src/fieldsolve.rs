//! Linear systems over the rationals, every finite field and every number
//! field. The candidate eliminates with exact field arithmetic. Lean proves
//! the field laws, the irreducibility of the modulus and the elimination.
use super::*;
use exact::{Elem, Field};
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined results of the linear system over the stated field. The field is the rationals, the integers modulo a prime, or one of these with a root r of a monic irreducible polynomial adjoined; adjoin lists the polynomial's coefficients of 1, r, r^2, ... below its leading 1. Field elements are written in the basis 1, r, r^2, ..., and part names the reported coordinate, counted from zero; residues are reported from 0 to p - 1. Each equation lists its right-hand side first. Coordinates start at zero. Indicators are 1 for true and 0 for false. The solution query requires a unique solution. Particular solutions set free coordinates to zero. Specified solutions use the supplied free coordinates. Kernel entries name a free column then a coordinate.";
pub(crate) const OPERATORS: &[&str] = &[
    "fieldsolve",
    "rationals",
    "modulo",
    "adjoin",
    "root",
    "part",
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

pub(crate) struct System<'a> {
    pub field: Field,
    pub part: usize,
    pub width: usize,
    pub rows: &'a [V],
    pub queries: &'a [V],
}

pub(crate) fn parse(e: &V) -> Result<System<'_>> {
    let ("fieldsolve", [field, part, size, equations, queries @ ..]) = op(e)? else {
        bail!("expected a linear system over a field")
    };
    let field = exact::field(field)?;
    let ("part", [j]) = op(part)? else {
        bail!("expected the reported part")
    };
    let part = small(j)?;
    ensure!(
        (0..field.degree() as i128).contains(&part),
        "part outside the field's coordinates"
    );
    let width = small(size)?;
    ensure!((0..=12).contains(&width), "expected 0 to 12 unknowns");
    let ("equations", rows) = op(equations)? else {
        bail!("expected equations")
    };
    ensure!(
        rows.len() <= 16 && queries.len() <= 64,
        "at most 16 rows and 64 queries"
    );
    ensure!(
        field.degree() * width.max(1) as usize <= 48,
        "at most 48 coordinates over the base field"
    );
    Ok(System {
        field,
        part: part as usize,
        width: width as usize,
        rows,
        queries,
    })
}

fn coordinate(v: &V, n: usize) -> Result<usize> {
    let i = small(v)?;
    ensure!((0..n as i128).contains(&i), "coordinate outside system");
    Ok(i as usize)
}

fn entries<'a>(v: &'a V, tag: &str, len: usize) -> Result<&'a [V]> {
    let (name, xs) = op(v)?;
    ensure!(name == tag && xs.len() == len, "invalid {tag} width or tag");
    Ok(xs)
}

fn queries<'a>(
    s: &System<'a>,
    mut values: impl FnMut(&'a V) -> Result<String>,
) -> Result<Vec<String>> {
    let n = s.width;
    let index = |v| coordinate(v, n);
    collect(s.queries.iter().map(|q| {
        Ok(match op(q)? {
            (tag @ ("rank" | "nullity" | "consistent" | "determined"), []) => format!(".{tag}"),
            (tag @ ("solution" | "particular"), [i]) => format!(".{tag} {}", index(i)?),
            ("isfree", [i]) => format!(".isFree {}", index(i)?),
            ("kernel", [j, i]) => format!(".kernel {} {}", index(j)?, index(i)?),
            ("specified", [i, v]) => format!(".specified {} {}", index(i)?, values(v)?),
            _ => bail!("invalid linear system query"),
        })
    }))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let s = parse(e)?;
    let mut nodes = 0;
    let mut column = |v: &V, tag: &str, len: usize| -> Result<String> {
        let terms = collect(
            entries(v, tag, len)?
                .iter()
                .map(|x| exact::term(x, &mut nodes)),
        )?;
        Ok(format!("([{}].map (Number.Term.eval K))", terms.join(", ")))
    };
    let rows = collect(s.rows.iter().map(|r| column(r, "equation", s.width + 1)))?;
    let qs = queries(&s, |v| column(v, "values", s.width))?;
    Ok(format!(
        "(let K : Number.Field := {}; FieldSystem.solve K {} {} [{}] [{}])",
        exact::lean(&s.field),
        s.part,
        s.width,
        rows.join(", "),
        qs.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let s = parse(e)?;
    let column = |v: &V, tag: &str, len: usize| -> Result<String> {
        let xs = collect(entries(v, tag, len)?.iter().map(exact::meaning))?;
        Ok(format!("[{}]", xs.join(", ")))
    };
    let rows = collect(s.rows.iter().map(|r| column(r, "equation", s.width + 1)))?;
    let qs = queries(&s, |v| column(v, "values", s.width))?;
    Ok(format!(
        "(let K : Number.Field := {}; FieldSystem.reading K {} {} [{}] [{}])",
        reference::field(&op(e)?.1[0])?,
        s.part,
        s.width,
        rows.join(", "),
        qs.join(", ")
    ))
}

fn column(f: &Field, v: &V) -> Result<Option<Vec<Elem>>> {
    op(v)?.1.iter().map(|x| exact::eval(f, x)).collect()
}

// Reduce the augmented system [b | A] in place, as in the rational family.
pub(crate) fn reduce(f: &Field, rows: &mut [Vec<Elem>], n: usize) -> (Vec<Option<usize>>, usize) {
    let mut pivots = vec![None; n];
    let mut rank = 0;
    for (j, slot) in pivots.iter_mut().enumerate() {
        let Some(p) = (rank..rows.len()).find(|&r| !f.is_zero(&rows[r][j + 1])) else {
            continue;
        };
        rows.swap(p, rank);
        let inverse = f.inv(&rows[rank][j + 1]).expect("nonzero pivot");
        for v in &mut rows[rank] {
            *v = f.mul(v, &inverse);
        }
        let pivot = rows[rank].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i == rank || f.is_zero(&row[j + 1]) {
                continue;
            }
            let factor = row[j + 1].clone();
            for (x, y) in row.iter_mut().zip(&pivot) {
                *x = f.sub(x, &f.mul(&factor, y));
            }
        }
        *slot = Some(rank);
        rank += 1;
    }
    (pivots, rank)
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let s = parse(e)?;
    let (f, n) = (&s.field, s.width);
    let mut rows = vec![];
    for r in s.rows {
        entries(r, "equation", n + 1)?;
        let Some(row) = column(f, r)? else {
            return Ok(vec![]);
        };
        rows.push(row);
    }
    let (pivots, rank) = reduce(f, &mut rows, n);
    let consistent = rows[rank..].iter().all(|r| f.is_zero(&r[0]));
    let unique = consistent && rank == n;
    let count = |k: usize| Some(Fraction(k.into(), Z::one()));
    let part = |x: Elem| Some(x[s.part].clone());
    let index = |v| coordinate(v, n);
    let particular = |i: usize| pivots[i].map_or_else(|| f.int(&Z::zero()), |r| rows[r][0].clone());
    collect(s.queries.iter().map(|q| {
        Ok(match op(q)? {
            ("rank", []) => count(rank),
            ("nullity", []) => count(n - rank),
            ("consistent", []) => count(consistent.into()),
            ("determined", []) => count(unique.into()),
            ("isfree", [i]) => count(pivots[index(i)?].is_none().into()),
            ("solution", [i]) => {
                let i = index(i)?;
                if unique { part(particular(i)) } else { None }
            }
            ("particular", [i]) => {
                let i = index(i)?;
                if consistent {
                    part(particular(i))
                } else {
                    None
                }
            }
            ("specified", [i, v]) => {
                let i = index(i)?;
                entries(v, "values", n)?;
                let Some(u) = column(f, v)? else {
                    return Ok(None);
                };
                if !consistent {
                    None
                } else if let Some(r) = pivots[i] {
                    let mut x = rows[r][0].clone();
                    for (j, a) in u.iter().enumerate() {
                        if pivots[j].is_none() {
                            x = f.sub(&x, &f.mul(&rows[r][j + 1], a));
                        }
                    }
                    part(x)
                } else {
                    part(u[i].clone())
                }
            }
            ("kernel", [j, i]) => {
                let (j, i) = (index(j)?, index(i)?);
                if pivots[j].is_some() {
                    None
                } else if let Some(r) = pivots[i] {
                    part(f.neg(&rows[r][j + 1]))
                } else {
                    part(f.int(&Z::from(u8::from(i == j))))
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
