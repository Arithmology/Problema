//! Typed rational matrix expressions of orders 1 to 8. Lean stores the
//! minors of every set of columns and solves one system per column of an
//! inverse. The untrusted candidate uses pivoted row reduction.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined rational matrix results. Entry indices start at zero. An undefined operand or singular inverse makes its expression undefined.";
pub(crate) const OPERATORS: &[&str] = &[
    "matrices",
    "matrix",
    "identity",
    "scale",
    "transpose",
    "power",
    "entry",
    "entries",
    "trace",
    "determinant",
];

fn fixed(v: &V, max: usize) -> Result<usize> {
    v.as_u64()
        .filter(|&n| n <= max as u64)
        .map(|n| n as usize)
        .context("matrix index or size out of range")
}

fn row(v: &V) -> Result<&[V]> {
    let ("row", xs) = op(v)? else {
        bail!("expected a matrix row")
    };
    Ok(xs)
}

struct Compiled {
    m: usize,
    n: usize,
    degree: usize,
    code: String,
}

#[derive(Default)]
struct Budget {
    nodes: usize,
    work: usize,
}

impl Budget {
    fn term(&mut self, v: &V) -> Result<String> {
        let mut size = 0;
        let t = fractions::term(v, 1, &mut size)?;
        self.nodes += size;
        ensure!(self.nodes <= 256, "matrix expressions too large");
        Ok(format!("{t}.eval"))
    }

    fn compile(&mut self, e: &V, depth: usize) -> Result<Compiled> {
        self.nodes += 1;
        ensure!(
            depth <= 10 && self.nodes <= 256,
            "matrix expressions too large"
        );
        let (m, n, degree, code) = match op(e)? {
            ("matrix", rows) => {
                let m = rows.len();
                ensure!((1..=8).contains(&m), "expected 1 to 8 rows");
                let n = row(&rows[0])?.len();
                ensure!((1..=8).contains(&n), "expected 1 to 8 columns");
                let data = collect(rows.iter().map(|r| {
                    let xs = row(r)?;
                    ensure!(xs.len() == n, "ragged matrix");
                    Ok(format!(
                        "[{}]",
                        collect(xs.iter().map(|x| self.term(x)))?.join(", ")
                    ))
                }))?
                .join(", ");
                (m, n, 1, format!("literal {m} {n} [{data}]"))
            }
            ("identity", [size]) => {
                let n = fixed(size, 8)?;
                ensure!(n > 0, "expected positive order");
                (n, n, 0, format!("unit {n}"))
            }
            ("scale", [x, a]) => {
                let x = self.term(x)?;
                let a = self.compile(a, depth + 1)?;
                (a.m, a.n, 1 + a.degree, format!("scale {x} {}", a.code))
            }
            ("transpose", [a]) => {
                let a = self.compile(a, depth + 1)?;
                (a.n, a.m, a.degree, format!("transpose {}", a.code))
            }
            (tag @ ("add" | "sub" | "mul"), [x, y]) => {
                let a = self.compile(x, depth + 1)?;
                let b = self.compile(y, depth + 1)?;
                if tag == "mul" {
                    ensure!(a.n == b.m, "incompatible product dimensions");
                    self.work += a.m * a.n * b.n;
                } else {
                    ensure!((a.m, a.n) == (b.m, b.n), "matrix shapes differ");
                }
                (
                    a.m,
                    b.n,
                    a.degree + b.degree,
                    format!("{tag} {} {}", a.code, b.code),
                )
            }
            ("power", [x, e]) => {
                let a = self.compile(x, depth + 1)?;
                ensure!(a.m == a.n, "expected a square matrix");
                let k = fixed(e, 64)?;
                self.work += a.n.pow(3) * k;
                (a.n, a.n, a.degree * k, format!("power {} {k}", a.code))
            }
            ("inverse", [x]) => {
                let a = self.compile(x, depth + 1)?;
                ensure!(a.m == a.n, "inverse requires a square matrix");
                // Lean eliminates one system for each column.
                self.work += a.n.pow(4);
                (a.n, a.n, a.degree * a.n, format!("inverse {}", a.code))
            }
            _ => bail!("invalid matrix expression"),
        };
        ensure!(
            degree <= 64 && self.work <= limits::STATES,
            "matrix operation limit"
        );
        Ok(Compiled {
            m,
            n,
            degree,
            code: format!("(Matrix.Expr.{code})"),
        })
    }
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("matrices", qs) = op(e)? else {
        bail!("expected matrices")
    };
    ensure!(qs.len() <= 64, "at most 64 matrix queries");
    let mut budget = Budget::default();
    let mut count = 0;
    let mut out = vec![];
    for q in qs {
        let (tag, [x, args @ ..]) = op(q)? else {
            bail!("expected a matrix")
        };
        let a = budget.compile(x, 1)?;
        let t = a.code;
        count += 1;
        out.push(match (tag, args) {
            ("entries", []) => {
                count += a.m * a.n - 1;
                format!("(.entries {t})")
            }
            ("entry", [i, j]) => {
                let (i, j) = (fixed(i, a.m - 1)?, fixed(j, a.n - 1)?);
                format!("(.entry {t} ⟨{i}, by decide⟩ ⟨{j}, by decide⟩)")
            }
            ("trace", []) if a.m == a.n => format!("(.trace {t})"),
            ("determinant", []) if a.m == a.n => {
                // Each of the 2^n stored minors expands along up to n columns
                // and looks each one up by n keys. Order 8 measures half the
                // time of the largest product.
                budget.work += ((a.n * a.n) << a.n) / 8;
                ensure!(budget.work <= limits::STATES, "matrix operation limit");
                format!("(.determinant {t})")
            }
            _ => bail!("invalid query or matrix dimensions"),
        });
    }
    ensure!(
        count <= 64,
        "at most 64 matrix results before deduplication"
    );
    Ok(format!("(Matrix.solve [{}])", out.join(", ")))
}

// The displayed syntax is translated directly. Lean rechecks dimensions
// through the indices of Matrix.Expr and the entry and order proofs.
pub(crate) fn reading(e: &V) -> Result<String> {
    fn read(v: &V) -> Result<String> {
        let code = match op(v)? {
            ("matrix", rows) => {
                let m = rows.len();
                let n = row(rows.first().context("missing row")?)?.len();
                let rows = collect(rows.iter().map(|r| reference::column(r, "row")))?.join(", ");
                format!("literal {m} {n} [{rows}]")
            }
            ("identity", [n]) => format!("unit {}", fixed(n, 8)?),
            ("scale", [c, x]) => format!("scale {} {}", reference::fraction(c)?, read(x)?),
            ("transpose", [x]) => format!("transpose {}", read(x)?),
            ("inverse", [x]) => format!("inverse {}", read(x)?),
            ("power", [x, e]) => format!("power {} {}", read(x)?, fixed(e, 64)?),
            ("add", [x, y]) => format!("add {} {}", read(x)?, read(y)?),
            ("sub", [x, y]) => format!("sub {} {}", read(x)?, read(y)?),
            ("mul", [x, y]) => format!("mul {} {}", read(x)?, read(y)?),
            _ => bail!("unknown matrix expression"),
        };
        Ok(format!("(Matrix.Expr.{code})"))
    }
    let ("matrices", qs) = op(e)? else {
        bail!("expected matrices")
    };
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("entries", [x]) => format!("(.entries {})", read(x)?),
            ("entry", [x, i, j]) => format!(
                "(.entry {} ⟨{}, by decide⟩ ⟨{}, by decide⟩)",
                read(x)?,
                fixed(i, 7)?,
                fixed(j, 7)?
            ),
            ("trace", [x]) => format!("(.trace {})", read(x)?),
            ("determinant", [x]) => format!("(.determinant {})", read(x)?),
            _ => bail!("unknown matrix observation"),
        })
    }))?;
    Ok(format!("(Matrix.reading [{}])", queries.join(", ")))
}

type Grid = Vec<Vec<Fraction>>;

fn scalar(x: i32) -> Fraction {
    Fraction(x.into(), Z::one())
}

fn ratio(n: Z, d: Z) -> Result<Fraction> {
    let v = Fraction::new(n, d).context("zero pivot")?;
    ensure!(
        v.0.bits() <= 8192 && v.1.bits() <= 8192,
        "matrix coefficient too large"
    );
    Ok(v)
}

fn add(a: &Fraction, b: &Fraction) -> Result<Fraction> {
    ratio(&a.0 * &b.1 + &b.0 * &a.1, &a.1 * &b.1)
}

fn sub(a: &Fraction, b: &Fraction) -> Result<Fraction> {
    ratio(&a.0 * &b.1 - &b.0 * &a.1, &a.1 * &b.1)
}

fn mul(a: &Fraction, b: &Fraction) -> Result<Fraction> {
    ratio(&a.0 * &b.0, &a.1 * &b.1)
}

fn grid(m: usize, n: usize, f: impl Fn(usize, usize) -> Result<Fraction>) -> Result<Grid> {
    collect((0..m).map(|i| collect((0..n).map(|j| f(i, j)))))
}

fn identity(n: usize) -> Result<Grid> {
    grid(n, n, |i, j| Ok(scalar(i32::from(i == j))))
}

fn product(a: &Grid, b: &Grid) -> Result<Grid> {
    grid(a.len(), b[0].len(), |i, j| {
        a[i].iter()
            .zip(b)
            .try_fold(scalar(0), |s, (x, r)| add(&s, &mul(x, &r[j])?))
    })
}

// Row swaps reverse the sign. Pivot divisions are accounted for before
// reducing the augmented identity to obtain the inverse.
pub(crate) fn eliminate(mut a: Grid) -> Result<(Fraction, Option<Grid>)> {
    let n = a.len();
    let mut det = scalar(1);
    for (r, id) in a.iter_mut().zip(identity(n)?) {
        r.extend(id);
    }
    for k in 0..n {
        let Some(p) = (k..n).find(|&i| !a[i][k].0.is_zero()) else {
            return Ok((scalar(0), None));
        };
        if k != p {
            a.swap(p, k);
            det.0 = -det.0;
        }
        let pivot = a[k][k].clone();
        det = mul(&det, &pivot)?;
        for v in &mut a[k][k..] {
            *v = ratio(&v.0 * &pivot.1, &v.1 * &pivot.0)?;
        }
        let basis = a[k][k..].to_vec();
        for (i, r) in a.iter_mut().enumerate() {
            if i == k {
                continue;
            }
            let factor = r[k].clone();
            for (v, w) in r[k..].iter_mut().zip(&basis) {
                *v = sub(v, &mul(&factor, w)?)?;
            }
        }
    }
    Ok((
        det,
        Some(a.into_iter().map(|mut r| r.split_off(n)).collect()),
    ))
}

// Input has passed compile, including shape checks at every node.
pub(crate) fn evaluate(e: &V) -> Result<Option<Grid>> {
    let (tag, args) = op(e)?;
    let value = match (tag, args) {
        ("matrix", rows) => {
            let mut out = vec![];
            for r in rows {
                let Some(xs) = collect(row(r)?.iter().map(fractions::eval))?
                    .into_iter()
                    .collect::<Option<Vec<_>>>()
                else {
                    return Ok(None);
                };
                out.push(xs);
            }
            out
        }
        ("identity", [n]) => identity(fixed(n, 8)?)?,
        ("scale", [v, x]) => {
            let (Some(k), Some(a)) = (fractions::eval(v)?, evaluate(x)?) else {
                return Ok(None);
            };
            grid(a.len(), a[0].len(), |i, j| mul(&k, &a[i][j]))?
        }
        ("transpose", [x]) => {
            let Some(a) = evaluate(x)? else {
                return Ok(None);
            };
            grid(a[0].len(), a.len(), |i, j| Ok(a[j][i].clone()))?
        }
        ("power", [x, v]) => {
            let Some(a) = evaluate(x)? else {
                return Ok(None);
            };
            let mut b = identity(a.len())?;
            for _ in 0..fixed(v, 64)? {
                b = product(&b, &a)?;
            }
            b
        }
        ("inverse", [x]) => {
            let Some(a) = evaluate(x)? else {
                return Ok(None);
            };
            return Ok(eliminate(a)?.1);
        }
        (tag @ ("add" | "sub" | "mul"), [x, y]) => {
            let (Some(a), Some(b)) = (evaluate(x)?, evaluate(y)?) else {
                return Ok(None);
            };
            if tag == "mul" {
                product(&a, &b)?
            } else {
                let f = if tag == "add" { add } else { sub };
                grid(a.len(), a[0].len(), |i, j| f(&a[i][j], &b[i][j]))?
            }
        }
        _ => bail!("invalid matrix expression"),
    };
    Ok(Some(value))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let mut results = vec![];
    for q in op(e)?.1 {
        let (tag, [x, args @ ..]) = op(q)? else {
            bail!("missing matrix")
        };
        let Some(a) = evaluate(x)? else {
            if tag != "entries" {
                results.push(None);
            }
            continue;
        };
        let v = match (tag, args) {
            ("entry", [i, j]) => a[fixed(i, 7)?][fixed(j, 7)?].clone(),
            ("entries", []) => {
                results.extend(a.into_iter().flatten().map(Some));
                continue;
            }
            ("trace", []) => a
                .iter()
                .enumerate()
                .try_fold(scalar(0), |s, (i, r)| add(&s, &r[i]))?,
            ("determinant", []) => eliminate(a)?.0,
            _ => bail!("invalid matrix query"),
        };
        results.push(Some(v));
    }
    Ok(results)
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(drop)
}

#[cfg(test)]
mod tests;
