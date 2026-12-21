//! Normalize the input columns to integer units. Leave the statistical
//! quantities, comparisons and selection of distinct values to the engine.
use super::*;
use moments::Weights;

pub(super) fn observations(e: &V) -> Result<Vec<Q>> {
    let (kind, [data, qs @ ..]) = op(e)? else {
        bail!("missing observations")
    };
    if kind == "estimation" {
        return estimates(data, qs);
    }
    let Some(w) = moments::weights(data)? else {
        return Ok(vec![]);
    };
    if kind == "regression" {
        let (Some(x), Some(y)) = (column(&qs[0], &w)?, column(&qs[1], &w)?) else {
            return Ok(vec![]);
        };
        return fit(&w, &x, &y, &qs[2..]);
    }
    let mut out = vec![];
    for q in qs {
        if kind == "probabilities" {
            out.push(event(&w, q)?);
            continue;
        }
        let Some(x) = column(&q[1], &w)? else {
            continue;
        };
        out.push(match string(&q[0])? {
            "expectation" => mean(&w, &x),
            "variance" => cov(&w, &x, &x)?,
            "covariance" => {
                let Some(y) = column(&q[2], &w)? else {
                    continue;
                };
                cov(&w, &x, &y)?
            }
            _ => bail!("invalid moment"),
        });
    }
    Ok(out)
}

fn event(w: &Weights, q: &V) -> Result<Q> {
    let (kind, args) = op(q)?;
    let independent = kind == "independent";
    let given = args
        .get(if independent { 2 } else { 1 })
        .map(probability::mask)
        .transpose()?
        .unwrap_or(u64::MAX);
    let mass = |bits: u64| {
        let terms = w
            .entries
            .iter()
            .enumerate()
            .filter(|(i, _)| (given & bits) >> i & 1 != 0)
            .map(|(_, m)| m.to_string())
            .collect();
        format!("({})", sum(terms))
    };
    let a = probability::mask(&args[0])?;
    let t: Z = w
        .entries
        .iter()
        .enumerate()
        .filter(|(i, _)| (given >> i) & 1 != 0)
        .map(|(_, m)| m)
        .sum();
    let t = t.to_string();
    if !independent {
        return Ok(Q(mass(a), t));
    }
    let b = probability::mask(&args[1])?;
    let test = zero(&format!("{}*{t}-{}*{}", mass(a & b), mass(a), mass(b)));
    Ok(Q(test, nonzero(&t)))
}

type Column = (Vec<Z>, Z);
fn column(v: &V, w: &Weights) -> Result<Option<Column>> {
    moments::column(v, &w.entries)
}
fn mean(w: &Weights, x: &Column) -> Q {
    let terms = w
        .entries
        .iter()
        .zip(&x.0)
        .map(|(m, a)| format!("{m}*({})", coefficient(a)))
        .collect();
    Q(format!("({})", sum(terms)), coefficient(&(&w.total * &x.1)))
}
fn cov(w: &Weights, x: &Column, y: &Column) -> Result<Q> {
    let xy = (
        x.0.iter().zip(&y.0).map(|(a, b)| a * b).collect(),
        &x.1 * &y.1,
    );
    mean(w, &xy).combine("sub", &mean(w, x).combine("mul", &mean(w, y))?)
}
fn fit(w: &Weights, x: &Column, y: &Column, qs: &[V]) -> Result<Vec<Q>> {
    let (mx, my) = (mean(w, x), mean(w, y));
    let (xx, xy, yy) = (cov(w, x, x)?, cov(w, x, y)?, cov(w, y, y)?);
    let slope = |d: &str| Q(product(&xy.0, &xx.1), product(&xy.1, d));
    // With a constant predictor the residual variance is unchanged.
    // Predictions are common to every best line only at the predictor mean.
    let constant = zero(&xx.0);
    let safe = slope(&format!("({}+{constant})", xx.0));
    let explained = safe.combine("mul", &xy)?;
    let mse = yy.combine("sub", &explained)?;
    collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("slope", _) => slope(&xx.0),
            ("mse", _) => mse.clone(),
            ("rss", _) => mse.combine("mul", &Q(w.total.to_string(), w.denominator.to_string()))?,
            ("rsquared", _) => Q(product(&explained.0, &yy.1), product(&explained.1, &yy.0)),
            (kind, args) => {
                let at = if kind == "intercept" {
                    term(&j!(0))?
                } else {
                    term(&args[0])?
                };
                let offset = at.combine("sub", &mx)?;
                let valid = format!("(1-{constant}*{})", nonzero(&offset.0));
                let mut prediction = my.combine("add", &safe.combine("mul", &offset)?)?;
                prediction.1 = product(&prediction.1, &valid);
                if kind == "residual" {
                    term(&args[1])?.combine("sub", &prediction)?
                } else {
                    prediction
                }
            }
        })
    }))
}

// Uncombined paths, each with a weight and a symbolic estimate. A repeated
// binary draw can be grouped by multiplicity without enumerating 2^n paths.
type Paths = Vec<(Z, Q)>;
fn join(op: &str, a: &Paths, b: &Paths) -> Result<Paths> {
    ensure!(a.len() * b.len() <= 256, "sampling expansion limit");
    let mut out = vec![];
    let mut bytes = 0;
    for (m, x) in a {
        for (n, y) in b {
            let z = x.combine(op, y)?;
            bytes += z.0.len() + z.1.len();
            ensure!(bytes < 65536, "sampling expansion limit");
            out.push((m * n, z));
        }
    }
    Ok(out)
}
fn paths(d: &V) -> Result<Paths> {
    Ok(match op(d)? {
        ("point", [x]) => vec![(Z::one(), term(x)?)],
        ("sample", [w, x]) => {
            let Some(w) = moments::weights(w)? else {
                return Ok(vec![]);
            };
            let Some((xs, den)) = column(x, &w)? else {
                return Ok(vec![]);
            };
            w.entries
                .into_iter()
                .zip(xs)
                .filter(|(m, _)| !m.is_zero())
                .map(|(m, x)| (m, Q(format!("({x})"), den.to_string())))
                .collect()
        }
        (kind @ ("add" | "sub" | "mul" | "min" | "max"), [a, b]) => {
            join(kind, &paths(a)?, &paths(b)?)?
        }
        (kind, [n, source]) => {
            let n = n.as_u64().context("missing sample size")? as u32;
            let base = paths(source)?;
            if n == 0 || base.is_empty() {
                return Ok(vec![]);
            }
            let op = match kind {
                "average" | "sum" => "add",
                "maximum" => "max",
                "minimum" => "min",
                _ => "mul",
            };
            let mut out = base.clone();
            if let [(u, x), (v, y)] = base.as_slice()
                && op == "add"
                && x.1 == y.1
            {
                out.clear();
                let mut choose = Z::one();
                for i in 0..=n {
                    let val = Q(format!("({i}*{}+{}*{})", x.0, n - i, y.0), x.1.clone());
                    out.push((&choose * u.pow(i) * v.pow(n - i), val));
                    choose = choose * (n - i) / (i + 1);
                }
            } else {
                for _ in 1..n {
                    out = join(op, &out, &base)?
                }
            }
            if kind == "average" {
                for (_, x) in &mut out {
                    x.1 = denominator(&x.1, &n.to_string())
                }
            }
            out
        }
        _ => bail!("unsupported sampling design"),
    })
}
fn estimates(d: &V, qs: &[V]) -> Result<Vec<Q>> {
    let paths = paths(d)?;
    if paths.is_empty() {
        return Ok(vec![]);
    }
    let total: Z = paths.iter().map(|(w, _)| w).sum();
    let avg = |f: &dyn Fn(&Q) -> Result<Q>| -> Result<Q> {
        let mut terms = vec![];
        for (w, x) in &paths {
            let mut y = f(x)?;
            y.0 = product(&w.to_string(), &y.0);
            terms.push(y);
        }
        let mut acc = if terms.iter().all(|t| t.1 == terms[0].1) {
            Q(
                format!(
                    "({})",
                    sum(terms
                        .chunks(12)
                        .map(|part| {
                            let block = sum(part.iter().map(|t| t.0.clone()).collect());
                            if terms.len() > 12 {
                                format!("({block})")
                            } else {
                                block
                            }
                        })
                        .collect())
                ),
                terms[0].1.clone(),
            )
        } else {
            terms
                .into_iter()
                .try_fold(Q("0".into(), "1".into()), |a, t| a.combine("add", &t))?
        };
        acc.1 = denominator(&acc.1, &total.to_string());
        Ok(acc)
    };
    let mut out = vec![];
    for q in qs {
        let (kind, args) = op(q)?;
        if kind == "support" {
            out.extend(paths.iter().map(|(_, x)| x.clone()));
            continue;
        }
        let mean = || avg(&|x| Ok(x.clone()));
        let target = if args.is_empty() {
            mean()?
        } else {
            term(&args[0])?
        };
        out.push(match kind {
            "expectation" => target,
            "bias" => mean()?.combine("sub", &target)?,
            "mass" | "cdf" => avg(&|x| {
                let (a, b) = x.cross(&target);
                Ok(Q(
                    compare(if kind == "mass" { "eq" } else { "le" }, &a, &b),
                    nonzero(&product(&x.1, &target.1)),
                ))
            })?,
            _ => avg(&|x| {
                let diff = x.combine("sub", &target)?;
                if kind == "mae" {
                    Ok(Q(format!("abs({})", diff.0), diff.1))
                } else {
                    diff.combine("mul", &diff)
                }
            })?,
        });
    }
    Ok(out)
}
