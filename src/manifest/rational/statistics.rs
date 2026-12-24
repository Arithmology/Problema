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
                    balanced_sum(&terms.iter().map(|t| t.0.clone()).collect::<Vec<_>>())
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

// Several predictors. Unknown coordinates u solve the normal equations
// G u = H of the design in integer units. A linear result is shared by
// every minimizer exactly when its gradient g' is G u for some u, and then
// it equals u.H. Each system lists equations that must all vanish. Systems
// may reuse the same coordinates, since only one of them has to hold.
const DESIGN: [&str; 9] = ["a", "b", "c", "d", "e", "f", "g", "h", "j"];
pub(super) struct Design {
    pub(super) systems: Vec<Vec<String>>,
    pub(super) definitions: serde_json::Map<String, V>,
}
pub(super) fn design(e: &V, vars: &mut V) -> Result<Design> {
    let mut out = Design {
        systems: vec![],
        definitions: Default::default(),
    };
    let [data, x, y, qs @ ..] = op(e)?.1 else {
        bail!("missing regression data")
    };
    let Some(w) = moments::weights(data)? else {
        return Ok(out);
    };
    let mut columns = vec![];
    for c in op(x)?.1 {
        let Some(col) = column(c, &w)? else {
            return Ok(out);
        };
        columns.push(col);
    }
    let Some((ys, dy)) = column(y, &w)? else {
        return Ok(out);
    };
    let n = columns.len() + 1;
    ensure!(n <= DESIGN.len(), "too many predictors for one declaration");
    // Integer design entries, the intercept column first.
    let entry = |i: usize, l: usize| -> Z {
        if l == 0 {
            Z::one()
        } else {
            columns[l - 1].0[i].clone()
        }
    };
    let rows: Vec<usize> = (0..w.entries.len())
        .filter(|&i| !w.entries[i].is_zero())
        .collect();
    let weighted = |f: &dyn Fn(usize) -> Vec<Z>| -> String {
        let terms = rows
            .iter()
            .filter_map(|&i| {
                let mut fs = vec![w.entries[i].clone()];
                fs.extend(f(i));
                (!fs.iter().any(Z::is_zero))
                    .then(|| fs.iter().map(coefficient).collect::<Vec<_>>().join("*"))
            })
            .collect();
        format!("({})", sum(terms))
    };
    let mut define = |name: String, value: String| {
        out.definitions.insert(name.clone(), j!({ "value": value }));
        name
    };
    let mut gram = vec![vec![String::new(); n]; n];
    for l in 0..n {
        for m in l..n {
            let name = define(
                format!("wzz{l}_{m}"),
                weighted(&|i| vec![entry(i, l), entry(i, m)]),
            );
            gram[l][m] = name.clone();
            gram[m][l] = name;
        }
    }
    let cross: Vec<String> = (0..n)
        .map(|l| {
            let value = weighted(&|i| vec![entry(i, l), ys[i].clone()]);
            define(format!("wzy{l}"), value)
        })
        .collect();
    let squares = define(
        "wyy".into(),
        weighted(&|i| vec![ys[i].clone(), ys[i].clone()]),
    );
    let level = define("wy".into(), weighted(&|i| vec![ys[i].clone()]));
    // Each row of G u = r, with a nonzero scale on that row.
    let normal = |scale: &[String], r: &[String]| -> Vec<String> {
        (0..n)
            .map(|l| {
                let terms = (0..n)
                    .map(|m| format!("{}*{}", gram[l][m], DESIGN[m]))
                    .collect();
                format!("{}*({})-{}", scale[l], sum(terms), r[l])
            })
            .collect()
    };
    let explained = format!(
        "({})",
        sum((0..n)
            .map(|l| format!("{}*{}", cross[l], DESIGN[l]))
            .collect())
    );
    let ones = vec!["1".to_owned(); n];
    let dy = coefficient(&dy);
    let total = coefficient(&w.total);
    let residual = format!("({squares}-{explained})");
    let literal = |s: &str| s.bytes().all(|c| c.is_ascii_digit());
    let k = n - 1;
    for q in qs {
        let mut system = |value: String, guards: Vec<String>, rows: Vec<String>| {
            out.systems
                .push([value].into_iter().chain(rows).chain(guards).collect());
        };
        // The gradient of a linear result and the constant it is added to.
        let (gradient, offset) = match op(q)? {
            ("mse", []) => {
                let value = format!("{total}*{dy}^2*x-{residual}");
                system(value, vec![], normal(&ones, &cross));
                continue;
            }
            ("rss", []) => {
                let d = coefficient(&w.denominator);
                let value = format!("{d}*{dy}^2*x-{residual}");
                system(value, vec![], normal(&ones, &cross));
                continue;
            }
            ("rsquared", []) => {
                let v = format!("({total}*{squares}-{level}^2)");
                let value = format!("{v}*x-{v}+{total}*{residual}");
                system(value, vec![zero(&v)], normal(&ones, &cross));
                continue;
            }
            ("intercept", []) => (unit(0, n), Q("0".into(), "1".into())),
            ("coefficient", [j]) => (
                unit(crate::regression::index(j, k)?, n),
                Q("0".into(), "1".into()),
            ),
            ("predict", ts) if ts.len() == k => (point(ts)?, Q("0".into(), "1".into())),
            ("residual", [ts @ .., v]) if ts.len() == k => (point(ts)?, term(v)?),
            _ => bail!("invalid regression query"),
        };
        if offset.1 == "0" || gradient.iter().any(|g| g.1 == "0") {
            continue;
        }
        // Row l carries g_l D_l, with D_0 = 1 and D_l the column's scale.
        let scale: Vec<String> = gradient.iter().map(|g| g.1.clone()).collect();
        let target: Vec<String> = gradient
            .iter()
            .enumerate()
            .map(|(l, g)| match l {
                0 => g.0.clone(),
                _ => product(&g.0, &coefficient(&columns[l - 1].1)),
            })
            .collect();
        let mut guards: Vec<String> = scale
            .iter()
            .chain([&offset.1])
            .filter(|d| !literal(d))
            .map(|d| zero(d))
            .collect();
        guards.dedup();
        // x = offset + u.H / dy, or offset - u.H / dy for a residual.
        let sign = if q[0] == "residual" { "+" } else { "-" };
        let Q(on, od) = offset;
        let value = format!("{dy}*{od}*x-{dy}*{on}{sign}{od}*{explained}");
        system(value, guards, normal(&scale, &target));
    }
    // Declare the coordinates only for equations that use them.
    if !out.systems.is_empty() {
        for v in &DESIGN[..n] {
            vars[*v] = j!("rational");
        }
    }
    Ok(out)
}
fn unit(j: usize, n: usize) -> Vec<Q> {
    (0..n)
        .map(|l| Q(u8::from(l == j).to_string(), "1".into()))
        .collect()
}
fn point(ts: &[V]) -> Result<Vec<Q>> {
    let mut g = vec![Q("1".into(), "1".into())];
    for t in ts {
        g.push(term(t)?);
    }
    Ok(g)
}
