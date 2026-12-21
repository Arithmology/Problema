//! Exact distributions of finite estimators. Rust collects integer
//! multiplicities in an ordered map. Lean checks the rational weights.
use super::*;
use fractions::Fraction;

pub(crate) use reference::estimation as reading;
pub(crate) const WORDING: &str = "Choose $x from distinct defined results for the sampling distribution. Repeated draws and combined samples are independent. Weights must be defined and nonnegative with positive total. Estimates must be defined at every positive weight.";
pub(crate) const OPERATORS: &[&str] = &[
    "estimation",
    "sample",
    "point",
    "average",
    "sum",
    "minimum",
    "maximum",
    "support",
    "mass",
    "cdf",
    "bias",
    "mae",
];

fn design(e: &V, depth: usize, size: &mut usize) -> Result<String> {
    *size += 1;
    ensure!(depth <= 12 && *size <= 256, "sampling design too large");
    let child = |d, size: &mut usize| design(d, depth + 1, size);
    Ok(match op(e)? {
        ("sample", [w, x]) => {
            let (("weights", ws), ("values", xs)) = (op(w)?, op(x)?) else {
                bail!("expected sample weights and estimates")
            };
            ensure!(ws.len() <= 64, "at most 64 sample outcomes");
            format!(
                "(Estimation.Design.sample {} {})",
                moments::terms(ws, ws.len(), size)?,
                moments::terms(xs, ws.len(), size)?
            )
        }
        ("point", [x]) => format!(
            "(Estimation.Design.sample [some 1] {})",
            moments::terms(std::slice::from_ref(x), 1, size)?
        ),
        (name @ ("add" | "sub" | "mul" | "min" | "max"), [x, y]) => {
            let combine = match name {
                "add" => "(· + ·)",
                "sub" => "(· - ·)",
                "mul" => "(· * ·)",
                "min" => "Min.min",
                _ => "Max.max",
            };
            format!(
                "(Estimation.Design.join {combine} {} {})",
                child(x, size)?,
                child(y, size)?
            )
        }
        (name @ ("average" | "sum" | "product" | "minimum" | "maximum"), [n, d]) => {
            let k = n
                .as_u64()
                .filter(|&n| n <= 64)
                .context("expected a fixed sample size from 0 to 64")?;
            let method = match name {
                "average" => "average",
                "sum" => "draws (· + ·)",
                "product" => "draws (· * ·)",
                "minimum" => "extreme true",
                _ => "extreme false",
            };
            format!("(Estimation.Design.{method} {k} {})", child(d, size)?)
        }
        _ => bail!("invalid sampling design"),
    })
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("estimation", [d, qs @ ..]) = op(e)? else {
        bail!("expected a sampling design")
    };
    ensure!(qs.len() <= 64, "at most 64 estimation queries");
    let mut size = 0;
    let input = design(d, 1, &mut size)?;
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            (name @ ("support" | "expectation" | "variance"), []) => format!(".{name}"),
            (name @ ("mass" | "cdf" | "bias" | "mse" | "mae"), [v]) => {
                let mut nodes = 0;
                let t = fractions::term(v, 1, &mut nodes)?;
                size += nodes;
                ensure!(size <= 256, "estimation expressions too large");
                format!("(.{name} {t}.eval)")
            }
            _ => bail!("invalid estimation query"),
        })
    }))?;
    Ok(format!(
        "(Estimation.solve {input} [{}])",
        queries.join(", ")
    ))
}

pub(crate) type Table = Map<Fraction, Z>;

fn ratio(n: Z, d: Z) -> Result<Fraction> {
    let q = Fraction::new(n, d).context("invalid distribution denominator")?;
    ensure!(
        q.0.bits() <= 8192 && q.1.bits() <= 8192,
        "estimate too large"
    );
    Ok(q)
}

fn combine(name: &str, x: &Fraction, y: &Fraction) -> Result<Fraction> {
    match name {
        "add" | "sum" | "average" => ratio(&x.0 * &y.1 + &y.0 * &x.1, &x.1 * &y.1),
        "sub" => ratio(&x.0 * &y.1 - &y.0 * &x.1, &x.1 * &y.1),
        "mul" | "product" => ratio(&x.0 * &y.0, &x.1 * &y.1),
        "min" => Ok(x.min(y).clone()),
        "max" => Ok(x.max(y).clone()),
        _ => bail!("invalid combination"),
    }
}

fn join(name: &str, a: &Table, b: &Table, work: &mut usize) -> Result<Table> {
    *work += a.len() * b.len();
    ensure!(*work <= limits::STATES, "too many sample combinations");
    let mut output = Table::new();
    for (x, u) in a {
        for (y, v) in b {
            let weight = output.entry(combine(name, x, y)?).or_default();
            *weight += u * v;
            ensure!(
                weight.bits() <= 8192 && output.len() <= 64,
                "sampling distribution too large"
            );
        }
    }
    Ok(output)
}

// An extreme lies in the prefix iff every independent draw does. Use
// descending prefixes for minima. Multiplicities stay exact until normalization.
fn extrema(mut xs: Table, least: bool, k: u32, work: &mut usize) -> Result<Table> {
    *work += xs.len();
    ensure!(*work <= limits::STATES, "too many sample combinations");
    let (mut sum, mut previous) = (Z::zero(), Z::zero());
    let visit = |weight: &mut Z| -> Result<()> {
        sum += &*weight;
        // A sum of at most 64 allowed output weights has at most 8198 bits.
        ensure!(
            (sum.bits() - 1) * u64::from(k) < 8198,
            "sampling distribution too large"
        );
        let next = sum.pow(k);
        *weight = &next - &previous;
        ensure!(weight.bits() <= 8192, "sampling distribution too large");
        previous = next;
        Ok(())
    };
    if least {
        xs.values_mut().rev().try_for_each(visit)?;
    } else {
        xs.values_mut().try_for_each(visit)?;
    }
    Ok(xs)
}

pub(crate) fn table(d: &V, work: &mut usize) -> Result<Table> {
    Ok(match op(d)? {
        ("sample", [weights, values]) => {
            let Some(w) = moments::weights(weights)? else {
                return Ok(Table::new());
            };
            let Some((xs, dx)) = moments::column(values, &w.entries)? else {
                return Ok(Table::new());
            };
            let mut out = Table::new();
            for (x, m) in xs.into_iter().zip(w.entries) {
                if !m.is_zero() {
                    let weight = out.entry(ratio(x, dx.clone())?).or_default();
                    *weight += m;
                    ensure!(weight.bits() <= 8192, "sample weight too large");
                }
            }
            out
        }
        ("point", [x]) => fractions::eval(x)?
            .into_iter()
            .map(|v| (v, Z::one()))
            .collect(),
        (name @ ("add" | "sub" | "mul" | "min" | "max"), [x, y]) => {
            join(name, &table(x, work)?, &table(y, work)?, work)?
        }
        (name, [n, x]) => {
            let k = n
                .as_u64()
                .filter(|&v| v <= 64)
                .context("invalid sample size")?;
            if k == 0 {
                return Ok(Table::new());
            }
            let base = table(x, work)?;
            if k == 1 {
                return Ok(base);
            }
            if matches!(name, "minimum" | "maximum") {
                return extrema(base, name == "minimum", k as u32, work);
            }
            let mut out = base.clone();
            for _ in 1..k {
                out = join(name, &out, &base, work)?;
            }
            if name == "average" {
                let mut scaled = Table::new();
                for (v, w) in out {
                    scaled.insert(ratio(v.0, v.1 * k)?, w);
                }
                scaled
            } else {
                out
            }
        }
        _ => bail!("invalid sampling design"),
    })
}

fn mean(xs: &Table, total: &Z, f: impl Fn(&Fraction) -> Result<Fraction>) -> Result<Fraction> {
    let mut sum = Fraction(Z::zero(), Z::one());
    for (x, w) in xs {
        let v = f(x)?;
        sum = ratio(&sum.0 * &v.1 + v.0 * w * &sum.1, sum.1 * v.1)?;
    }
    ratio(sum.0, sum.1 * total)
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    answers(e, &table(&e[1], &mut 0)?)
}

pub(crate) fn answers(e: &V, xs: &Table) -> Result<Vec<Option<Fraction>>> {
    let [_, qs @ ..] = op(e)?.1 else {
        bail!("missing sampling design")
    };
    if xs.is_empty() {
        return Ok(vec![]);
    }
    let total: Z = xs.values().sum();
    let mut answers = Vec::new();
    for q in qs {
        let (name, args) = op(q)?;
        if name == "support" {
            answers.extend(xs.keys().cloned().map(Some));
            continue;
        }
        let m = || mean(xs, &total, |v| Ok(v.clone()));
        let target = match args {
            [] if name == "expectation" => {
                answers.push(Some(m()?));
                continue;
            }
            [] if name == "variance" => m()?,
            [t] => {
                let Some(v) = fractions::eval(t)? else {
                    continue;
                };
                v
            }
            _ => bail!("invalid estimation query"),
        };
        answers.push(Some(match name {
            "bias" => combine("sub", &m()?, &target)?,
            "mass" => ratio(xs.get(&target).cloned().unwrap_or_default(), total.clone())?,
            "cdf" => ratio(xs.range(..=target).map(|(_, w)| w).sum(), total.clone())?,
            "variance" | "mse" | "mae" => mean(xs, &total, |x| {
                let v = combine("sub", x, &target)?;
                if name == "mae" {
                    Ok(Fraction(v.0.abs(), v.1))
                } else {
                    combine("mul", &v, &v)
                }
            })?,
            _ => bail!("invalid estimation query"),
        }));
    }
    Ok(answers)
}
