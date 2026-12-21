//! Finite tests and confidence sets. The candidate builds cumulative integer
//! tail counts, independently of Lean's sums of rational weights.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined test results and confidence labels or endpoints. Models use nonnegative weights of positive total and independent repeated draws. Include ties in each tail and reject when the p-value is at most the level. Model indices start at zero.";
pub(crate) const OPERATORS: &[&str] = &[
    "inference",
    "upper",
    "lower",
    "twosided",
    "models",
    "law",
    "pvalue",
    "reject",
    "size",
    "power",
    "beta",
    "confidence",
    "interval",
];

fn term(x: &V, size: &mut usize) -> Result<String> {
    let mut nodes = 0;
    let t = fractions::term(x, 1, &mut nodes)?;
    *size += nodes;
    ensure!(*size <= 256, "inference expressions too large");
    Ok(format!("{t}.eval"))
}

fn position(i: &V, len: usize) -> Result<usize> {
    let n = i.as_u64().context("expected a fixed model index")?;
    ensure!(n < len as u64, "model index out of range");
    Ok(n as usize)
}

// A sum of n independent draws from two points has at most n+1 values.
// Charge that bound even if a parameter later makes the support smaller.
fn design(d: &V, size: &mut usize, work: &mut usize) -> Result<(String, usize)> {
    let (base, repeat) = match op(d)? {
        (name @ ("average" | "sum"), [n, base]) => {
            let k = n
                .as_u64()
                .filter(|n| (1..=32).contains(n))
                .context("expected a fixed draw count from 1 to 32")?;
            (base, Some((name, k as usize)))
        }
        _ => (d, None),
    };
    let ("sample", [w, x]) = op(base)? else {
        bail!("expected a finite sample")
    };
    let (("weights", ws), ("values", xs)) = (op(w)?, op(x)?) else {
        bail!("expected weights and values")
    };
    ensure!(ws.len() <= 64, "at most 64 outcomes per model");
    let sample = format!(
        "(Estimation.Design.sample {} {})",
        moments::terms(ws, ws.len(), size)?,
        moments::terms(xs, ws.len(), size)?
    );
    let Some((name, k)) = repeat else {
        return Ok((sample, ws.len()));
    };
    ensure!(ws.len() <= 2, "repeated draws require at most two outcomes");
    *work += k * (k + 1) - 2;
    let f = if name == "sum" {
        "draws (· + ·)"
    } else {
        "average"
    };
    Ok((format!("(Estimation.Design.{f} {k} {sample})"), k + 1))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("inference", [tail, alpha, grid, qs @ ..]) = op(e)? else {
        bail!("expected a test tail, level and models")
    };
    let (t @ ("upper" | "lower" | "twosided"), []) = op(tail)? else {
        bail!("invalid test tail")
    };
    let ("models", ms) = op(grid)? else {
        bail!("expected models")
    };
    ensure!(
        ms.len() <= 16 && qs.len() <= 16,
        "at most 16 models and 16 queries"
    );
    let (mut size, mut work, mut results) = (0, 0, 0);
    let alpha = term(alpha, &mut size)?;
    let mut models = Vec::new();
    let mut supports = Vec::new();
    for m in ms {
        let ("law", [theta, d]) = op(m)? else {
            bail!("expected a parameter and sampling law")
        };
        let (source, support) = design(d, &mut size, &mut work)?;
        supports.push(support);
        models.push(format!("⟨{}, {source}⟩", term(theta, &mut size)?));
    }
    let at = |i| position(i, ms.len());
    let mut queries = Vec::new();
    for q in qs {
        results += 1;
        queries.push(match op(q)? {
            (name @ ("pvalue" | "reject"), [i, z]) => {
                let i = at(i)?;
                work += supports[i];
                format!("(.{name} {i} {})", term(z, &mut size)?)
            }
            ("size", [i]) => {
                let i = at(i)?;
                work += supports[i] * supports[i];
                format!("(.size {i})")
            }
            (name @ ("power" | "beta"), [i, j]) => {
                let (i, j) = (at(i)?, at(j)?);
                work += supports[i] * supports[j];
                format!("(.{name} {i} {j})")
            }
            (name @ ("confidence" | "interval"), [z]) => {
                work += supports.iter().sum::<usize>();
                results += if name == "interval" {
                    1
                } else {
                    ms.len().saturating_sub(1)
                };
                format!("(.{name} {})", term(z, &mut size)?)
            }
            _ => bail!("invalid inference query"),
        });
    }
    ensure!(
        work <= limits::STATES && results <= 64,
        "inference workload too large"
    );
    Ok(format!(
        "(Inference.solve Inference.{t} {alpha} [{}] [{}])",
        models.join(", "),
        queries.join(", ")
    ))
}

// Translate the displayed model directly into ordered independent draws.
pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::{column, fraction};
    fn sample(d: &V) -> Result<String> {
        let ("sample", [w, x]) = op(d)? else {
            bail!("missing finite sample")
        };
        Ok(format!(
            "(Estimation.Design.sample {} {})",
            column(w, "weights")?,
            column(x, "values")?
        ))
    }
    let ("inference", [tail, level, grid, qs @ ..]) = op(e)? else {
        bail!("missing inference data")
    };
    let score = match op(tail)? {
        ("upper", []) => "fun _ x => x",
        ("lower", []) => "fun _ x => -x",
        ("twosided", []) => "fun t x => Rat.abs (x-t)",
        _ => bail!("unknown score"),
    };
    let ("models", laws) = op(grid)? else {
        bail!("missing models")
    };
    let mut ms = Vec::new();
    for law in laws {
        let ("law", [label, d]) = op(law)? else {
            bail!("missing model")
        };
        let design = match op(d)? {
            (tag @ ("sum" | "average"), [n, base]) => {
                let n = n.as_u64().context("missing sample size")?;
                let sum = format!(
                    "(Estimation.Design.draws (fun x y => x+y) {n} {})",
                    sample(base)?
                );
                if tag == "average" {
                    format!("(Estimation.Design.map (fun x => x / (({n} : Nat) : Rat)) {sum})")
                } else {
                    sum
                }
            }
            _ => sample(d)?,
        };
        ms.push(format!("⟨{}, {design}⟩", fraction(label)?));
    }
    let ix = |v: &V| v.as_u64().context("missing model index");
    let mut queries = Vec::new();
    for q in qs {
        queries.push(match op(q)? {
            ("pvalue", [i, z]) => format!(".pvalue {} {}", ix(i)?, fraction(z)?),
            ("reject", [i, z]) => format!(".reject {} {}", ix(i)?, fraction(z)?),
            ("size", [i]) => format!(".size {}", ix(i)?),
            ("power", [i, j]) => format!(".power {} {}", ix(i)?, ix(j)?),
            ("beta", [i, j]) => format!(".beta {} {}", ix(i)?, ix(j)?),
            ("confidence", [z]) => format!(".confidence {}", fraction(z)?),
            ("interval", [z]) => format!(".interval {}", fraction(z)?),
            _ => bail!("unknown inference query"),
        });
    }
    Ok(format!(
        "(Inference.reading ({score}) {} [{}] [{}])",
        fraction(level)?,
        ms.join(", "),
        queries.join(", ")
    ))
}

pub(crate) fn score(tail: &str, theta: &Fraction, x: &Fraction) -> Fraction {
    match tail {
        "lower" => Fraction(-&x.0, x.1.clone()),
        "twosided" => Fraction::new((&x.0 * &theta.1 - &theta.0 * &x.1).abs(), &x.1 * &theta.1)
            .expect("positive score denominator"),
        _ => x.clone(),
    }
}

struct Law {
    label: Fraction,
    samples: Map<Fraction, Z>,
    tails: Map<Fraction, Z>,
    total: Z,
}

impl Law {
    fn new(tail: &str, label: Fraction, samples: Map<Fraction, Z>) -> Result<Self> {
        let mut tails = Map::<Fraction, Z>::new();
        for (x, w) in &samples {
            *tails.entry(score(tail, &label, x)).or_default() += w;
        }
        let mut total = Z::zero();
        for w in tails.values_mut().rev() {
            total += &*w;
            *w = total.clone();
        }
        ensure!(total.bits() <= 8192, "total model weight too large");
        Ok(Self {
            label,
            samples,
            tails,
            total,
        })
    }

    fn count(&self, tail: &str, z: &Fraction) -> Z {
        let threshold = score(tail, &self.label, z);
        self.tails
            .range(threshold..)
            .next()
            .map(|(_, n)| n.clone())
            .unwrap_or_default()
    }

    fn rejects(&self, tail: &str, level: &Fraction, z: &Fraction) -> bool {
        self.count(tail, z) * &level.1 <= &self.total * &level.0
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("inference", [tail, alpha, grid, qs @ ..]) = op(e)? else {
        bail!("missing inference data")
    };
    let (tail @ ("upper" | "lower" | "twosided"), []) = op(tail)? else {
        bail!("invalid tail")
    };
    let Some(level) = fractions::eval(alpha)?.filter(|x| !x.0.is_negative() && x.0 <= x.1) else {
        return Ok(vec![]);
    };
    let mut ms = Vec::new();
    let mut work = 0;
    for law in op(grid)?.1 {
        let ("law", [label, d]) = op(law)? else {
            bail!("invalid model")
        };
        let Some(label) = fractions::eval(label)? else {
            return Ok(vec![]);
        };
        let samples = estimation::table(d, &mut work)?;
        if samples.is_empty() {
            return Ok(vec![]);
        }
        ms.push(Law::new(tail, label, samples)?);
    }
    let at = |i| -> Result<&Law> { Ok(&ms[position(i, ms.len())?]) };
    let mut out = vec![];
    for q in qs {
        let (name, args) = op(q)?;
        match (name, args) {
            ("pvalue" | "reject", [i, z]) => {
                let m = at(i)?;
                out.push(fractions::eval(z)?.and_then(|z| {
                    if name == "pvalue" {
                        Fraction::new(m.count(tail, &z), m.total.clone())
                    } else {
                        Some(Fraction(
                            Z::from(u8::from(m.rejects(tail, &level, &z))),
                            Z::one(),
                        ))
                    }
                }));
            }
            ("size", [i]) | ("power" | "beta", [i, _]) => {
                let m = at(i)?;
                let a = if name == "size" { m } else { at(&args[1])? };
                let n = a
                    .samples
                    .iter()
                    .filter(|(x, _)| m.rejects(tail, &level, x) != (name == "beta"))
                    .map(|(_, w)| w)
                    .sum();
                out.push(Fraction::new(n, a.total.clone()));
            }
            ("confidence" | "interval", [z]) => {
                let obs = fractions::eval(z)?;
                let labels = ms
                    .iter()
                    .filter(|m| obs.as_ref().is_some_and(|z| !m.rejects(tail, &level, z)))
                    .map(|m| m.label.clone());
                if name == "confidence" {
                    out.extend(labels.map(Some));
                } else {
                    out.push(labels.clone().min());
                    out.push(labels.max());
                }
            }
            _ => bail!("invalid inference query"),
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
