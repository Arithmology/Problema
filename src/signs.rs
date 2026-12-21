//! Sign charts on the real line. Rust probes sorted rational cells.
//! Lean works directly with one-sided signs at the unsorted cuts.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined results of the real sign queries. A sign tests the scale times the first product divided by the second. root(r,n) means (z-r) to power n. A pole fails the test. Each query restricts z to its region. possible and every give 1 for true and 0 for false. Only finite bounds contribute and least and greatest require attainment. Each predicate requires all its scalars.";
pub(crate) const OPERATORS: &[&str] = &[
    "signs",
    "roots",
    "root",
    "positive",
    "negative",
    "nonnegative",
    "nonpositive",
    "zero",
    "nonzero",
    "line",
    "above",
    "below",
    "at",
    "atmost",
    "atleast",
    "and",
    "or",
    "not",
    "possible",
    "every",
    "infimum",
    "supremum",
    "least",
    "greatest",
];

fn exponent(v: &V) -> Result<i128> {
    let n = small(v)?;
    ensure!(n > 0, "expected a fixed positive multiplicity");
    Ok(n)
}

#[derive(Default)]
struct Size {
    nodes: usize,
    cuts: usize,
}

impl Size {
    fn scalar(&mut self, v: &V) -> Result<String> {
        Ok(format!("{}.eval", fractions::term(v, 1, &mut self.nodes)?))
    }

    fn factors(&mut self, v: &V) -> Result<String> {
        let ("roots", rs) = op(v)? else {
            bail!("expected a product of root factors")
        };
        self.cuts += rs.len();
        let data = collect(rs.iter().map(|r| {
            let ("root", [v, n]) = op(r)? else {
                bail!("expected root and multiplicity")
            };
            Ok(format!("({}, {})", self.scalar(v)?, exponent(n)?))
        }))?;
        Ok(format!("[{}]", data.join(", ")))
    }

    fn formula(&mut self, v: &V, depth: usize) -> Result<String> {
        self.nodes += 1;
        ensure!(depth <= 8 && self.nodes <= 127, "sign predicate too large");
        Ok(match op(v)? {
            ("line", []) => "(some SignChart.Formula.line)".into(),
            ("not", [p]) => format!("(SignChart.complement {})", self.formula(p, depth + 1)?),
            (op @ ("and" | "or"), [p, q]) => {
                let name = if op == "and" { "both" } else { "either" };
                format!(
                    "(SignChart.{name} {} {})",
                    self.formula(p, depth + 1)?,
                    self.formula(q, depth + 1)?
                )
            }
            (tag, [r]) => {
                let test = match tag {
                    "above" => "gt",
                    "atleast" => "ge",
                    "below" => "lt",
                    "atmost" => "le",
                    "at" => "eq",
                    _ => bail!("invalid comparison"),
                };
                self.cuts += 1;
                format!("(SignChart.cut .{test} {})", self.scalar(r)?)
            }
            (tag, [c, u, w]) => {
                let test = match tag {
                    "positive" => "gt",
                    "nonnegative" => "ge",
                    "negative" => "lt",
                    "nonpositive" => "le",
                    "zero" => "eq",
                    "nonzero" => "ne",
                    _ => bail!("invalid sign"),
                };
                format!(
                    "(SignChart.ratio .{test} {} {} {})",
                    self.scalar(c)?,
                    self.factors(u)?,
                    self.factors(w)?
                )
            }
            _ => bail!("invalid sign predicate"),
        })
    }
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("signs", [p, qs @ ..]) = op(e)? else {
        bail!("expected a sign predicate")
    };
    ensure!(qs.len() <= 16, "at most 16 sign queries");
    let mut size = Size::default();
    let pred = size.formula(p, 1)?;
    let base = size.cuts;
    let mut work = 0;
    let rows = collect(qs.iter().map(|q| {
        let (tag, [region]) = op(q)? else {
            bail!("expected a query region")
        };
        let request = match tag {
            "possible" => ".possible",
            "every" => ".every",
            "infimum" => ".edge false false",
            "least" => ".edge false true",
            "supremum" => ".edge true false",
            "greatest" => ".edge true true",
            _ => bail!("invalid sign query"),
        };
        size.cuts = base;
        let region = size.formula(region, 1)?;
        work += (1 + size.cuts).pow(2);
        ensure!(work <= 512, "sign chart too large");
        Ok(format!("({request}, {region})"))
    }))?;
    Ok(format!("(SignChart.solve {pred} [{}])", rows.join(", ")))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::fraction;
    fn product(v: &V) -> Result<String> {
        let ("roots", factors) = op(v)? else {
            bail!("missing factors")
        };
        let mut out = vec![];
        for f in factors {
            let ("root", [r, n]) = op(f)? else {
                bail!("invalid linear factor")
            };
            out.push(format!("({}, {})", fraction(r)?, exponent(n)?));
        }
        Ok(format!("[{}]", out.join(", ")))
    }
    fn predicate(v: &V) -> Result<String> {
        let cut = |test: &str, r: &V| Ok(format!("(SignChart.cut .{test} {})", fraction(r)?));
        let ratio = |test: &str, c: &V, u: &V, w: &V| {
            Ok(format!(
                "(SignChart.ratio .{test} {} {} {})",
                fraction(c)?,
                product(u)?,
                product(w)?
            ))
        };
        match op(v)? {
            ("line", []) => Ok("(some SignChart.Formula.line)".into()),
            ("above", [x]) => cut("gt", x),
            ("below", [x]) => cut("lt", x),
            ("at", [x]) => cut("eq", x),
            ("atmost", [x]) => cut("le", x),
            ("atleast", [x]) => cut("ge", x),
            ("zero", [c, u, w]) => ratio("eq", c, u, w),
            ("nonzero", [c, u, w]) => ratio("ne", c, u, w),
            ("positive", [c, u, w]) => ratio("gt", c, u, w),
            ("negative", [c, u, w]) => ratio("lt", c, u, w),
            ("nonpositive", [c, u, w]) => ratio("le", c, u, w),
            ("nonnegative", [c, u, w]) => ratio("ge", c, u, w),
            ("and", [p, q]) => Ok(format!(
                "(SignChart.both {} {})",
                predicate(p)?,
                predicate(q)?
            )),
            ("or", [p, q]) => Ok(format!(
                "(SignChart.either {} {})",
                predicate(p)?,
                predicate(q)?
            )),
            ("not", [p]) => Ok(format!("(SignChart.complement {})", predicate(p)?)),
            _ => bail!("invalid sign expression"),
        }
    }
    let ("signs", [p, queries @ ..]) = op(e)? else {
        bail!("missing sign expression")
    };
    let mut rows = vec![];
    for q in queries {
        let (request, r) = match op(q)? {
            ("least", [r]) => (".edge false true", r),
            ("greatest", [r]) => (".edge true true", r),
            ("infimum", [r]) => (".edge false false", r),
            ("supremum", [r]) => (".edge true false", r),
            ("every", [r]) => (".every", r),
            ("possible", [r]) => (".possible", r),
            _ => bail!("invalid sign request"),
        };
        rows.push(format!("({request}, {})", predicate(r)?));
    }
    Ok(format!(
        "(SignChart.reading {} [{}])",
        predicate(p)?,
        rows.join(", ")
    ))
}

// Compile all coefficients before evaluating any Boolean operation.
type Predicate<'a> = Box<dyn Fn(&Fraction) -> bool + 'a>;

fn product(v: &V, cuts: &mut Vec<Fraction>) -> Result<Option<Vec<(Fraction, bool)>>> {
    let mut factors = vec![];
    let ("roots", rs) = op(v)? else {
        bail!("expected a product")
    };
    for r in rs {
        let ("root", [x, n]) = op(r)? else {
            bail!("invalid root")
        };
        let Some(t) = fractions::eval(x)? else {
            return Ok(None);
        };
        cuts.push(t.clone());
        factors.push((t, exponent(n)? % 2 == 1));
    }
    Ok(Some(factors))
}

fn sign(xs: &[(Fraction, bool)], x: &Fraction) -> i8 {
    let mut value = 1;
    for (r, odd) in xs {
        if x == r {
            return 0;
        }
        if *odd && x < r {
            value = -value;
        }
    }
    value
}

pub(crate) fn compile<'a>(v: &'a V, cuts: &mut Vec<Fraction>) -> Result<Option<Predicate<'a>>> {
    Ok(Some(match op(v)? {
        ("line", []) => Box::new(|_| true),
        ("not", [p]) => {
            let Some(p) = compile(p, cuts)? else {
                return Ok(None);
            };
            Box::new(move |x| !p(x))
        }
        (tag @ ("and" | "or"), [p, q]) => {
            let (Some(p), Some(q)) = (compile(p, cuts)?, compile(q, cuts)?) else {
                return Ok(None);
            };
            Box::new(move |x| {
                if tag == "and" {
                    p(x) && q(x)
                } else {
                    p(x) || q(x)
                }
            })
        }
        (tag @ ("at" | "atmost" | "atleast" | "above" | "below"), [r]) => {
            let Some(t) = fractions::eval(r)? else {
                return Ok(None);
            };
            cuts.push(t.clone());
            Box::new(move |x| match tag {
                "at" => *x == t,
                "atmost" => *x <= t,
                "atleast" => *x >= t,
                "above" => *x > t,
                "below" => *x < t,
                _ => false,
            })
        }
        (
            tag @ ("positive" | "negative" | "zero" | "nonzero" | "nonnegative" | "nonpositive"),
            [c, u, w],
        ) => {
            let (Some(c), Some(top), Some(bottom)) =
                (fractions::eval(c)?, product(u, cuts)?, product(w, cuts)?)
            else {
                return Ok(None);
            };
            let scale = c.0.signum().to_i8().context("missing coefficient sign")?;
            Box::new(move |x| {
                let d = sign(&bottom, x);
                if d == 0 {
                    return false;
                }
                let s = scale * sign(&top, x) * d;
                match tag {
                    "positive" => s > 0,
                    "negative" => s < 0,
                    "zero" => s == 0,
                    "nonnegative" => s >= 0,
                    "nonpositive" => s <= 0,
                    "nonzero" => s != 0,
                    _ => false,
                }
            })
        }
        _ => bail!("invalid sign predicate"),
    }))
}

// Even indices represent open cells, odd indices their separating points.
// Use a mediant in each bounded open cell and unit offsets on both tails.
pub(crate) fn samples(cuts: &[Fraction]) -> Result<Vec<Fraction>> {
    let mut points = vec![];
    for (i, t) in cuts.iter().enumerate() {
        let sample = if i == 0 {
            Fraction(&t.0 - &t.1, t.1.clone())
        } else {
            let u = &cuts[i - 1];
            Fraction::new(&t.0 + &u.0, &t.1 + &u.1).context("invalid mediant")?
        };
        points.extend([sample, t.clone()]);
    }
    points.push(match cuts.last() {
        Some(t) => Fraction(&t.0 + &t.1, t.1.clone()),
        None => Fraction(Z::zero(), Z::one()),
    });
    Ok(points)
}

fn query(p: &Predicate, base: &[Fraction], q: &V) -> Result<Option<Fraction>> {
    let (tag @ ("possible" | "every" | "least" | "greatest" | "infimum" | "supremum"), [r]) =
        op(q)?
    else {
        bail!("missing region")
    };
    let mut cuts = base.to_vec();
    let Some(region) = compile(r, &mut cuts)? else {
        return Ok(None);
    };
    cuts.sort();
    cuts.dedup();
    let points = samples(&cuts)?;
    let mut inside = points.iter().filter(|x| region(x));
    if matches!(tag, "possible" | "every") {
        let truth = if tag == "every" {
            inside.all(p)
        } else {
            inside.any(p)
        };
        return Ok(Some(Fraction(Z::from(truth), Z::one())));
    }
    let mut cells = points.iter().enumerate().filter(|(_, x)| region(x) && p(x));
    let right = matches!(tag, "greatest" | "supremum");
    let Some((i, _)) = (if right {
        cells.next_back()
    } else {
        cells.next()
    }) else {
        return Ok(None);
    };
    if i % 2 == 1 {
        return Ok(Some(points[i].clone()));
    }
    if matches!(tag, "least" | "greatest") || (right && i + 1 == points.len()) || (!right && i == 0)
    {
        return Ok(None);
    }
    Ok(Some(points[if right { i + 1 } else { i - 1 }].clone()))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("signs", [p, qs @ ..]) = op(e)? else {
        bail!("missing sign predicate")
    };
    let mut base = vec![];
    let Some(p) = compile(p, &mut base)? else {
        return Ok(vec![None; qs.len()]);
    };
    collect(qs.iter().map(|q| query(&p, &base, q)))
}

#[cfg(test)]
mod tests;
