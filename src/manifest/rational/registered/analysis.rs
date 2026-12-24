use super::*;
use crate::evolution::Number;
use algebra::derivative;

fn power(x: &str, n: usize) -> String {
    match n {
        0 => "1".into(),
        1 => x.to_string(),
        _ => format!("{x}^{n}"),
    }
}
fn integral_at(cs: &[Fraction], a: &str, b: &str) -> String {
    let terms = cs
        .iter()
        .enumerate()
        .filter(|(_, c)| !c.0.is_zero())
        .map(|(i, c)| {
            let k = i + 1;
            format!("{}*({}-{})/{k}", scalar(c), power(b, k), power(a, k))
        })
        .collect();
    format!("({})", sum(terms))
}

// The n integration constants are the unknown derivatives at zero.
// Enforce every pin and endpoint condition before projecting a query.
pub(super) fn ode(args: &[V], vars: &mut V) -> Result<Vec<String>> {
    let Some(p) = coefficients(&args[0])? else {
        return Ok(vec![]);
    };
    let blocks = op(&args[1])?.1;
    let n = blocks
        .iter()
        .map(crate::ode::width)
        .sum::<Result<usize>>()?;
    let mut ds = "abcdefghjklm"
        .chars()
        .take(n)
        .map(|v| v.to_string())
        .collect::<Vec<_>>();
    let mut fact = vec![Z::one()];
    for i in 1..=n + p.len() {
        fact.push(&fact[i - 1] * i);
    }
    for (i, c) in p.iter().enumerate() {
        ds.push(format!("({}*{})", scalar(c), fact[i]))
    }
    let at = |k: usize, x: &Fraction| {
        sum(ds
            .iter()
            .skip(k)
            .enumerate()
            .map(|(i, c)| format!("{c}*{}/{}", power(&scalar(x), i), fact[i]))
            .collect())
    };
    let mut tests = vec![];
    let mut k = 0;
    for block in blocks {
        let Some(xs) = coefficients(block)? else {
            return Ok(vec![]);
        };
        if xs.len() == 4 && xs[0] == xs[2] {
            return Ok(vec![]);
        }
        for pair in xs.as_chunks::<2>().0 {
            tests.push(format!("(({})-{})^2", at(k, &pair[0]), scalar(&pair[1])));
        }
        k += xs.len() / 2;
    }
    let mut branches = vec![];
    for q in &args[2..] {
        let Some(b) = fractions::eval(&q[2])? else {
            continue;
        };
        let expr = if q[0] == "differentiate" {
            at(fixed(&q[1])?, &b)
        } else {
            let Some(a) = fractions::eval(&q[1])? else {
                continue;
            };
            sum(ds
                .iter()
                .enumerate()
                .map(|(i, c)| {
                    format!(
                        "{c}*({}-{})/{}",
                        power(&scalar(&b), i + 1),
                        power(&scalar(&a), i + 1),
                        fact[i + 1]
                    )
                })
                .collect())
        };
        branches.push(format!("(x-({expr}))"));
    }
    if branches.is_empty() {
        return Ok(vec![]);
    }
    for v in &ds[..n] {
        vars[v] = j!("rational")
    }
    tests.push(format!("({})^2", branches.join("*")));
    Ok(vec![format!("({})", sum(tests))])
}

pub(super) fn pde(args: &[V]) -> Result<Vec<String>> {
    let (Some(v), Some(q), Some(a), Some(p)) = (
        coefficients(&args[0][1])?,
        coefficients(&args[0][2])?,
        fractions::eval(&args[1][1])?,
        coefficients(&args[1][2])?,
    ) else {
        return Ok(vec![]);
    };
    let mut out = vec![];
    for obs in &args[2..] {
        let Some(xs) = coefficients(obs)? else {
            continue;
        };
        let t = scalar(&xs[1]);
        let foot = format!("({}-{})", scalar(&xs[0]), integral_at(&v, &scalar(&a), &t));
        let expr = match string(&obs[0])? {
            "value" => format!(
                "{}+{}",
                derivative(&p, 0, &foot),
                integral_at(&q, &scalar(&a), &t)
            ),
            "partialx" => derivative(&p, 1, &foot),
            _ => format!(
                "{}-({})*({})",
                derivative(&q, 0, &t),
                derivative(&v, 0, &t),
                derivative(&p, 1, &foot)
            ),
        };
        out.push(format!("(x-({expr}))"))
    }
    Ok(out)
}

/// An exact value with the arithmetic that leads to it.
#[derive(Clone)]
struct Formula {
    value: Fraction,
    text: String,
    depth: usize,
}

impl Formula {
    // Nietslov reads 24 nested levels. Longer formulas start again from their value.
    fn combine(&self, op: char, b: &Self, value: Fraction) -> Result<Self> {
        let depth = self.depth.max(b.depth) + 1;
        let text = format!("({}{op}{})", self.text, b.text);
        if depth > 12 || text.len() > 4096 {
            return Self::exact(value);
        }
        Ok(Self { value, text, depth })
    }
}

impl Number for Formula {
    fn exact(q: Fraction) -> Result<Self> {
        let value = <Fraction as Number>::exact(q)?;
        let text = scalar(&value);
        Ok(Self {
            value,
            text,
            depth: 0,
        })
    }
    fn value(&self) -> &Fraction {
        &self.value
    }
    fn add(&self, b: &Self) -> Result<Self> {
        self.combine('+', b, self.value.add(&b.value)?)
    }
    fn mul(&self, b: &Self) -> Result<Self> {
        if self.value.1.is_one() && self.value.0.is_one() {
            return Ok(b.clone());
        }
        if b.value.1.is_one() && b.value.0.is_one() {
            return Ok(self.clone());
        }
        self.combine('*', b, self.value.mul(&b.value)?)
    }
}

// Write each observation as the arithmetic of the series recurrences.
pub(super) fn evolution(e: &V) -> Result<Vec<String>> {
    let values = crate::evolution::observe::<Formula>(e)?;
    let factor = |f: Formula| format!("(x-{})", f.text);
    Ok(values.into_iter().flatten().map(factor).collect())
}

fn scale(cs: &[Fraction], t: &Fraction) -> Z {
    cs.iter().fold(Z::one(), |s, c| s.lcm(&c.1)) * t.1.pow(cs.len() as u32)
}
pub(super) fn continuity(qs: &[V]) -> Result<Vec<String>> {
    use crate::continuity::{Query, parse};
    let mut out = vec![];
    'query: for q in qs {
        match parse(q)? {
            Query::Join(a, None, fs) => {
                let mut limit = vec![j!("limit"), a.clone()];
                limit.extend_from_slice(fs);
                out.extend(equations::limits(&[V::Array(limit)])?);
            }
            Query::Join(a, Some(y), fs) => {
                let (Some(a), Some(y)) = (fractions::eval(a)?, fractions::eval(y)?) else {
                    continue;
                };
                let mut checks = vec![];
                for f in fs {
                    let (Some(p), Some(d)) = (if f[0] == "over" {
                        (coefficients(&f[1])?, coefficients(&f[2])?)
                    } else {
                        (coefficients(f)?, Some(vec![unit()]))
                    }) else {
                        continue 'query;
                    };
                    let s = scale(&p, &a) * scale(&d, &a);
                    let mut cases = vec![];
                    let mut prior = vec![];
                    for k in 0..d.len() {
                        let num = derivative(&p, k, &scalar(&a));
                        let den = derivative(&d, k, &scalar(&a));
                        let correct = zero(&format!("{s}*({}*({den})-{}*({num}))", lit(&y.0), y.1));
                        cases.push(format!(
                            "{}*{}*{correct}",
                            zero(&sum(prior.clone())),
                            nonzero(&format!("{s}*({den})"))
                        ));
                        prior.push(format!("({s}*({num}))^2+({s}*({den}))^2"));
                    }
                    checks.push(format!("({})", sum(cases)));
                }
                out.push(format!("(x-{})", checks.join("*")))
            }
            Query::Sequence {
                uniform,
                a,
                b,
                p,
                q,
                x,
            } => {
                let (Some(a), Some(b), Some(p)) =
                    (fractions::eval(a)?, fractions::eval(b)?, coefficients(p)?)
                else {
                    continue;
                };
                let Some(q) = q.map_or_else(|| Ok(Some(vec![])), coefficients)? else {
                    continue;
                };
                if a > b {
                    continue;
                }
                let at = |t: &Fraction| {
                    zero(&format!(
                        "{}*({})",
                        scale(&p, t),
                        derivative(&p, 0, &scalar(t))
                    ))
                };
                let ok = if a.0 < -&a.1 || b.0 > b.1 {
                    if a == b {
                        at(&a)
                    } else {
                        zero(&sum(p.iter().map(|c| format!("{}^2", lit(&c.0))).collect()))
                    }
                } else {
                    let mut valid = "1".to_string();
                    if a.0 == -&a.1 {
                        valid = at(&a)
                    }
                    if uniform && a != b && b.0 == b.1 {
                        valid = product(&valid, &at(&b))
                    }
                    valid
                };
                if let Some(t) = x {
                    let Some(t) = fractions::eval(t)?.filter(|t| t >= &a && t <= &b) else {
                        continue;
                    };
                    let v = scalar(&t);
                    let extra = if t == unit() {
                        derivative(&p, 0, &v)
                    } else {
                        "0".into()
                    };
                    out.push(format!(
                        "((x-({})-({extra}))^2+1-{ok})",
                        derivative(&q, 0, &v)
                    ));
                } else {
                    out.push(format!("(x-{ok})"))
                }
            }
        }
    }
    Ok(out)
}

pub(super) fn compactness(args: &[V]) -> Result<Vec<String>> {
    let mut tails = vec![];
    for t in op(&args[0])?.1 {
        let Some(mut vals) = coefficients(t)? else {
            return Ok(vec![]);
        };
        let step = if vals.len() == 2 {
            vals.pop().unwrap()
        } else {
            Fraction(Z::zero(), Z::one())
        };
        tails.push((vals.pop().unwrap(), step))
    }
    let mut out = vec![];
    'query: for q in &args[1..] {
        let (tag, items) = op(q)?;
        if matches!(tag, "iscompact" | "missinglimits") {
            let mut tests = vec![];
            for (x, _) in &tails {
                let mut includes = vec![];
                for (a, b) in &tails {
                    let d = (&x.0 * &a.1 - &a.0 * &x.1) * &b.1;
                    let n = &b.0 * &a.1 * &x.1;
                    includes.push(if d.is_zero() {
                        zero(&lit(&n))
                    } else {
                        format!(
                            "({}*{})",
                            compare("gt", &format!("({}*{})", lit(&d), lit(&n)), "0"),
                            zero(&format!("mod({},{})", n.abs(), d.abs()))
                        )
                    });
                }
                let s = sum(includes);
                if tag == "missinglimits" {
                    out.push(format!("((x-{})^2+{s})", scalar(x)))
                } else {
                    tests.push(zero(&s))
                }
            }
            if tag == "iscompact" {
                out.push(format!("(x-{})", zero(&sum(tests))))
            }
            continue;
        }
        let mut balls = vec![];
        for b in items {
            let (Some(c), Some(r)) = (fractions::eval(&b[1])?, fractions::eval(&b[2])?) else {
                continue 'query;
            };
            balls.push((c, r))
        }
        let mut tests = vec![];
        for t in &tails {
            let mut ranges = balls
                .iter()
                .filter_map(|b| crate::compactness::interval(t, b))
                .collect::<Vec<_>>();
            ranges.sort();
            let mut k = Z::one();
            let mut prior = vec![];
            for gap in ranges.into_iter().map(Some).chain([None]) {
                let miss = gap.as_ref().map_or_else(
                    || "1".into(),
                    |(l, _)| compare("lt", &k.to_string(), &l.to_string()),
                );
                let first = format!("({miss}*{})", zero(&sum(prior.clone())));
                if tag == "gaps" {
                    out.push(format!(
                        "((x-{}-{}/{k})^2+1-{first})",
                        scalar(&t.0),
                        scalar(&t.1)
                    ))
                } else {
                    tests.push(first)
                }
                prior.push(miss);
                let Some((_, Some(end))) = gap else { break };
                k = k.max(end + 1);
            }
        }
        if tag == "covers" {
            out.push(format!("(x-{})", zero(&sum(tests))))
        }
    }
    Ok(out)
}

pub(super) fn measure(args: &[V]) -> Result<Vec<String>> {
    use crate::measure::{column, mask};
    let (n, gs) = crate::topology::space(&args[0])?;
    let Some((ws, dw)) = column(&args[1], "weights", n)? else {
        return Ok(vec![]);
    };
    if ws.iter().any(Signed::is_negative) {
        return Ok(vec![]);
    }
    let gs = collect(gs.iter().map(|g| mask(g, n)))?;
    let mut atoms = Map::<u32, Vec<usize>>::new();
    for i in 0..n {
        let sig = gs.iter().fold(0, |t, g| (t << 1) | ((g >> i) & 1));
        atoms.entry(sig).or_default().push(i);
    }
    let mut out = vec![];
    for q in &args[2..] {
        let tag = string(&q[0])?;
        let mut tests = vec![];
        let mut terms = vec![];
        let mut d = dw.clone();
        if matches!(tag, "integrate" | "measurable") {
            let Some((xs, dx)) = column(&q[1], "values", n)? else {
                continue;
            };
            d *= dx;
            for set in atoms.values() {
                for &i in set {
                    tests.push(format!("({}-{})^2", lit(&xs[i]), lit(&xs[set[0]])));
                    terms.push(format!("{}*{}", lit(&xs[i]), ws[i]))
                }
            }
        } else {
            let bits = if tag == "atom" {
                1 << fixed(&q[1])?
            } else {
                mask(&q[1], n)?
            };
            for set in atoms.values() {
                let size = set.len();
                let k = set.iter().filter(|&&i| bits & (1 << i) != 0).count();
                tests.push(format!("{k}*({size}-{k})"));
                let include = if matches!(tag, "atom" | "outer") {
                    nonzero(&format!("({k})"))
                } else {
                    zero(&format!("{size}-{k}"))
                };
                terms.push(format!(
                    "{include}*({})",
                    sum(set.iter().map(|&i| ws[i].to_string()).collect())
                ));
            }
        }
        out.push(match tag {
            "event" | "measurable" => format!("(x-{})", zero(&sum(tests))),
            "mass" | "integrate" => format!("((x*{d}-({}))^2+{})", sum(terms), sum(tests)),
            _ => format!("(x*{d}-({}))", sum(terms)),
        })
    }
    Ok(out)
}
