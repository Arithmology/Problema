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

/// A polynomial in the constants of the question and in named coefficients.
/// Its own coefficients come from differentiation, never from the question,
/// so a manifest does not hold a solved value.
#[derive(Clone)]
struct Formula(Map<Vec<Factor>, Fraction>);

// Coefficients are numbered in the order of their definitions.
#[derive(Clone, Eq, Ord, PartialEq, PartialOrd)]
enum Factor {
    Constant(String),
    Coefficient(usize),
}

impl Formula {
    fn text(&self) -> String {
        let show = |f: &Factor| match f {
            Factor::Constant(s) => s.clone(),
            Factor::Coefficient(i) => format!("c{i}"),
        };
        // Later coefficients come first. Nietslov evaluates nested groups
        // from left to right and keeps what it has seen.
        let mut terms: Vec<_> = self.0.iter().collect();
        terms.sort_by(|a, b| b.0.iter().rev().cmp(a.0.iter().rev()));
        let terms: Vec<_> = terms
            .into_iter()
            .map(|(factors, q)| {
                let mut parts = vec![];
                let groups = factors.chunk_by(|a, b| a == b).rev();
                for group in groups.flat_map(|g| g.chunks(32)) {
                    parts.push(match group.len() {
                        1 => show(&group[0]),
                        n => format!("{}^{n}", show(&group[0])),
                    });
                }
                if parts.is_empty() || !q.0.abs().is_one() {
                    parts.push(coefficient(&q.0.abs()));
                }
                let sign = if q.0.is_negative() { "-" } else { "+" };
                let divisor = match q.1.is_one() {
                    true => String::new(),
                    false => format!("/{}", coefficient(&q.1)),
                };
                format!("{sign}{}{divisor}", parts.join("*"))
            })
            .collect();
        // Small groups keep each expression within the reader's limit.
        fn group(terms: &[String]) -> String {
            let text = if terms.len() <= 4 {
                terms.concat()
            } else {
                let parts = terms.chunks(terms.len().div_ceil(4));
                parts.map(|p| format!("+({})", group(p))).collect()
            };
            text.strip_prefix('+').map(str::to_owned).unwrap_or(text)
        }
        if terms.is_empty() {
            return "0".into();
        }
        group(&terms)
    }
}

#[derive(Default)]
struct Table {
    texts: Vec<String>,
    places: Map<String, usize>,
}

impl Number for Formula {
    type Names = Table;
    fn constant(q: &Fraction) -> Result<Self> {
        Self::power(q, 1)
    }
    fn power(q: &Fraction, n: usize) -> Result<Self> {
        if q.0.is_zero() && n > 0 {
            return Ok(Self(Map::new()));
        }
        let text = match (q.1.is_one(), q.0.is_negative()) {
            (true, false) => coefficient(&q.0),
            (true, true) => format!("({})", coefficient(&q.0)),
            _ => format!("({}/{})", coefficient(&q.0), coefficient(&q.1)),
        };
        let factors = vec![Factor::Constant(text); if q.0 == q.1 { n.min(1) } else { n }];
        Ok(Self(Map::from([(factors, Fraction(Z::one(), Z::one()))])))
    }
    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }
    fn add(&self, b: &Self) -> Result<Self> {
        let mut out = self.clone();
        for (k, q) in &b.0 {
            let q = match out.0.remove(k) {
                Some(p) => p.add(q)?,
                None => q.clone(),
            };
            if !q.0.is_zero() {
                out.0.insert(k.clone(), q);
            }
        }
        Ok(out)
    }
    fn mul(&self, b: &Self) -> Result<Self> {
        let mut out = Self(Map::new());
        let one = Factor::Constant("1".into());
        for (j, p) in &self.0 {
            for (k, q) in &b.0 {
                let mut factors = [j.as_slice(), k].concat();
                factors.sort();
                // One is the only constant without an effect.
                if factors.iter().any(|f| *f != one) {
                    factors.retain(|f| *f != one);
                }
                factors.dedup_by(|a, b| *a == one && *b == one);
                let term = Map::from([(factors, p.mul(q)?)]);
                out = out.add(&Self(term))?;
            }
        }
        Ok(out)
    }
    fn times(&self, q: &Fraction) -> Result<Self> {
        let terms = self.0.iter().map(|(k, p)| Ok((k.clone(), p.mul(q)?)));
        Ok(Self(terms.collect::<Result<_>>()?))
    }
    fn name(self, always: bool, names: &mut Table) -> Self {
        let single = self.0.len() < 2;
        let plain = |(k, q): (&Vec<Factor>, &Fraction)| k.len() == 1 && q.0 == q.1;
        if single && (!always || self.0.iter().all(plain)) {
            return self;
        }
        let text = self.text();
        let next = names.texts.len() + 1;
        let i = *names.places.entry(text.clone()).or_insert(next);
        if i == next {
            names.texts.push(text);
        }
        let one = Fraction(Z::one(), Z::one());
        Self(Map::from([(vec![Factor::Coefficient(i)], one)]))
    }
}

// Every coefficient of the solution is a formula in earlier coefficients.
pub(super) fn evolution(e: &V) -> Result<Factors> {
    let found = crate::evolution::observe::<Formula>(e)?;
    let mut out = Factors::default();
    for (value, conditional) in found.values {
        if let Some(v) = value {
            out.push(format!("(x-({}))", v.text()));
            if let Some(f) = out.factors.last_mut() {
                f.conditional = conditional;
            }
        }
    }
    // All conditions hold exactly when their squares add up to zero.
    let squares = found
        .conditions
        .iter()
        .map(|c| format!("+({})^2", c.text()));
    out.condition = squares
        .reduce(|a, b| a + &b)
        .map(|s| format!("({})", &s[1..]));
    // Keep the definitions that these equations reach.
    let words = |s: &str| {
        let parts = s.split(|c: char| !c.is_ascii_alphanumeric());
        parts.map(str::to_owned).collect::<Vec<_>>()
    };
    let equations = out.factors.iter().map(|f| &f.residual);
    let equations = equations.chain(&out.condition);
    let mut used: Set<_> = equations.flat_map(|s| words(s)).collect();
    for (i, text) in found.names.texts.into_iter().enumerate().rev() {
        let id = format!("c{}", i + 1);
        if used.contains(&id) {
            used.extend(words(&text));
            out.definitions.insert(id, j!({"value":text}));
        }
    }
    Ok(out)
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
