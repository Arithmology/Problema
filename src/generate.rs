//! Search is deliberately untrusted. Only verified bundles are public.
use super::*;
use linear::{Interval, Line, optional};
use model::{Kind, Model};

pub(crate) fn evaluate(e: &V, row: &V) -> Result<V> {
    if !e.is_array() {
        return Ok(e.clone());
    }
    let (name, args) = op(e)?;
    match (name, args) {
        ("var", [x]) => return row.get(string(x)?).cloned().context("missing coordinate"),
        ("table", [cols, allowed]) => {
            let point = V::Array(collect(array(cols)?.iter().map(|x| evaluate(x, row)))?);
            return Ok(j!(array(allowed)?.contains(&point)));
        }
        _ => (),
    }
    let xs = collect(args.iter().map(|x| evaluate(x, row)))?;
    let first = &xs[0];
    Ok(match name {
        "if" => xs[if first == true { 1 } else { 2 }].clone(),
        "and" => j!(xs.iter().all(|v| v == true)),
        "or" => j!(xs.iter().any(|v| v == true)),
        "not" => j!(first == false),
        "implies" => j!(first == false || xs[1] == true),
        "distinct" => j!(xs.iter().enumerate().all(|(i, x)| !xs[..i].contains(x))),
        "add" => value(collect(xs.iter().map(int))?.into_iter().sum::<Z>()),
        "mul" => value(collect(xs.iter().map(int))?.into_iter().product::<Z>()),
        "abs" => value(int(first)?.abs()),
        "eq" | "iff" => j!(*first == xs[1]),
        "ne" | "xor" => j!(*first != xs[1]),
        _ => {
            let (a, b) = (int(first)?, int(&xs[1])?);
            match name {
                "gt" => j!(a > b),
                "lt" => j!(a < b),
                "ge" => j!(a >= b),
                "le" => j!(a <= b),
                "sub" => value(a - b),
                "mod" => value(a.mod_floor(&b)),
                "min" => value(a.min(b)),
                "max" => value(a.max(b)),
                _ => bail!("unknown expression"),
            }
        }
    })
}

pub(crate) fn band(e: &V) -> Result<Interval> {
    Ok(match op(e)? {
        ("free", []) => Interval::default(),
        ("le", [a, b]) => Interval::cut(&int(a)?, &int(b)?),
        ("and", [a, b]) => {
            let mut region = band(a)?;
            region.meet(band(b)?);
            region
        }
        ("move", [k, p]) => {
            let region = band(p)?;
            let n = int(k)?;
            Interval {
                lo: region.lo.map(|x| x + &n),
                hi: region.hi.map(|x| x + &n),
            }
        }
        ("reflect", [p]) => {
            let region = band(p)?;
            Interval {
                lo: region.hi.map(|x| -x),
                hi: region.lo.map(|x| -x),
            }
        }
        _ => bail!("invalid band"),
    })
}
pub(crate) fn power_hit(e: &V, x: &Z) -> Result<bool> {
    let (m, n) = (small(&e[1])?, int(&e[2])?);
    // Beyond the bit length only zero and units can be solutions.
    // Preserve sign and parity without constructing a huge power.
    let d = m.unsigned_abs();
    let p = if d > u128::from(n.bits()) && d != 0 {
        if x.abs() > Z::one() {
            return Ok(false);
        }
        x.pow(1 + ((d - 1) % 2) as u32)
    } else {
        x.pow(u32::try_from(d)?)
    };
    Ok(if m < 0 { (p * n).is_one() } else { p == n })
}

fn power_region(e: &V) -> Result<(V, Interval)> {
    let m = small(&e[1])?;
    let k = match m.cmp(&0) {
        std::cmp::Ordering::Less => Z::one(),
        std::cmp::Ordering::Equal => Z::zero(),
        std::cmp::Ordering::Greater => {
            let n = int(&e[2])?.abs();
            if m > i128::from(n.bits()) {
                n.min(Z::one())
            } else {
                n.nth_root(u32::try_from(m)?)
            }
        }
    };
    let (p, q) = (power_hit(e, &k)?, power_hit(e, &-&k)?);
    let proof = j!([value(&k), p, q]);
    let region = if m == 0 && p {
        Interval::default()
    } else if p || q {
        Interval {
            lo: Some(if q { -&k } else { k.clone() }),
            hi: Some(if p { k } else { -k }),
        }
    } else {
        Interval {
            lo: Some(Z::one()),
            hi: Some(Z::zero()),
        }
    };
    Ok((proof, region))
}

// For isolated roots we store extrema. Never use interval cardinality or
// interval membership for a pair of distinct roots.
pub(crate) fn scalar_region(e: &V) -> Result<(V, Interval)> {
    if e[0] == "power" {
        power_region(e)
    } else if e[0] == "quadratic" {
        let (k, r) = arithmetic::endpoints(e)?;
        Ok((value(k), r))
    } else if e[0] == "square" {
        let n = int(&e[1])?;
        let k = n.clone().max(Z::zero()).sqrt();
        let r = if &k * &k == n {
            Interval {
                lo: Some(-&k),
                hi: Some(k.clone()),
            }
        } else {
            Interval {
                lo: Some(Z::one()),
                hi: Some(Z::zero()),
            }
        };
        Ok((value(k), r))
    } else {
        let b = band(e)?;
        Ok((j!([optional(&b.lo), optional(&b.hi)]), b))
    }
}
fn observe(x: Option<V>) -> V {
    match x {
        Some(v) => j!({"status":"inhabited","witness":v}),
        None => j!({"status":"empty"}),
    }
}
pub(crate) fn support(p: &V, m: &Model) -> Result<V> {
    if let Some(plan) = arithmetic::plan(p, m)? {
        return Ok(observe(plan.witness));
    }
    let e = &p["where"];
    Ok(observe(match m.kind {
        Kind::Logic => logic::support(p)?,
        Kind::System => Line::eliminate(p)?.support()?,
        Kind::Finite => {
            let mut witness = None;
            for row in cartesian(&m.axes) {
                if evaluate(e, &row)? == true {
                    witness = Some(row);
                    break;
                }
            }
            witness
        }
        Kind::Ratio => ratios::solve(e)?.first().map(|x| x.pair()),
        Kind::Rational => fractions::values(e)?.first().map(fractions::Fraction::pair),
        Kind::Scalar if unions::active(e) => unions::runs(e)?
            .first()
            .and_then(Interval::first)
            .map(value),
        Kind::Scalar => scalar_region(e)?.1.first().map(value),
    }))
}

struct Proposal(V);
impl Proposal {
    fn new(p: &V, x: Option<V>) -> Self {
        Self(j!({"problem":p,"coverage":observe(x)}))
    }
    fn issue(mut self, answer: V, valid: V, coherent: V) -> V {
        self.0["coherence"] = coherent;
        self.0["answer"] = answer;
        self.0["validity"] = valid;
        self.0
    }
    fn total(self, a: V, valid: V) -> V {
        self.issue(a, valid, j!(["total"]))
    }
    fn refute(mut self, reason: V) -> V {
        self.0["refutation"] = reason;
        self.0
    }
}

fn ratio(p: &V, q: &str) -> Result<V> {
    let s = ratios::solve(&p["where"])?;
    let first = s.first().map(|x| x.pair());
    let out = Proposal::new(p, first.clone());
    let count = s.count();
    Ok(match q {
        "all" => out.total(s.listing(), j!(["extensional"])),
        "count" => out.total(count, j!(["reduce"])),
        "classify" => {
            let shape = if s.outside {
                "unbounded"
            } else if count == 0 {
                "empty"
            } else if count == 1 {
                "singleton"
            } else {
                "boundedMany"
            };
            out.total(j!(shape), j!(["size", count]))
        }
        "prove-le" => match s.violates(fractions::eval(&p["bound"])?.as_ref()) {
            Some(x) => out.refute(j!(["counterexample", x.pair()])),
            None => out.issue(j!(true), j!(["reduce"]), j!(["reduce"])),
        },
        _ if first.is_none()
            || q == "unique" && count != 1
            || matches!(q, "min" | "max") && s.outside =>
        {
            out.refute(j!(["reduce"]))
        }
        "one" | "unique" => out.issue(first.context("no witness")?, j!(["member"]), j!(["reduce"])),
        "min" | "max" => {
            let best = if q == "min" {
                s.points.first()
            } else {
                s.points.last()
            };
            out.issue(
                best.context("no optimum")?.pair(),
                j!(["optimal"]),
                j!(["reduce"]),
            )
        }
        _ => bail!("invalid ratio question"),
    })
}

fn finite(p: &V, m: &Model, q: &str) -> Result<V> {
    let mut good = vec![];
    if m.kind == Kind::Rational {
        let xs = fractions::values(&p["where"])?;
        good.extend(xs.iter().map(fractions::Fraction::pair));
        let out = Proposal::new(p, good.first().cloned());
        if q == "prove-le" {
            let b = fractions::eval(&p["bound"])?;
            for x in xs {
                if b.as_ref().is_none_or(|y| x > *y) {
                    return Ok(out.refute(j!(["counterexample", x.pair()])));
                }
            }
            return Ok(out.issue(j!(true), j!(["universal"]), j!(["universal"])));
        }
        if matches!(q, "min" | "max") && !xs.is_empty() {
            let x = if q == "min" {
                xs.iter().min()
            } else {
                xs.iter().max()
            };
            let best = x.context("empty rational set")?.pair();
            return Ok(out.issue(best.clone(), j!(["optimal"]), j!(["optimum", best])));
        }
    } else {
        for row in cartesian(&m.axes) {
            if evaluate(&p["where"], &row)? == true {
                good.push(row);
            }
        }
    }
    let out = Proposal::new(p, good.first().cloned());
    let f = || good[0].clone();
    Ok(match q {
        "one" | "unique" | "min" | "max" if good.is_empty() => out.refute(j!(["empty"])),
        "one" => out.issue(f(), j!(["member"]), j!(["exists", f()])),
        "unique" if good.len() > 1 => out.refute(j!(["two", f(), good[1]])),
        "unique" => out.issue(f(), j!(["member"]), j!(["unique"])),
        "count" => out.total(j!(good.len()), j!(["count"])),
        "all" => {
            let rule = if good.len() > limits::LIST {
                j!(["blocks", limits::LIST])
            } else {
                j!(["extensional"])
            };
            out.total(V::Array(good), rule)
        }
        "classify" => match good.len() {
            0 => out.total(j!("empty"), j!(["empty"])),
            1 => out.total(j!("singleton"), j!(["unique"])),
            _ => out.total(j!("boundedMany"), j!(["two", f(), good[1]])),
        },
        "min" | "max" => {
            let mut best = &good[0];
            let cost = |r| int(&evaluate(&p["cost"], r)?);
            let mut current = cost(best)?;
            for row in &good[1..] {
                let next = cost(row)?;
                if (q == "min" && next < current) || (q == "max" && next > current) {
                    best = row;
                    current = next;
                }
            }
            out.issue(best.clone(), j!(["optimal"]), j!(["optimum", best]))
        }
        _ => {
            for row in good {
                if evaluate(&p["claim"], &row)? != true {
                    return Ok(out.refute(j!(["counterexample", row])));
                }
            }
            out.issue(j!(true), j!(["universal"]), j!(["universal"]))
        }
    })
}

pub(crate) fn propose(p: &V) -> Result<V> {
    let m = Model::new(p, false)?;
    let q = string(&p["ask"])?;
    if let Some(plan) = arithmetic::plan(p, &m)? {
        return Ok(Proposal::new(p, plan.witness).total(plan.answer, plan.rule));
    }
    match m.kind {
        Kind::Logic => return logic::propose(p),
        Kind::System => {
            let line = Line::eliminate(p)?;
            let out = Proposal::new(p, line.support()?);
            let Some(answer) = line.solve(p)? else {
                return Ok(out.refute(j!(["reduce"])));
            };
            let code = match q {
                "one" | "unique" => j!(["member"]),
                "min" | "max" => j!(["optimal", answer]),
                "all" => j!(["image"]),
                _ => j!(["reduce"]),
            };
            return Ok(out.issue(answer, code, j!(["reduce"])));
        }
        Kind::Ratio => return ratio(p, q),
        Kind::Finite | Kind::Rational => return finite(p, &m, q),
        Kind::Scalar => (),
    }
    let e = &p["where"];
    let sparse = matches!(e[0].as_str(), Some("square" | "quadratic" | "power"));
    // Use the outer endpoints only for shape and extrema. An interior
    // value, including zero, may lie in a hole.
    let segments = unions::active(e).then(|| unions::runs(e)).transpose()?;
    let (normal, region) = if let Some(xs) = &segments {
        let hull = match (xs.first(), xs.last()) {
            (Some(a), Some(b)) => Interval {
                lo: a.lo.clone(),
                hi: b.hi.clone(),
            },
            _ => Interval {
                lo: Some(Z::one()),
                hi: Some(Z::zero()),
            },
        };
        (unions::normal(xs), hull)
    } else {
        scalar_region(e)?
    };
    let first = segments
        .as_ref()
        .and_then(|xs| xs.first())
        .unwrap_or(&region)
        .first();
    let last = segments
        .as_ref()
        .and_then(|xs| xs.last())
        .unwrap_or(&region)
        .first();
    let mut out = Proposal::new(p, first.as_ref().map(value));
    out.0["normal"] = normal;
    let shape = region.shape();
    let first = first.unwrap_or_default();
    let last = last.unwrap_or_default();
    let x = value(&first);
    let direction = if region.hi.is_none() { 1 } else { -1 };
    let anchor = if direction == 1 {
        value(&last)
    } else {
        x.clone()
    };
    let (l, h) = (optional(&region.lo), optional(&region.hi));
    Ok(match q {
        "one" | "unique" | "min" | "max" if region.empty() => out.refute(j!(["empty"])),
        "one" => out.issue(x.clone(), j!(["member"]), j!(["exists", x])),
        "unique" if shape == "singleton" => out.issue(x.clone(), j!(["member"]), j!(["unique", x])),
        "unique" => {
            let other = if first != last {
                value(last)
            } else if !h.is_null() && h != x {
                h
            } else {
                value(first + direction)
            };
            out.refute(j!(["two", x, other]))
        }
        "min" | "max" => {
            let v = if q == "min" { l } else { h };
            if v.is_null() {
                if segments.is_some() {
                    let end = if q == "min" { x } else { value(last) };
                    out.refute(j!(["improve", end]))
                } else {
                    out.refute(j!(["improve"]))
                }
            } else {
                out.issue(v.clone(), j!(["optimal"]), j!(["optimum", v]))
            }
        }
        "all" => {
            let ans = if let Some(xs) = &segments {
                unions::all(xs)
            } else if shape == "empty" {
                j!(["set"])
            } else if !sparse || shape == "unbounded" {
                j!(["span", l, h])
            } else if l == h {
                j!(["set", l])
            } else {
                j!(["set", l, h])
            };
            out.total(ans, j!(["extensional"]))
        }
        "classify" => out.total(
            j!(shape),
            match shape {
                "unbounded" => j!(["escape", anchor, direction]),
                "empty" => j!(["empty"]),
                "singleton" => j!(["unique", l]),
                _ => j!(["bounded", l, h]),
            },
        ),
        "count" => match shape {
            "unbounded" => out.total(j!("infinite"), j!(["ray", anchor, direction])),
            _ if let Some(xs) = &segments => out.total(unions::count(xs), j!(["segments"])),
            "empty" => out.total(j!(0), j!(["enumerate", 0])),
            "boundedMany" if sparse => out.total(j!(2), j!(["pair", l, h])),
            _ => out.total(region.count(), j!(["enumerate", l])),
        },
        _ => {
            let b = int(&p["bound"])?;
            if region.hi.is_none() {
                out.refute(j!(["counterexample", value(last.max(b + 1))]))
            } else if !region.empty() && int(&h)? > b {
                out.refute(j!(["counterexample", h]))
            } else {
                out.issue(j!(true), j!(["upper"]), j!(["upper"]))
            }
        }
    })
}
