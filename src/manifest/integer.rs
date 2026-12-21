//! Use a finite domain only when it covers the entire integer question.
//! Every restriction remains in the manifest, including those used for bounds.
use super::*;
use linear::{
    Interval,
    Key::{Constant, Variable},
};

// A rational root of a monic integer power equation is integral. Keep
// the equation intact when its enclosing box cannot be a finite axis.
pub(super) fn square_image(p: &V) -> Result<bool> {
    Ok(matches!(p["ask"].as_str(), Some("count" | "classify"))
        && p["where"][0] == "square"
        && (Z::one() << int(&p["where"][1])?.bits().div_ceil(2) as usize) * 2 - 1
            > Z::from(limits::STATES))
}

pub(super) fn space(p: &V) -> Result<Space> {
    let e = &p["where"];
    if let Some(vars) = p.get("integers") {
        return system(p, array(vars)?);
    }
    let mut s = Space {
        cost: "x".into(),
        ..Space::default()
    };
    match op(e)? {
        ("square", [n]) => power(&mut s, 2, n)?,
        ("power", [m, n]) => power(&mut s, small(m)?, n)?,
        ("quadratic", [a, b, c]) => {
            let (a, b, c) = (int(a)?, int(b)?, int(c)?);
            if a.is_zero() && b.is_zero() {
                s.cells.push(Interval::default());
                s.range("k", 0, 0);
                s.tests.push(format!("{}=0", lit(&c)));
            } else {
                // With zero constant, every integer root is a multiple of
                // b/gcd(a,b). Work on that lattice for oversized coefficients.
                let radius = Z::one() + b.abs() + c.abs();
                let x = if radius.to_i64().is_none() && c.is_zero() && !a.is_zero() {
                    let step = b.abs() / a.gcd(&b);
                    s.range("k", -1, 1);
                    s.cells = (-1..=1).map(|i| point(&step * i)).collect();
                    format!("({step}*k)")
                } else {
                    symmetric(&mut s, radius)?;
                    "x".to_owned()
                };
                s.tests
                    .push(format!("{}*{x}*{x}+{}*{x}+{}=0", lit(&a), lit(&b), lit(&c)));
            }
        }
        _ => {
            // A region's truth is constant between consecutive changes of
            // its atomic inequalities. Keep both infinite tails. No endpoint
            // is tested for membership here.
            let mut cuts = Set::new();
            let expr = region(e, Z::one(), Z::zero(), false, &mut cuts)?;
            let mut lo = None;
            for k in cuts {
                s.cells.push(Interval {
                    lo,
                    hi: Some(&k - 1),
                });
                lo = Some(k);
            }
            s.cells.push(Interval { lo, hi: None });
            s.range("k", 0, s.cells.len() as i64 - 1);
            for (i, c) in s.cells.iter().enumerate() {
                let x = c.first().context("missing representative")?;
                s.tests
                    .push(format!("k!={i} | {}", expr.replace('x', &lit(&x))));
            }
        }
    }
    if s.cells.is_empty() && has(p, "bound") {
        s.tests.push(format!("x>{}", number_text(&p["bound"])));
    }
    Ok(s)
}
fn point(x: Z) -> Interval {
    Interval {
        lo: Some(x.clone()),
        hi: Some(x),
    }
}
fn lit(x: &Z) -> String {
    if x.is_negative() {
        format!("({x})")
    } else {
        x.to_string()
    }
}
fn symmetric(s: &mut Space, radius: Z) -> Result<()> {
    let b = radius
        .to_i64()
        .context("integer bounds exceed the manifest domain")?;
    s.range("x", -b, b);
    Ok(())
}

fn power(s: &mut Space, m: i128, n: &V) -> Result<()> {
    if m == 0 {
        s.cells.push(Interval::default());
        s.range("k", 0, 0);
        s.tests.push(format!("1={}", number_text(n)));
        return Ok(());
    }
    let bits = i128::from(int(n)?.bits());
    let d = m.abs();
    // |x|^d < 2^bits. Negative powers can only have unit integer roots.
    let radius = if m < 0 || d > bits {
        Z::one()
    } else {
        // Bound by the entire magnitude class. A coarser power-of-two
        // radius can force evaluation of overflowing, impossible points.
        if d > 32 {
            ((Z::one() << bits as usize) - Z::one()).nth_root(d as u32)
        } else {
            (Z::one() << ((bits + d - 1) / d) as usize) - 1
        }
    };
    symmetric(s, radius)?;
    let exponent = if m < 0 || d > bits {
        1 + (d - 1) % 2
    } else {
        d
    };
    // The target grammar accepts exponents through 32. The source
    // magnitude bound gives at most 100 factors after the unit reduction.
    let mut remaining = exponent;
    let mut factors = vec![];
    while remaining > 0 {
        let k = remaining.min(32);
        factors.push(format!("x^{k}"));
        remaining -= k;
    }
    let power = factors.join("*");
    let n = number_text(n);
    s.tests.push(if m < 0 {
        format!("{power}*{n}=1")
    } else {
        format!("{power}={n}")
    });
    Ok(())
}

fn region(e: &V, sign: Z, shift: Z, neg: bool, cuts: &mut Set<Z>) -> Result<String> {
    Ok(match op(e)? {
        ("free", []) => if neg { "0=1" } else { "1=1" }.into(),
        ("le", [a, b]) => {
            let (m, n) = (int(a)? * sign, int(b)? - int(a)? * shift);
            if m.is_positive() {
                cuts.insert(n.div_floor(&m) + 1);
            }
            if m.is_negative() {
                cuts.insert(n.div_ceil(&m));
            }
            let lhs = if m.is_one() {
                "x".into()
            } else if m == -Z::one() {
                "-x".into()
            } else {
                format!("{}*x", lit(&m))
            };
            format!("{lhs}{}{}", if neg { ">" } else { "<=" }, lit(&n))
        }
        ("move", [k, a]) => region(a, sign, shift - int(k)?, neg, cuts)?,
        ("reflect", [a]) => region(a, -sign, -shift, neg, cuts)?,
        ("not", [a]) => region(a, sign, shift, !neg, cuts)?,
        (op @ ("and" | "or" | "except"), [a, b]) => {
            let l = region(a, sign.clone(), shift.clone(), neg, cuts)?;
            let r = region(b, sign, shift, neg ^ (op == "except"), cuts)?;
            let join = if (op == "or") ^ neg { "|" } else { "&" };
            format!("({l} {join} {r})")
        }
        _ => bail!("unsupported integer region"),
    })
}

// Opportunistic interval propagation. For each affine inequality, substitute
// the smallest possible contribution of every term except the one being
// bounded. Failure to derive a box is never permission to truncate a domain.
fn system(p: &V, vars: &[V]) -> Result<Space> {
    let mut names = collect(vars.iter().map(string))?;
    names.sort();
    let mut bounds: Map<_, _> = names.iter().map(|&x| (x, Interval::default())).collect();
    let mut tests = vec![];
    fn gather<'a>(e: &'a V, out: &mut Vec<&'a V>) -> Result<()> {
        if e[0] == "and" {
            for child in op(e)?.1 {
                gather(child, out)?
            }
        } else {
            out.push(e)
        }
        Ok(())
    }
    gather(&p["where"], &mut tests)?;
    let mut rows = vec![];
    for &e in &tests {
        if let Ok(forms) = linear::bounds(e) {
            rows.extend(forms)
        } else if names.len() == 1
            && e[0] == "eq"
            && let Some(bound) = polynomial_bound(&e[1], &e[2])
        {
            bounds.get_mut(names[0]).unwrap().meet(Interval {
                lo: Some(-&bound),
                hi: Some(bound),
            });
        }
    }
    for _ in 0..=names.len() {
        for row in &rows {
            for (key, a) in row {
                let Variable(x) = key else { continue };
                let mut rhs = Z::zero();
                let mut known = true;
                for (other, c) in row {
                    if key == other {
                        continue;
                    }
                    if let Variable(y) = other {
                        let b = &bounds[y.as_str()];
                        let Some(limit) = (if c.is_positive() { &b.lo } else { &b.hi }) else {
                            known = false;
                            break;
                        };
                        rhs -= limit * c;
                    } else if *other == Constant {
                        rhs -= c;
                    }
                }
                if known {
                    bounds
                        .get_mut(x.as_str())
                        .unwrap()
                        .meet(Interval::cut(a, &rhs))
                }
            }
        }
    }
    let mut syms = Symbols::default();
    let mut s = Space::default();
    if bounds.values().any(|b| b.lo.is_none() || b.hi.is_none()) {
        // An unrestricted affine equation has one representative modulo
        // its primitive integer direction. Keep the direction for decoding.
        let e = &p["where"];
        if names.len() == 1 && e[0] == "or" {
            return unary_union(p, names[0]);
        }
        ensure!(
            names.len() == 2 && e[0] == "eq" && rows.len() == 2,
            "no complete finite reduction for this integer system"
        );
        let row = &rows[0];
        let [a, b] =
            [names[0], names[1]].map(|x| row.get(&Variable(x.into())).cloned().unwrap_or_default());
        ensure!(
            !a.is_zero() && !b.is_zero(),
            "expected two nonzero coefficients"
        );
        let g = a.gcd(&b);
        let width = b.abs() / &g;
        let c = row.get(&Constant).cloned().unwrap_or_default();
        let height = (a.abs() * (&width - Z::one()) + c.abs()) / b.abs();
        s.period = Map::from([(names[0].into(), &b / &g), (names[1].into(), -a / g)]);
        s.range(&syms.name(names[0]), 0, limit(&width)? - 1);
        let h = limit(&height)?;
        s.range(&syms.name(names[1]), -h, h);
        syms.require(e, &mut s)?;
        if let Some(cost) = p.get("cost") {
            linear::affine(cost)?;
        }
        if let Some(claim) = p.get("claim") {
            linear::bounds(claim)?;
        }
        return Ok(s);
    }
    if matches!(p["ask"].as_str(), Some("count" | "classify")) {
        // A nonnegative system of equations needs no enumeration box.
        // Keep all equality constraints and drop only literal lower bounds.
        let nonnegative = |x: &str| tests.iter().any(|e| **e == j!(["ge", ["var", x], 0]));
        if bounds
            .values()
            .any(|b| b.hi.as_ref().unwrap() - b.lo.as_ref().unwrap() >= Z::from(limits::STATES))
            && names
                .iter()
                .all(|x| nonnegative(x) && syms.name(x).len() == 1)
            && tests
                .iter()
                .all(|e| e[0] == "eq" || (e[0] == "ge" && e[1][0] == "var" && e[2] == 0))
        {
            for x in names {
                s.axes.push((syms.name(x), j!("natural")));
            }
            for e in tests.into_iter().filter(|e| e[0] == "eq") {
                syms.require(e, &mut s)?;
            }
            return Ok(s);
        }
        // A congruence on one variable restricts its axis to an arithmetic
        // progression. In particular retain the Euclidean residues below zero.
        for (x, b) in bounds {
            let (lo, hi) = (
                limit(b.lo.as_ref().unwrap())?,
                limit(b.hi.as_ref().unwrap())?,
            );
            let name = syms.name(x);
            s.range(&name, lo, hi);
            if lo > hi || lo.abs_diff(hi) >= limits::STATES as u64 {
                continue;
            }
            if let Some(i) = tests.iter().position(|e| {
                e[0] == "eq"
                    && e[1][0] == "mod"
                    && e[1][1] == j!(["var", x])
                    && e[1][2].as_i64().is_some_and(|m| m > 0)
                    && e[2].is_i64()
            }) {
                let e = tests[i];
                let (m, r) = (e[1][2].as_i64().unwrap(), e[2].as_i64().unwrap());
                let axis: Vec<_> = (lo..=hi).filter(|v| v.rem_euclid(m) == r).collect();
                if !axis.is_empty() {
                    s.axes.last_mut().unwrap().1 = j!(axis);
                    tests.remove(i);
                }
            }
        }
        for e in tests {
            syms.require(e, &mut s)?;
        }
        return Ok(s);
    }
    for (x, b) in bounds {
        s.range(
            &syms.name(x),
            limit(&b.lo.unwrap())?,
            limit(&b.hi.unwrap())?,
        );
    }
    syms.finish(p, s)
}
fn limit(x: &Z) -> Result<i64> {
    x.to_i64()
        .context("integer bound exceeds signed 64-bit range")
}

fn unary_union(p: &V, name: &str) -> Result<Space> {
    let mut rule = None;
    for branch in op(&p["where"])?.1 {
        let mut part = None;
        for row in linear::bounds(branch)? {
            let a = row.get(&Variable(name.into())).cloned().unwrap_or_default();
            let b = -row.get(&Constant).cloned().unwrap_or_default();
            let atom = j!(["le", value(a), value(b)]);
            part = Some(if let Some(prev) = part {
                j!(["and", prev, atom])
            } else {
                atom
            });
        }
        let branch = part.unwrap_or_else(|| j!(["free"]));
        rule = Some(if let Some(prev) = rule {
            j!(["or", prev, branch])
        } else {
            branch
        });
    }
    ensure!(
        matches!(string(&p["ask"])?, "count" | "classify"),
        "unsupported unbounded system goal"
    );
    space(&j!({"where":rule,"ask":p["ask"]}))
}

// Cauchy's bound for an equality of univariate polynomials up to degree two.
fn polynomial_bound(a: &V, b: &V) -> Option<Z> {
    fn poly(e: &V) -> Option<[Z; 3]> {
        let z = Z::zero();
        if e.is_number() {
            return Some([int(e).ok()?, z.clone(), z]);
        }
        let (op, args) = op(e).ok()?;
        if op == "var" {
            return Some([z.clone(), Z::one(), z]);
        }
        let mut it = args.iter().map(poly);
        let mut p = it.next()??;
        for q in it {
            let q = q?;
            p = match op {
                "add" => std::array::from_fn(|i| &p[i] + &q[i]),
                "sub" => std::array::from_fn(|i| &p[i] - &q[i]),
                "mul" if (&p[2] * &q[2]).is_zero() && (&p[2] * &q[1] + &p[1] * &q[2]).is_zero() => {
                    std::array::from_fn(|i| (0..=i).map(|j| &p[j] * &q[i - j]).sum())
                }
                _ => return None,
            }
        }
        Some(p)
    }
    let (a, b) = (poly(a)?, poly(b)?);
    let degree = (1..=2).rev().find(|&i| a[i] != b[i])?;
    Some(Z::one() + (0..degree).map(|i| (&a[i] - &b[i]).abs()).max()?)
}
