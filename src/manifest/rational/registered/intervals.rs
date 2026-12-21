use super::*;

pub(super) fn signs(args: &[V]) -> Result<Vec<String>> {
    use crate::signs::{compile, samples};
    let mut base = vec![];
    let Some(test) = compile(&args[0], &mut base)? else {
        return Ok(vec![]);
    };
    let mut out = vec![];
    for q in &args[1..] {
        let tag = string(&q[0])?;
        let mut cuts = base.clone();
        let Some(region) = compile(&q[1], &mut cuts)? else {
            continue;
        };
        cuts.sort();
        cuts.dedup();
        let points = samples(&cuts)?;
        // A cell has constant truth between consecutive breakpoints.
        // Each candidate edge must exclude every earlier (or later) cell.
        let mut cells = points
            .iter()
            .map(|x| {
                format!(
                    "({}*{})",
                    usize::from(region(x)),
                    usize::from(test(x) != (tag == "every"))
                )
            })
            .collect::<Vec<_>>();
        if matches!(tag, "every" | "possible") {
            let n = sum(cells);
            let value = if tag == "every" {
                zero(&n)
            } else {
                nonzero(&n)
            };
            out.push(format!("(x-{value})"));
            continue;
        }
        let right = matches!(tag, "greatest" | "supremum");
        if right {
            cells.reverse();
            cuts.reverse();
        }
        for (i, c) in cuts.iter().enumerate() {
            let k = 2 * i + 1;
            let at = if matches!(tag, "least" | "greatest") {
                cells[k].clone()
            } else {
                format!("max({},{})", cells[k], cells[k + 1])
            };
            let before = sum(cells[..k].to_vec());
            out.push(format!("((x*{}-{})^2+1-{at}+{before})", c.1, lit(&c.0)));
        }
    }
    Ok(out)
}

pub(super) fn projections(args: &[V]) -> Result<Vec<String>> {
    use crate::projections::{intervals, reduce};
    let Some(d) = reduce(&args[0], 0)? else {
        return Ok(vec![]);
    };
    let xs = intervals(d);
    let mut out = vec![];
    for q in &args[1..] {
        let tag = string(&q[0])?;
        match tag {
            "size" => {
                let Some(lengths) = xs
                    .iter()
                    .map(|b| {
                        Some(format!(
                            "({}-{}+1)",
                            lit(b.hi.as_ref()?),
                            lit(b.lo.as_ref()?)
                        ))
                    })
                    .collect::<Option<Vec<_>>>()
                else {
                    continue;
                };
                out.push(format!("(x-({}))", sum(lengths)));
            }
            "possible" => out.push(format!("(x-min(1,{}))", xs.len())),
            "necessary" => {
                let bounded = xs
                    .iter()
                    .map(|r| usize::from(r.lo.is_some()) + usize::from(r.hi.is_some()))
                    .sum::<usize>();
                out.push(format!(
                    "(x-min(1,{})*{})",
                    xs.len(),
                    zero(&bounded.to_string())
                ));
            }
            "among" => {
                for v in op(&q[1])?.1 {
                    let Some(Fraction(z, _)) = fractions::eval(v)?.filter(|x| x.1.is_one()) else {
                        continue;
                    };
                    let z = lit(&z);
                    let mut tests = vec![];
                    for b in &xs {
                        let lo =
                            b.lo.as_ref()
                                .map_or_else(|| "1".into(), |l| compare("ge", &z, &lit(l)));
                        let hi =
                            b.hi.as_ref()
                                .map_or_else(|| "1".into(), |h| compare("le", &z, &lit(h)));
                        tests.push(product(&lo, &hi));
                    }
                    out.push(format!("((x-{z})^2+{})", zero(&sum(tests))));
                }
            }
            _ => {
                let right = matches!(tag, "greatest" | "below");
                let bound = if matches!(tag, "below" | "above") {
                    let Some(Fraction(n, d)) = fractions::eval(&q[1])? else {
                        continue;
                    };
                    Some(if right {
                        n.div_floor(&d)
                    } else {
                        n.div_ceil(&d)
                    })
                } else {
                    None
                };
                let mut prior = vec![];
                for i in 0..xs.len() {
                    let b = &xs[if right { xs.len() - 1 - i } else { i }];
                    let (edge, far) = if right {
                        (&b.hi, &b.lo)
                    } else {
                        (&b.lo, &b.hi)
                    };
                    let feasible = if let (Some(t), Some(f)) = (&bound, far) {
                        compare(if right { "ge" } else { "le" }, &lit(t), &lit(f))
                    } else {
                        "1".into()
                    };
                    let val = match (edge, &bound) {
                        (Some(z), Some(t)) => format!(
                            "{}({},{})",
                            if right { "min" } else { "max" },
                            lit(z),
                            lit(t)
                        ),
                        (Some(z), _) | (_, Some(z)) => lit(z),
                        _ => break,
                    };
                    out.push(format!("((x-{val})^2+1-{feasible}+{})", sum(prior.clone())));
                    prior.push(feasible);
                }
            }
        }
    }
    Ok(out)
}

fn population(a: &[Z], b: &[Z], l: &Z, h: &Z) -> String {
    if l > h || a.iter().zip(b).any(|(x, y)| x > y) {
        return "0".into();
    }
    let simplex = |t: Z| {
        if t.is_negative() {
            "0".into()
        } else {
            (1..=a.len())
                .map(|k| format!("({t}+{k})/{k}"))
                .collect::<Vec<_>>()
                .join("*")
        }
    };
    let mut terms = vec![];
    for subset in 0u32..1 << a.len() {
        let start: Z = (0..a.len())
            .map(|i| {
                if subset & (1 << i) == 0 {
                    a[i].clone()
                } else {
                    &b[i] + 1
                }
            })
            .sum();
        let (hi, lo) = (simplex(h - &start), simplex(l - start - 1));
        terms.push(if subset.count_ones().is_multiple_of(2) {
            format!("({hi}-{lo})")
        } else {
            format!("({lo}-{hi})")
        });
    }
    format!("({})", sum(terms))
}

// The requested coordinate is where the cumulative population first
// exceeds the residual rank. Keep that crossing in the declaration.
fn unrank(a: &[Z], b: &[Z], l: &Z, h: &Z, mut r: Z, axis: usize) -> Option<String> {
    use crate::regions::count;
    if r.is_negative() || r >= count(a, b, l, h) {
        return None;
    }
    let mut cap = b.to_vec();
    let mut prefix = Z::zero();
    for j in 0..=axis {
        let (lo, hi) = (l - &prefix, h - &prefix);
        let mut mass = |t: Z| {
            cap[j] = t;
            count(&a[j..], &cap[j..], &lo, &hi)
        };
        let (mut x, mut y) = (a[j].clone(), b[j].clone());
        if j == axis && j + 1 == a.len() {
            return Some(format!("max({},{})+{}", lit(&a[j]), lit(&lo), r));
        }
        while &y - &x > Z::from(if j == axis { 7 } else { 0 }) {
            let mid: Z = (&x + &y) >> 1;
            if mass(mid.clone()) > r {
                y = mid
            } else {
                x = mid + 1
            }
        }
        if j == axis {
            let mut steps = vec![lit(&x)];
            while x < y {
                steps.push(compare("le", &mass(x.clone()).to_string(), &r.to_string()));
                x += 1;
            }
            return Some(sum(steps));
        }
        r -= mass(&x - 1);
        prefix += x;
    }
    None
}

pub(super) fn regions(args: &[V]) -> Result<Vec<String>> {
    use crate::regions::{integer, mask, row};
    let (Some(a), Some(b), Some(l), Some(h)) = (
        row(op(&args[0])?.1)?,
        row(op(&args[1])?.1)?,
        integer(&args[2])?,
        integer(&args[3])?,
    ) else {
        return Ok(vec![]);
    };
    let mut out = vec![];
    for q in &args[4..] {
        let (tag, xs) = op(q)?;
        let expr = match tag {
            "population" => population(&a, &b, &l, &h),
            "position" => {
                let Some(point) = row(xs)? else { continue };
                let total: Z = point.iter().sum();
                if total < l
                    || total > h
                    || (0..point.len()).any(|i| point[i] < a[i] || point[i] > b[i])
                {
                    continue;
                }
                let mut terms = vec![];
                let mut cap = b.clone();
                let mut prefix = Z::zero();
                for (j, x) in point.iter().enumerate() {
                    cap[j] = x - 1;
                    terms.push(population(
                        &a[j..],
                        &cap[j..],
                        &(&l - &prefix),
                        &(&h - &prefix),
                    ));
                    prefix += x;
                }
                sum(terms)
            }
            "unrank" => {
                let Some(r) = integer(&q[1])? else { continue };
                let Some(expr) = unrank(&a, &b, &l, &h, r, fixed(&q[2])?) else {
                    continue;
                };
                expr
            }
            _ => {
                let m = mask(xs, a.len())?;
                if l > h
                    || a.iter().sum::<Z>() > h
                    || b.iter().sum::<Z>() < l
                    || a.iter().zip(&b).any(|(x, y)| x > y)
                {
                    continue;
                }
                let part = |row: &[Z], yes| {
                    sum(row
                        .iter()
                        .zip(&m)
                        .filter(|(_, t)| **t == yes)
                        .map(|(x, _)| lit(x))
                        .collect())
                };
                if tag == "least" {
                    format!("max({},{}-({}))", part(&a, true), lit(&l), part(&b, false))
                } else {
                    format!("min({},{}-({}))", part(&b, true), lit(&h), part(&a, false))
                }
            }
        };
        out.push(format!("(x-({expr}))"))
    }
    Ok(out)
}
