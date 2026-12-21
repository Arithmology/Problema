use super::*;
use crate::topology::{Space, images, points_mask, space};

fn flag(b: bool) -> String {
    usize::from(b).to_string()
}
fn bit(a: u64, i: usize) -> String {
    flag(a & (1 << i) != 0)
}
fn open(s: &Space, values: &[String]) -> String {
    let mut violations = vec![];
    for (i, &neighbors) in s.neighborhoods.iter().enumerate() {
        for (j, v) in values.iter().enumerate() {
            if i != j && neighbors & (1 << j) != 0 {
                violations.push(format!("{}*(1-{v})", values[i]))
            }
        }
    }
    zero(&sum(violations))
}

pub(super) fn topology(args: &[V]) -> Result<Vec<String>> {
    let (n, gs) = space(&args[0])?;
    let s = Space::new(n, gs)?;
    let bits = |a| (0..n).map(|i| bit(a, i)).collect::<Vec<_>>();
    let mut out = vec![];
    for q in &args[1..] {
        let (tag, vs) = op(q)?;
        let value = match tag {
            "basis" => {
                let sets = collect(vs.iter().map(|v| points_mask(v, n)))?;
                let mut tests = sets.iter().map(|&a| open(&s, &bits(a))).collect::<Vec<_>>();
                for a in &s.neighborhoods {
                    tests.push(nonzero(&sum(sets
                        .iter()
                        .map(|b| zero(&format!("{a}-{b}")))
                        .collect())))
                }
                tests
                    .into_iter()
                    .fold("1".to_string(), |a, b| product(&a, &b))
            }
            "continuous" => {
                let (m, h) = space(&vs[0])?;
                let f = images(&vs[1], n, m)?;
                let mut valid = "1".to_string();
                for v in h {
                    let a = points_mask(v, m)?;
                    valid = product(
                        &valid,
                        &open(&s, &f.iter().map(|&i| bit(a, i)).collect::<Vec<_>>()),
                    );
                }
                valid
            }
            _ => {
                let u = &q[1];
                let selection = match op(u)? {
                    (name @ ("closure" | "interior" | "boundary"), [v]) => {
                        let Some(a) = s.select(v, 2)? else { continue };
                        s.neighborhoods
                            .iter()
                            .map(|&nb| {
                                let hit = nonzero(&format!("{}", a & nb));
                                let outside = nonzero(&format!("{}", !a & nb));
                                match name {
                                    "closure" => format!("min(1,{})", a & nb),
                                    "interior" => zero(&format!("{}", !a & nb)),
                                    _ => format!("({hit}*{outside})"),
                                }
                            })
                            .collect()
                    }
                    ("sublevel", [v, h]) => {
                        let (Some(t), Some(heights)) = (fractions::eval(v)?, coefficients(h)?)
                        else {
                            continue;
                        };
                        heights
                            .iter()
                            .map(|x| compare("le", &lit(&(&x.0 * &t.1)), &lit(&(&x.1 * &t.0))))
                            .collect()
                    }
                    _ => bits(s.select(u, 1)?.context("undefined selection")?),
                };
                match tag {
                    "members" => {
                        for (i, v) in selection.iter().enumerate() {
                            out.push(format!("((x-{i})^2+1-{v})"))
                        }
                        continue;
                    }
                    "size" => sum(selection),
                    "open" => open(&s, &selection),
                    _ => open(
                        &s,
                        &selection
                            .iter()
                            .map(|v| format!("(1-{v})"))
                            .collect::<Vec<_>>(),
                    ),
                }
            }
        };
        out.push(format!("(x-({value}))"));
    }
    Ok(out)
}

pub(super) fn components(args: &[V]) -> Result<Vec<String>> {
    use crate::components::{classes, mask, selected};
    let (n, gs) = space(&args[0])?;
    let Some(a) = selected(&args[1], n)? else {
        return Ok(vec![]);
    };
    let blocks = classes(n, gs, a)?;
    let roots = blocks
        .iter()
        .enumerate()
        .map(|(i, b)| zero(&format!("{}-{}", b & (u32::MAX >> (31 - i)), 1u32 << i)))
        .collect::<Vec<_>>();
    let count = sum(roots.clone());
    let mut out = vec![];
    for q in &args[2..] {
        let tag = string(&q[0])?;
        let expr = match tag {
            "connected" => compare("le", &format!("({count})"), "1"),
            "same" => format!("min(1,{})", blocks[fixed(&q[1])?] & (1 << fixed(&q[2])?)),
            "clopen" => {
                let bits = mask(&q[1], n)?;
                let mut tests = vec![(bits & !a).to_string()];
                for b in &blocks {
                    tests.push(format!("{}*{}", b & bits, b & !bits))
                }
                zero(&sum(tests))
            }
            "component" => {
                let block = blocks[fixed(&q[1])?];
                for j in 0..n {
                    out.push(format!(
                        "((x-{j})^2+{})",
                        zero(&(block & (1 << j)).to_string())
                    ))
                }
                continue;
            }
            "representatives" | "sizes" => {
                for (i, root) in roots.iter().enumerate() {
                    let v = if tag == "sizes" {
                        sum((0..n).map(|j| bit(blocks[i].into(), j)).collect())
                    } else {
                        i.to_string()
                    };
                    out.push(format!("((x-({v}))^2+1-{root})"));
                }
                continue;
            }
            "clopencount" => {
                if roots.is_empty() {
                    "1".into()
                } else {
                    roots
                        .iter()
                        .map(|v| format!("(1+{v})"))
                        .collect::<Vec<_>>()
                        .join("*")
                }
            }
            _ => count.clone(),
        };
        out.push(format!("(x-({expr}))"))
    }
    Ok(out)
}

// For finite spaces, a homeomorphism is a permutation preserving and
// reflecting the specialization preorder. Enumerate permutations only.
fn permutations(xs: &mut [usize], i: usize, emit: &mut impl FnMut(&[usize])) {
    if i == xs.len() {
        emit(xs);
        return;
    }
    for j in i..xs.len() {
        xs.swap(i, j);
        permutations(xs, i + 1, emit);
        xs.swap(i, j)
    }
}
pub(super) fn homeomorphism(args: &[V]) -> Result<Vec<String>> {
    use crate::homeomorphism::{below, signatures};
    let Some(a) = signatures(&args[0])? else {
        return Ok(vec![]);
    };
    let n = a.len();
    let mut out = vec![];
    let sizes = || {
        a.iter()
            .map(|&x| sum(a.iter().map(|&y| flag(below(x, y))).collect()))
    };
    for q in &args[1..] {
        let tag = string(&q[0])?;
        match tag {
            "kolmogorov" => {
                let mut tests = vec![];
                for (i, x) in a.iter().enumerate() {
                    for y in &a[..i] {
                        tests.push(zero(&format!("{x}-{y}")))
                    }
                }
                out.push(format!("(x-{})", zero(&sum(tests))));
            }
            "profile" => out.extend(sizes().map(|size| format!("(x-({size}))"))),
            "frequency" => {
                if let Some(v) = fractions::eval(&q[1])? {
                    let terms = sum(sizes()
                        .map(|s| zero(&format!("({s})*{}-{}", v.1, lit(&v.0))))
                        .collect());
                    out.push(format!("(x-({terms}))"));
                }
            }
            _ => {
                let Some(b) = signatures(&q[1])? else {
                    continue;
                };
                let mut tests = vec![];
                let index = if tag == "images" {
                    Some(fixed(&q[2])?)
                } else {
                    None
                };
                if n == b.len() {
                    let mut record = |f: &[usize]| {
                        let mut pairs = vec![];
                        for i in 0..n {
                            for j in 0..n {
                                if i == j {
                                    continue;
                                }
                                if tag == "check" && i < j {
                                    pairs.push(zero(&format!("{}-{}", f[i], f[j])))
                                }
                                pairs.push(format!(
                                    "({}-{})^2",
                                    flag(below(a[i], a[j])),
                                    flag(below(b[f[i]], b[f[j]]))
                                ));
                            }
                        }
                        let err = sum(pairs);
                        if let Some(i) = index {
                            out.push(format!("((x-{})^2+{err})", f[i]))
                        } else {
                            tests.push(zero(&err))
                        }
                    };
                    if tag == "check" {
                        record(&images(&q[2], n, n)?)
                    } else {
                        permutations(&mut (0..n).collect::<Vec<_>>(), 0, &mut record)
                    }
                }
                if index.is_none() {
                    out.push(format!("(x-{})", nonzero(&sum(tests))))
                }
            }
        }
    }
    Ok(out)
}
