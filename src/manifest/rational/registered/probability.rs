use super::*;

fn compare_fractions(cmp: &str, a: &Fraction, b: &Fraction) -> String {
    compare(cmp, &lit(&(&a.0 * &b.1)), &lit(&(&b.0 * &a.1)))
}
pub(super) fn distribution(args: &[V]) -> Result<Vec<String>> {
    let knots = crate::distribution::sweep(op(&args[0])?.1)?;
    let Some(last) = knots.last() else {
        return Ok(vec![]);
    };
    let total = scalar(&last.after);
    let cut = |x: &Fraction, closed: bool| {
        let i = knots.partition_point(|k| &k.x <= x);
        let Some(k) = knots[..i].last() else {
            return "0".into();
        };
        if !closed && &k.x == x {
            return scalar(&k.before);
        }
        format!(
            "({}+{}*({}-{}))",
            scalar(&k.after),
            scalar(&k.slope),
            scalar(x),
            scalar(&k.x)
        )
    };
    let mut out = vec![];
    for q in &args[1..] {
        let tag = string(&q[0])?;
        let Some(x) = fractions::eval(&q[1])? else {
            continue;
        };
        let weight = match tag {
            "quantile" => {
                if !x.0.is_positive() || x.0 > x.1 {
                    continue;
                }
                let target = Fraction(&last.after.0 * &x.0, &last.after.1 * &x.1);
                for (i, k) in knots.iter().enumerate() {
                    let prior = if i == 0 {
                        "1".into()
                    } else {
                        compare_fractions("gt", &target, &knots[i - 1].after)
                    };
                    let atom = format!(
                        "{prior}*{}*{}",
                        compare_fractions("le", &target, &k.after),
                        compare_fractions("ge", &target, &k.before)
                    );
                    out.push(format!("((x-{})^2+1-{atom})", scalar(&k.x)));
                    if i > 0 {
                        let p = &knots[i - 1];
                        if !p.slope.0.is_zero() {
                            let segment =
                                format!("{prior}*{}", compare_fractions("lt", &target, &k.before));
                            out.push(format!(
                                "(({}*(x-{})+{}-{total}*{})^2+1-{segment})",
                                scalar(&p.slope),
                                scalar(&p.x),
                                scalar(&p.after),
                                scalar(&x)
                            ));
                        }
                    }
                }
                continue;
            }
            "below" | "cdf" => cut(&x, tag == "cdf"),
            "mass" => format!("({}-{})", cut(&x, true), cut(&x, false)),
            _ => {
                let Some(y) = fractions::eval(&q[2])? else {
                    continue;
                };
                format!(
                    "max(0,{}-{})",
                    cut(&y, matches!(tag, "closed" | "rightclosed")),
                    cut(&x, matches!(tag, "open" | "rightclosed"))
                )
            }
        };
        out.push(format!("(x*{total}-{weight})"))
    }
    Ok(out)
}

pub(super) fn inference(args: &[V]) -> Result<Vec<String>> {
    use crate::inference::score;
    let tail = string(&args[0][0])?;
    let Some(level) = fractions::eval(&args[1])?.filter(|f| !f.0.is_negative() && f.0 <= f.1)
    else {
        return Ok(vec![]);
    };
    let mut ms = vec![];
    let mut work = 0;
    for law in op(&args[2])?.1 {
        let Some(label) = fractions::eval(&law[1])? else {
            return Ok(vec![]);
        };
        let table = estimation::table(&law[2], &mut work)?;
        if table.is_empty() {
            return Ok(vec![]);
        }
        let total: Z = table.values().sum();
        ms.push((label, table, total));
    }
    let mass = |i: usize, z: &Fraction| {
        let (label, samples, _) = &ms[i];
        let threshold = score(tail, label, z);
        format!(
            "({})",
            sum(samples
                .iter()
                .filter(|(x, _)| score(tail, label, x) >= threshold)
                .map(|(_, w)| w.to_string())
                .collect())
        )
    };
    let reject = |i: usize, z: &Fraction| {
        compare(
            "le",
            &format!("{}*{}", mass(i, z), level.1),
            &format!("{}*{}", ms[i].2, level.0),
        )
    };
    let mut out = vec![];
    for q in &args[3..] {
        let tag = string(&q[0])?;
        match tag {
            "confidence" | "interval" => {
                let Some(z) = fractions::eval(&q[1])? else {
                    continue;
                };
                let rejections = (0..ms.len()).map(|i| reject(i, &z)).collect::<Vec<_>>();
                for (i, (a, _, _)) in ms.iter().enumerate() {
                    let mut tests = vec![format!("(x-{})^2", scalar(a)), rejections[i].clone()];
                    if tag == "interval" {
                        let side = |less: bool| {
                            ms.iter()
                                .enumerate()
                                .filter(|(_, r)| r.0 != *a && (r.0 < *a) == less)
                                .map(|(j, _)| rejections[j].clone())
                                .fold("1".to_string(), |a, b| product(&a, &b))
                        };
                        tests.push(format!("(1-max({},{}))", side(true), side(false)));
                    }
                    out.push(format!("({})", sum(tests)));
                }
            }
            "pvalue" | "reject" => {
                let i = fixed(&q[1])?;
                let Some(z) = fractions::eval(&q[2])? else {
                    continue;
                };
                out.push(if tag == "reject" {
                    format!("(x-{})", reject(i, &z))
                } else {
                    format!("(x*{}-{})", ms[i].2, mass(i, &z))
                });
            }
            _ => {
                let i = fixed(&q[1])?;
                let (_, samples, total) = &ms[if tag == "size" { i } else { fixed(&q[2])? }];
                let terms = sum(samples
                    .iter()
                    .map(|(z, w)| {
                        let r = reject(i, z);
                        if tag == "beta" {
                            format!("{w}*(1-{r})")
                        } else {
                            format!("{w}*{r}")
                        }
                    })
                    .collect());
                out.push(format!("(x*{total}-({terms}))"));
            }
        }
    }
    Ok(out)
}
