use super::*;

pub(super) fn summation(q: &V) -> Result<Q> {
    series(&q[2], small(&q[1])?, false)
}

fn series(e: &V, n: i128, point: bool) -> Result<Q> {
    match op(e)? {
        (op @ ("add" | "sub"), [a, b]) => series(a, n, point)?.combine(op, &series(b, n, point)?),
        ("delta", [s]) => {
            let (lo, hi) = if point { (n, n + 1) } else { (0, n) };
            series(s, hi, true)?.combine("sub", &series(s, lo, true)?)
        }
        (kind, [a, h, p] | [_, a, h, p]) => {
            let (Some(a), Some(h), Some(cs)) =
                (fractions::eval(a)?, fractions::eval(h)?, coefficients(p)?)
            else {
                return Ok(undefined());
            };
            let sample = |j: i128| {
                let x = format!("({}+{}*{j})", scalar(&a), scalar(&h));
                let parts = cs
                    .iter()
                    .enumerate()
                    .filter(|(_, c)| !c.0.is_zero())
                    .map(|(i, c)| {
                        if i == 0 {
                            scalar(c)
                        } else {
                            format!("{}*{x}^{i}", scalar(c))
                        }
                    })
                    .collect();
                format!("({})", sum(parts))
            };
            let mut terms = vec![];
            if kind == "geometric" {
                let Some(q) = fractions::eval(&e[1])? else {
                    return Ok(undefined());
                };
                for j in if point { n..n + 1 } else { 0..n } {
                    terms.push(if j == 0 {
                        sample(j)
                    } else {
                        format!("{}^{}*{}", scalar(&q), j, sample(j))
                    });
                }
            } else if point {
                terms.push(sample(n));
            } else {
                // In the binomial basis, summing Δ^k P(0) contributes C(n,k+1).
                let mut weight = Z::one();
                for k in 0..cs.len().min(n.try_into().unwrap_or(usize::MAX)) {
                    weight = weight * (n - k as i128) / (k + 1);
                    let mut choose = 1;
                    let mut diff = vec![];
                    for j in 0..=k {
                        let sign = if (k - j).is_multiple_of(2) { 1 } else { -1 };
                        diff.push(format!("({sign}*{choose}*{})", sample(j as i128)));
                        choose = choose * (k - j) / (j + 1);
                    }
                    terms.push(format!("{weight}*({})", sum(diff)));
                }
            }
            Ok(expression(sum(terms)))
        }
        _ => bail!("invalid summation"),
    }
}

pub(super) fn counting(args: &[V]) -> Result<Vec<String>> {
    use crate::counting::{natural, query};
    let [alphabet, groups, qs @ ..] = args else {
        bail!("missing alphabet")
    };
    let Some(m) = natural(alphabet)? else {
        return Ok(vec![]);
    };
    let mut labels = vec![];
    for g in op(groups)?.1 {
        let Some(row) = op(g)?
            .1
            .iter()
            .map(natural)
            .collect::<Result<Option<Vec<_>>>>()?
        else {
            return Ok(vec![]);
        };
        labels.push(row);
    }
    image_factors(collect(qs.iter().map(|q| {
        let (mode, k, t) = query(q)?;
        let Some(t) = natural(t)? else {
            return Ok(undefined());
        };
        let Some(missed) = (labels.len() - t).to_u32() else {
            return Ok(expression("0".into()));
        };
        let mut terms = vec![];
        for mask in 0u32..1 << labels.len() {
            let h = mask.count_ones();
            if h < missed {
                continue;
            }
            let excluded: Set<_> = labels
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .flat_map(|(_, g)| g.iter().filter(|&x| x < &m))
                .collect();
            let n = format!("({m}-{})", excluded.len());
            let total = if k == 0 {
                "1".into()
            } else if mode == "words" {
                format!("{n}^{k}")
            } else {
                (0..k)
                    .map(|i| format!("({n}-{i})"))
                    .collect::<Vec<_>>()
                    .join("*")
            };
            let choose = (1..=missed).fold(1, |a, j| a * (h + 1 - j) / j);
            let sign = if (h - missed).is_multiple_of(2) {
                1
            } else {
                -1
            };
            terms.push(format!("({sign}*{choose}*{total})"));
        }
        Ok(expression(sum(terms)))
    }))?)
}

pub(super) fn recurrence(args: &[V]) -> Result<Vec<String>> {
    use crate::recurrence::{dot, square};
    let [start, update, qs @ ..] = args else {
        bail!("missing recurrence")
    };
    let Some(mut initial) = coefficients(start)? else {
        return Ok(vec![]);
    };
    initial.insert(0, unit());
    let mut first = vec![Fraction(Z::zero(), Z::one()); initial.len()];
    first[0] = unit();
    let mut rows = vec![first];
    for r in op(update)?.1 {
        let Some(row) = coefficients(r)? else {
            return Ok(vec![]);
        };
        rows.push(row);
    }
    // Compose the observation row with powers of the transition. Leave
    // the initial state as independent operands in the resulting linear form.
    let mut powers = vec![rows];
    image_factors(collect(qs.iter().map(|q| {
        let Some(mut row) = coefficients(&q[2])? else {
            return Ok(undefined());
        };
        let mut n = small(&q[1])?;
        let mut bit = 0;
        while n > 0 {
            if powers.len() <= bit {
                powers.push(square(&powers[bit - 1])?);
            }
            if n % 2 == 1 {
                row =
                    collect((0..row.len()).map(|i| dot(&row, powers[bit].iter().map(|v| &v[i]))))?;
            }
            n /= 2;
            bit += 1;
        }
        let terms = row
            .iter()
            .zip(&initial)
            .map(|(a, b)| format!("{}*{}", scalar(a), scalar(b)))
            .collect();
        Ok(expression(sum(terms)))
    }))?)
}

pub(super) fn convergence(q: &V) -> Result<Q> {
    let (test, series, ts) = crate::convergence::request(q)?;
    let mut unstable = Map::<Fraction, Vec<Fraction>>::new();
    let mut terms = vec![];
    for t in ts {
        let (Some(a), Some(b)) = (fractions::eval(&t[1])?, fractions::eval(&t[2])?) else {
            return Ok(undefined());
        };
        if t[0] == "mode" {
            if !series && b == unit() {
                terms.push(scalar(&a));
            } else if b.0.abs() >= b.1 {
                unstable.entry(b).or_default().push(a);
            } else if series {
                terms.push(format!("{}/(1-{})", scalar(&a), scalar(&b)));
            }
        } else if !b.0.is_positive() {
            return Ok(undefined());
        } else if series {
            terms.push(format!("{}/({}^{})", scalar(&a), scalar(&b), t[3]));
        }
    }
    // Each unstable mode must cancel independently, in integer units.
    let mut valid = "1".to_string();
    for row in unstable.values() {
        let d = row.iter().fold(Z::one(), |d, c| d.lcm(&c.1));
        let s = sum(row
            .iter()
            .map(|c| number_text(&value(&c.0 * (&d / &c.1))))
            .collect());
        valid = product(&valid, &zero(&s));
    }
    Ok(if test {
        expression(valid)
    } else {
        Q(format!("({})", sum(terms)), valid)
    })
}
