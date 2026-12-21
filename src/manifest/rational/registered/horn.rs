//! Unroll finite Horn derivations by proof height. Each unfolding uses
//! only the preceding layer, so unsupported cycles cannot prove themselves.
use super::*;

struct Rule {
    head: usize,
    body: Vec<usize>,
    guard: String,
}
fn guard(x: &V) -> Result<String> {
    Ok(fractions::eval(x)?.map_or_else(|| "0".into(), |x| compare("gt", &lit(&x.0), "0")))
}
fn indices(v: &V) -> Result<Vec<usize>> {
    collect(op(v)?.1.iter().map(fixed))
}
fn initial(n: usize, given: &[usize]) -> Vec<String> {
    let mut row = vec!["0".to_string(); n];
    for &i in given {
        row[i] = "1".into()
    }
    row
}
fn step(rules: &[Rule], row: &[String], given: &[usize]) -> Result<Vec<String>> {
    let mut terms = vec![Set::new(); row.len()];
    let mut bytes = 0;
    for r in rules {
        if r.guard == "0" || r.body.iter().any(|&i| row[i] == "0") {
            continue;
        }
        let mut factors = Set::from([r.guard.as_str()]);
        for &i in &r.body {
            factors.insert(&row[i]);
        }
        if factors.len() > 1 {
            factors.remove("1");
        }
        bytes += factors.iter().map(|t| t.len() + 1).sum::<usize>();
        ensure!(bytes < 1_900_000, "Horn expansion exceeds manifest limits");
        terms[r.head].insert(factors.into_iter().collect::<Vec<_>>().join("*"));
    }
    let mut out = initial(row.len(), given);
    for (x, alts) in out.iter_mut().zip(terms) {
        if x == "1" || alts.is_empty() {
            continue;
        }
        *x = if alts.contains("1") {
            "1".into()
        } else if alts.len() == 1 {
            alts.into_iter().next().unwrap()
        } else {
            nonzero(&sum(alts.into_iter().collect()))
        };
    }
    Ok(out)
}

fn closure(
    rules: &[Rule],
    n: usize,
    given: &[usize],
    target: Option<usize>,
) -> Result<(Vec<String>, Vec<String>)> {
    let mut row = initial(n, given);
    let mut height = vec![];
    for _ in 0..n {
        if let Some(i) = target {
            height.push(format!("(1-{})", row[i]));
        }
        let next = step(rules, &row, given)?;
        if row == next {
            break;
        }
        row = next;
    }
    Ok((row, height))
}

pub(super) fn induction(e: &V) -> Result<Vec<String>> {
    let (n, rs, qs) = crate::induction::system(e)?;
    let rules = collect(rs.iter().map(|r| {
        Ok(Rule {
            head: fixed(&r[1])?,
            body: indices(&r[2])?,
            guard: if let Some(v) = r.get(3) {
                guard(v)?
            } else {
                "1".into()
            },
        })
    }))?;
    let (row, _) = closure(&rules, n, &[], None)?;
    let mut out = vec![];
    for q in qs {
        let tag = string(&q[0])?;
        let expr = match tag {
            "members" | "project" => {
                for (i, x) in row.iter().enumerate() {
                    let v = if tag == "members" {
                        i.to_string()
                    } else {
                        let Some(f) = fractions::eval(&q[1][i + 1])? else {
                            continue;
                        };
                        scalar(&f)
                    };
                    out.push(format!("((x-{v})^2+1-{x})"));
                }
                continue;
            }
            "size" => sum(row.clone()),
            "derivable" => row[fixed(&q[1])?].clone(),
            "proof" => {
                let mut known = initial(n, &[]);
                let mut tests = vec![];
                for i in indices(&q[2])? {
                    tests.push(step(&rules, &known, &[])?[i].clone());
                    known[i] = "1".into();
                }
                tests.push(known[fixed(&q[1])?].clone());
                tests.join("*")
            }
            _ => {
                let p = &q[1];
                let pred = if p[0] == "atoms" {
                    initial(n, &indices(p)?)
                } else {
                    collect(op(&p[1])?.1.iter().map(guard))?
                };
                let source = if tag == "invariant" {
                    row.clone()
                } else {
                    step(&rules, &pred, &[])?
                };
                let violations = sum(source
                    .iter()
                    .zip(&pred)
                    .map(|(x, y)| {
                        if tag == "fixed" {
                            format!("({x}-{y})^2")
                        } else {
                            format!("{x}*(1-{y})")
                        }
                    })
                    .collect());
                zero(&violations)
            }
        };
        out.push(format!("(x-({expr}))"))
    }
    Ok(out)
}
pub(super) fn conjectures(args: &[V]) -> Result<Vec<String>> {
    let n = fixed(&args[0])?;
    let rules = collect(op(&args[1])?.1.iter().map(|r| {
        Ok(Rule {
            head: fixed(&r[2])?,
            body: collect(op(r)?.1[2..].iter().map(fixed))?,
            guard: guard(&r[1])?,
        })
    }))?;
    let mut out = vec![];
    for q in &args[2..] {
        let given = indices(&q[1])?;
        let tag = string(&q[0])?;
        let goal = q.get(2).map(fixed).transpose()?;
        if tag == "explain" {
            let target = goal.context("missing target")?;
            let pool = given
                .into_iter()
                .collect::<Set<_>>()
                .into_iter()
                .collect::<Vec<_>>();
            let mut possible = vec![];
            for code in 0..1usize << pool.len() {
                let hs = pool
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| code & (1 << i) != 0)
                    .map(|(_, x)| *x)
                    .collect::<Vec<_>>();
                let mask = hs.iter().fold(0u64, |m, &x| m | (1 << x));
                let (row, _) = closure(&rules, n, &hs, None)?;
                possible.push(row[target].clone());
                let mut tests = vec![format!("(x-{mask})^2+1-{}", row[target])];
                for i in 0..pool.len() {
                    if code & (1 << i) != 0 {
                        tests.push(possible[code ^ (1 << i)].clone())
                    }
                }
                out.push(format!("({})", sum(tests)));
            }
            continue;
        }
        let (row, height) = closure(&rules, n, &given, goal.filter(|_| tag == "height"))?;
        if let Some(g) = goal {
            out.push(match tag {
                "height" => format!("((x-({}))^2+1-{})", sum(height), row[g]),
                "follows" => format!("(x-{})", row[g]),
                _ => {
                    let code = sum(row
                        .iter()
                        .enumerate()
                        .map(|(i, t)| format!("{}*{t}", 1u64 << i))
                        .collect());
                    format!("((x-({code}))^2+{})", row[g])
                }
            });
        } else {
            for (i, t) in row.iter().enumerate() {
                out.push(format!("((x-{i})^2+1-{t})"))
            }
        }
    }
    Ok(out)
}
