//! Invert the small counting language to make new questions, or run the
//! applicable strategies against one fixed question. Every released solution
//! goes through the same public verifier as an ordinary submission.
use super::*;
use logic::sets::reform;
use std::time::Instant;

fn dimension(x: &V) -> Result<usize> {
    x.as_u64()
        .filter(|v| *v <= 128)
        .map(|v| v as usize)
        .context("expected a dimension from 0 to 128")
}

fn parts(formula: &V) -> Result<&[V]> {
    if let ("product", [items]) = op(formula)? {
        let factors = array(items)?;
        ensure!(
            (2..=32).contains(&factors.len()),
            "expected 2 to 32 factors"
        );
        Ok(factors)
    } else {
        Ok(std::slice::from_ref(formula))
    }
}

// Validate dimensions before constructing any ranges. Reserve all mandatory
// cells first, so an optional change of coordinates cannot crowd out a factor.
fn dimensions(f: &V) -> Result<(usize, usize)> {
    Ok(match op(f)? {
        ("choose", [n, k]) => {
            let n = dimension(n)?;
            ensure!(dimension(k)? <= n, "impossible subset size");
            (n, 1)
        }
        ("interleave", [v]) => {
            let qs = array(v)?;
            ensure!((1..=128).contains(&qs.len()), "expected 1 to 128 quotas");
            let n = collect(qs.iter().map(dimension))?.iter().sum::<usize>();
            ensure!(n <= 128, "too many positions");
            (n, qs.len())
        }
        ("matching", [m, n]) => (dimension(m)?, dimension(n)?),
        ("acyclic", [m]) => {
            let m = dimension(m)?;
            (m, m)
        }
        _ => bail!("unknown counting formula"),
    })
}

fn design(formula: &V) -> Result<V> {
    external(formula)?;
    let factors = parts(formula)?;
    let dims = collect(factors.iter().map(dimensions))?;
    let used = dims.iter().map(|(m, n)| m * n).sum::<usize>();
    ensure!(used <= 128, "at most 128 membership bits");
    let mut spare = 128 - used;
    // The forward planner tries compact and direct word representations.
    // Keep an explicitly requested two-symbol interleaving on the direct route.
    let expand = !factors
        .iter()
        .any(|f| f[0] == "interleave" && f[1].as_array().is_some_and(|qs| qs.len() == 2));
    let required = factors.len()
        + factors
            .iter()
            .filter(|f| f[0] == "matching" || f[0] == "interleave")
            .count();
    ensure!(required <= 32, "too many set declarations");
    let mut extra_axes = 32 - required;
    let mut axes = j!({});
    let mut vars = vec![];
    let mut tests = vec![];
    for (i, (f, (m, n))) in factors.iter().zip(dims).enumerate() {
        let x = format!("x{i}");
        let a = format!("U{i}");
        let b = format!("V{i}");
        axes[&a] = j!((0..m).collect::<Vec<_>>());
        let var = j!(["var", x]);
        let (op, args) = op(f)?;
        let test = match op {
            "choose" if expand && m <= spare && extra_axes > 0 => {
                extra_axes -= 1;
                let k = dimension(&args[1])?;
                spare -= m;
                axes[&b] = j!(["A", "B"]);
                vars.push(j!([x, a, b]));
                j!(["arrange", var, k, m - k])
            }
            "choose" => {
                vars.push(j!([x, a]));
                j!(["exactly", var, args[1]])
            }
            "interleave" => {
                axes[&b] = j!((0..n).collect::<Vec<_>>());
                vars.push(j!([x, a, b]));
                let qs = array(&args[0])?;
                if qs.iter().all(|q| q == 1) {
                    j!(["permutation", var])
                } else {
                    V::Array(
                        [j!("arrange"), var]
                            .into_iter()
                            .chain(qs.iter().cloned())
                            .collect(),
                    )
                }
            }
            "matching" | "acyclic" => {
                let cap = if op == "matching" {
                    axes[&b] = j!((0..n).collect::<Vec<_>>());
                    vars.push(j!([x, a, b]));
                    1
                } else {
                    vars.push(j!([x, a, a]));
                    m.saturating_sub(1)
                };
                if m == 0 {
                    j!([op, var])
                } else {
                    j!(["and", [op, var], ["atmost", ["row", var, 0], cap]])
                }
            }
            _ => unreachable!(),
        };
        tests.push(test);
    }
    let test = if tests.len() == 1 {
        tests.pop().unwrap()
    } else {
        tests.insert(0, j!("and"));
        V::Array(tests)
    };
    Ok(j!({"sets":{"universes":axes,"variables":vars},"where":test,"ask":"count"}))
}

/// Declare the problem constructed from a counting formula, before planning or proof.
pub fn manifest(formula: &V) -> Result<V> {
    crate::manifest(&design(formula)?)
}

/// Create a problem by reversing a certified arithmetic plan. A formula is
/// accepted only when the forward planner recovers it from the generated input.
pub fn synthesize(formula: &V) -> Result<Outcome> {
    let p = design(formula)?;
    model::Model::new(&p, false)?;
    let plan = reform::candidates(&p)?
        .into_iter()
        .find(|c| &c.formula == formula)
        .context("no round trip for this design")?;
    verify(&p, &plan.bundle(&p), Check::default())
}

#[derive(Clone, Copy)]
enum Route {
    Arithmetic(usize),
    Diagram,
}

fn trial(p: &V, route: Route) -> Result<V> {
    external(p)?;
    model::Model::new(p, false)?;
    match route {
        Route::Arithmetic(i) => Ok(reform::candidates(p)?
            .get(i)
            .context("missing strategy")?
            .bundle(p)),
        Route::Diagram => logic::propose_diagram(p),
    }
}

fn median(ns: &[u64]) -> u64 {
    let mut sorted = ns.to_vec();
    sorted.sort_unstable();
    sorted[sorted.len() / 2]
}

/// Benchmark verified routes for the same public question. Proof rejection always
/// aborts. Only a documented search limit can yield a declined baseline.
pub fn compare(p: &V, runs: usize, baseline: bool) -> Result<V> {
    ensure!(matches!(runs, 1 | 3 | 5 | 7), "runs must be 1, 3, 5 or 7");
    external(p)?;
    model::Model::new(p, false)?;
    let layout = logic::sets::Layout::new(p)?;
    let plans = reform::candidates(p)?;
    ensure!(!plans.is_empty(), "no specialized counting route");
    let mut routes: Vec<_> = (0..plans.len()).map(Route::Arithmetic).collect();
    if baseline {
        routes.push(Route::Diagram);
    }
    let mut reports = vec![];
    let mut answer = None;
    let mut winner = None;
    let mut certificate = V::Null;
    'route: for route in routes {
        let mut totals = vec![];
        let mut search = vec![];
        let mut saved = None;
        for _ in 0..runs {
            let t = Instant::now();
            let b = match trial(p, route) {
                Ok(b) => b,
                Err(e) if matches!(route, Route::Diagram) && e.is::<logic::DiagramLimit>() => {
                    reports.push(j!({"route":"diagram","declined":e.to_string()}));
                    continue 'route;
                }
                Err(e) => return Err(e),
            };
            search.push(t.elapsed().as_nanos() as u64);
            let result = verify(p, &b, Check::default())?;
            totals.push(t.elapsed().as_nanos() as u64);
            let c = &result.certificate;
            // Compare observations invariant under ties and different
            // complete representations. Both routes prove the original role.
            let outcome = if result.refuted() {
                j!(["refuted"])
            } else {
                ensure!(has(c, "answer"), "no verified answer");
                match string(&p["ask"])? {
                    "all" | "one" => j!(["solved"]),
                    "min" | "max" => layout.observe(p, &c["answer"])?["cost"].clone(),
                    _ => c["answer"].clone(),
                }
            };
            ensure!(
                answer.get_or_insert(outcome.clone()) == &outcome,
                "verified outcomes disagree"
            );
            ensure!(
                saved.get_or_insert(c.clone()) == c,
                "certificate changed between runs"
            );
        }
        let c = saved.context("missing result")?;
        let source = verify::prepare(p, c.clone(), Judgment::All, 0)?;
        let name = match route {
            Route::Arithmetic(i) => j!(plans[i].steps),
            Route::Diagram => j!("diagram"),
        };
        let total = median(&totals);
        if winner.is_none_or(|v| total < v) {
            winner = Some(total);
            certificate = c.clone();
        }
        let mut report = j!({"route":name,"certificate_bytes":serde_json::to_vec(&c)?.len(),
            "lean_bytes":replay::HEADER.len()+source.code.len(),
            "proposal_ns":search,"total_ns":totals,"median_total_ns":total});
        if let Route::Arithmetic(i) = route {
            report["formula"] = plans[i].formula.clone();
            report["reduced"] = plans[i].normal.clone();
        }
        reports.push(report);
    }
    Ok(j!({"runs":runs,"routes":reports,"fastest":certificate}))
}

#[cfg(test)]
mod tests;
