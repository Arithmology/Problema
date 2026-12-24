//! Evidence of reachability and differences between two readings.
use super::*;
use generate::{evaluate, scalar_region};
use model::{Kind, Model};

fn branches(
    expr: &V,
    path: &str,
    guards: &mut Vec<V>,
    out: &mut Vec<(String, Vec<V>)>,
) -> Result<()> {
    if !expr.is_array() {
        return Ok(());
    }
    let (op, args) = op(expr)?;
    match op {
        "table" => {
            for (i, col) in array(&args[0])?.iter().enumerate() {
                branches(col, &format!("{path}/1/{i}"), guards, out)?;
            }
        }
        "if" | "implies" => {
            let test = &args[0];
            branches(test, &format!("{path}/1"), guards, out)?;
            for (i, yes) in [(1, true), (2, false)] {
                guards.push(if yes { test.clone() } else { j!(["not", test]) });
                out.push((format!("{path}/1={yes}"), guards.clone()));
                if let Some(body) = args.get(i) {
                    branches(body, &format!("{path}/{}", i + 1), guards, out)?;
                }
                guards.pop();
            }
        }
        _ => {
            for (i, arg) in args.iter().enumerate() {
                branches(arg, &format!("{path}/{}", i + 1), guards, out)?;
            }
        }
    }
    Ok(())
}

/// Check feasibility and every guarded branch, plus optional named conditions.
pub fn audit(p: &V, probes: Option<&V>, require_all: bool, emit: Option<&Path>) -> Result<V> {
    external(p)?;
    let m = Model::new(p, false)?;
    let mut cases = vec![("feasible".to_owned(), vec![])];
    if !matches!(m.kind, Kind::Scalar | Kind::Rational | Kind::Ratio) {
        for k in ["where", "claim", "cost"] {
            branches(&p[k], &format!("/{k}"), &mut vec![], &mut cases)?;
        }
    }
    if let Some(probes) = probes {
        external(probes)?;
        for (name, e) in obj(probes)? {
            ensure!(
                !matches!(m.kind, Kind::Scalar | Kind::Rational | Kind::Ratio),
                "probes require named variables"
            );
            variable(name)?;
            cases.push((format!("probe/{name}"), vec![e.clone()]));
        }
    }
    ensure!(cases.len() <= 65, "at most 64 branch outcomes and probes");
    let mut pairs = vec![];
    for (_, guards) in &cases {
        let mut q = p.clone();
        if !guards.is_empty() {
            let mut args = vec![j!("and"), p["where"].clone()];
            args.extend_from_slice(guards);
            q["where"] = V::Array(args);
        }
        pairs.push((q.clone(), j!({"problem":q})));
    }
    let results = verify::batch(
        pairs,
        Check {
            only: Judgment::Coverage,
            require_coverage: require_all,
            emit,
        },
    )?;
    Ok(V::Object(
        cases
            .into_iter()
            .zip(results)
            .map(|((name, _), o)| (name, o.certificate))
            .collect(),
    ))
}

fn adjacent(cuts: Set<Z>) -> Set<Z> {
    cuts.into_iter().flat_map(|x| [&x - 1, &x + 1, x]).collect()
}
fn candidates(a: &V, b: &V, left: &Model, right: &Model) -> Result<Vec<V>> {
    ensure!(
        left.kind == right.kind && a["ask"] == b["ask"] && left.vars == right.vars,
        "incompatible questions"
    );
    let mut rows = vec![];
    match left.kind {
        Kind::Logic => return logic::distinguish(a, b),
        Kind::Ratio => return ratios::candidates(a, b),
        Kind::Rational => {
            for p in [a, b] {
                rows.extend(
                    fractions::values(&p["where"])?
                        .iter()
                        .map(fractions::Fraction::pair),
                );
            }
        }
        Kind::Finite => {
            rows = cartesian(&left.axes);
            rows.extend(cartesian(&right.axes));
        }
        Kind::System => {
            for p in [a, b] {
                let line = linear::Line::eliminate(p)?;
                let interval = line.interval()?;
                let mut cuts = Set::from([Z::zero()]);
                cuts.extend(interval.lo.clone());
                cuts.extend(interval.hi.clone());
                if has(p, "claim") {
                    for form in linear::bounds(&p["claim"])? {
                        let (slope, offset) = line.restrict(&form)?;
                        if !slope.is_zero() {
                            cuts.insert(linear::constant(&offset)?.div_floor(&slope));
                        }
                    }
                }
                for k in adjacent(cuts) {
                    if interval.contains(&k) {
                        rows.push(line.point(&k)?);
                    }
                }
            }
        }
        Kind::Scalar => {
            let mut cuts = Set::from([Z::zero()]);
            for p in [a, b] {
                let e = &p["where"];
                let pieces = if unions::active(e) {
                    unions::runs(e)?
                } else {
                    vec![scalar_region(e)?.1]
                };
                for r in pieces {
                    cuts.extend(r.lo);
                    cuts.extend(r.hi);
                }
                if has(p, "bound") {
                    cuts.insert(int(&p["bound"])?);
                }
            }
            let mut xs: Vec<_> = adjacent(cuts).into_iter().collect();
            xs.sort_by_key(|x| x.abs());
            rows = xs.into_iter().map(|x| j!({"x":value(x)})).collect();
        }
    }
    Ok(rows)
}
fn observe(p: &V, m: &Model, row: &V) -> Result<V> {
    let e = &p["where"];
    if let Some(sets) = &m.sets {
        return sets.observe(p, row);
    }
    if matches!(m.kind, Kind::Rational | Kind::Ratio) {
        let x = fractions::Fraction::read(row)?;
        let hit = if m.kind == Kind::Ratio {
            ratios::solve(e)?.contains(&x)
        } else {
            fractions::values(e)?.contains(&x)
        };
        let mut result = j!({"rule":hit});
        if hit && has(p, "bound") {
            result["claim"] = j!(fractions::eval(&p["bound"])?.is_some_and(|b| x <= b));
        }
        return Ok(result);
    }
    if m.kind == Kind::Scalar {
        let x = int(&row["x"])?;
        let hit = if unions::active(e) {
            unions::runs(e)?.iter().any(|r| r.contains(&x))
        } else if e[0] == "power" {
            generate::power_hit(e, &x)?
        } else if e[0] == "quadratic" {
            (int(&e[1])? * &x * &x + int(&e[2])? * &x + int(&e[3])?).is_zero()
        } else if e[0] == "square" {
            &x * &x == int(&e[1])?
        } else {
            generate::band(e)?.contains(&x)
        };
        let mut result = j!({"rule":hit});
        if hit && has(p, "bound") {
            result["claim"] = j!(x <= int(&p["bound"])?);
        }
        return Ok(result);
    }
    if m.kind != Kind::Logic
        && m.axes.iter().any(|(x, vs)| {
            let d = &p["domains"][x];
            if let Some(range) = d.get("range") {
                return !int(&row[x]).is_ok_and(|v| {
                    int(&range[0]).is_ok_and(|lo| lo <= v) && int(&range[1]).is_ok_and(|hi| v <= hi)
                });
            }
            !vs.contains(&row[x])
        })
    {
        return Ok(j!({"scope":false}));
    }
    let mut result = j!({"scope":true,"rule":evaluate(e,row)?});
    if result["rule"] == true {
        for k in ["cost", "claim"] {
            if has(p, k) {
                result[k] = if m.kind == Kind::Logic && k == "cost" {
                    let mut sum = Z::zero();
                    for (w, (name, _)) in logic::weights(p)?.iter().zip(&m.axes) {
                        if row[name] == true {
                            sum += int(w)?;
                        }
                    }
                    value(sum)
                } else {
                    evaluate(&p[k], row)?
                };
            }
        }
    }
    Ok(result)
}

/// A successful comparison certifies a difference. Exhausting the probes
/// without a witness is inconclusive.
pub fn compare(left: &V, right: &V, emit: Option<&Path>) -> Result<V> {
    external(left)?;
    external(right)?;
    let (l, r) = (Model::new(left, false)?, Model::new(right, false)?);
    for row in candidates(left, right, &l, &r)? {
        let (x, y) = (observe(left, &l, &row)?, observe(right, &r, &row)?);
        for key in ["scope", "rule", "cost", "claim"] {
            if x[key] != y[key] {
                let mut source = replay::HEADER.to_owned();
                let mut targets = vec![];
                for (i, p) in [left, right].into_iter().enumerate() {
                    let case = verify::prepare(p, j!({"problem":p}), Judgment::Fidelity, i)?;
                    source += &case.code;
                    targets.extend(case.targets);
                }
                let a = &x[key];
                let b = &y[key];
                let point = if matches!(l.kind, Kind::Logic | Kind::Rational | Kind::Ratio) {
                    l.witness(&row)?
                } else {
                    reference::tuple(&collect(
                        sorted(&row)?.into_iter().map(|k| reference::atom(&row[k])),
                    )?)
                };
                let mut goals = vec![];
                let mut unfold = vec!["Case0.reference", "Case1.reference"];
                let mut reductions = String::new();
                if key == "cost" {
                    goals.push(format!("{} ≠ {}", reference::atom(a)?, reference::atom(b)?));
                    unfold.push("Question.costs");
                }
                if matches!(key, "claim" | "cost") {
                    unfold.push("Meaning.feasible");
                }
                if key == "claim" {
                    unfold.push("Question.asserts");
                }
                if key == "scope" || (key == "rule" && l.kind == Kind::Finite) {
                    unfold.push("Meaning.inScope");
                }
                for (i, val) in [a, b].into_iter().enumerate() {
                    let name = format!("Case{i}.reference");
                    let e = &[left, right][i]["where"];
                    if e[0] == "power" {
                        // Replace the exact predicate before evaluating the distinguishing
                        // assignment, which need not be a small base.
                        let field = if key == "claim" { "feasible" } else { "rule" };
                        reductions += &format!(
                            "have h{i} : {name}.{field} = _ := {}\n  rw [h{i}]\n  ",
                            verify::power_replay(e)?
                        );
                    }
                    if matches!(key, "claim" | "cost") {
                        goals.push(format!("{name}.feasible {point}"));
                    }
                    let field = match key {
                        "cost" => {
                            goals.push(format!(
                                "{name}.question.costs {point} {}",
                                reference::atom(val)?
                            ));
                            continue;
                        }
                        "scope" => "inScope",
                        "claim" => "question.asserts",
                        _ => {
                            if l.kind == Kind::Finite {
                                goals.push(format!("{name}.inScope {point}"));
                            }
                            "rule"
                        }
                    };
                    let sign = if val.as_bool().context("expected Boolean difference")? {
                        ""
                    } else {
                        "¬ "
                    };
                    goals.push(format!("{sign}({name}.{field} {point})"));
                }
                if !reductions.is_empty() {
                    unfold.push("Power.reduced");
                }
                // Rewrite to the verified evaluator before checking a witness.
                let mut simplify = "dsimp";
                for e in [&left["where"], &right["where"]] {
                    let design = regression::several(e).then_some("LeastSquares.exact");
                    let observed = ratios::several(e).then_some("Proportion.Problem.holds_iff");
                    let lemma = fragments::find(e).map(|f| f.exact).or(design).or(observed);
                    if let Some(exact) = lemma
                        && !unfold.contains(&exact)
                    {
                        unfold.push(exact);
                        simplify = "simp";
                    }
                }
                let decide = if matches!(l.kind, Kind::Rational | Kind::Ratio) {
                    "decide +kernel"
                } else {
                    "decide"
                };
                source += &format!(
                    "theorem difference : {} := by\n  {reductions}{simplify} only [{}] <;> {decide}\n",
                    goals.join(" ∧ "),
                    unfold.join(", ")
                );
                targets.push("difference".to_owned());
                let report = replay::check(&source, &targets)?;
                if let Some(path) = emit {
                    write_new(path, &source)?;
                }
                return Ok(
                    j!({"field":key,"assignment":row,"left":a,"right":b,"provenance":report}),
                );
            }
        }
    }
    bail!("no distinguishing assignment found")
}
