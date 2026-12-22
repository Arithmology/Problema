use super::*;
use std::cmp::Ordering;

// None stands for an infinite count. Comparisons are mathematical, with
// infinity ordered after every finite count.
type Signal = Option<Z>;
fn compare(a: &Signal, b: &Signal) -> Ordering {
    match (a, b) {
        (Some(x), Some(y)) => x.cmp(y),
        _ => a.is_none().cmp(&b.is_none()),
    }
}

fn observe(mode: &str, case: &verify::Case, i: usize) -> Result<(Signal, String)> {
    let b = &case.bundle;
    let c = format!("Case{i}");
    let target = format!("{c}.reference.problem.coherent");
    Ok(match mode {
        "coherence" => {
            let yes = !has(b, "refutation");
            let h = if yes {
                format!("iff_of_true (by rw [{c}.faithful.transfer]; exact {c}.coherent) rfl")
            } else {
                format!(
                    "iff_of_false (by rw [{c}.faithful.transfer]; exact {c}.refuted) (by decide)"
                )
            };
            (Some(Z::from(yes)), format!("bit ({target}) {yes} ({h})"))
        }
        "coverage" => {
            let yes = b["coverage"]["status"] == "inhabited";
            (
                Some(Z::from(yes)),
                format!("inhabited (p:={c}.reference.feasible) {c}.coverage"),
            )
        }
        "count" => {
            ensure!(
                b["problem"]["ask"] == "count",
                "count observation requires count questions"
            );
            let n = &b["answer"];
            let val = if n == "infinite" { None } else { Some(int(n)?) };
            let term = verify::common_answer("count", n)?;
            (
                val,
                format!(
                    "cardinal {c}.reference.feasible {term} (by change {c}.reference.problem.valid {term}; rw [{c}.faithful.transfer]; exact {c}.correct)"
                ),
            )
        }
        _ => bail!("unknown observation"),
    })
}

pub(super) fn generate(input: &V) -> Result<Design> {
    fields(input, &["family", "vary", "observe", "pairs", "outcome"])?;
    let f = &input["family"];
    let mode = string(&input["observe"])?;
    let axis = string(&input["vary"])?;
    let adjacent = match string(&input["pairs"])? {
        "adjacent" => true,
        "all" => false,
        _ => bail!("unknown pair selection"),
    };
    let q = string(&input["outcome"])?;
    ensure!(
        matches!(q, "same" | "different" | "increase" | "decrease" | "any"),
        "unknown outcome"
    );
    let mut dims = vec![];
    let mut index = None;
    let mut size = 0;
    for (name, vs) in obj(&f["parameters"])? {
        let vs = array(vs)?;
        if name == axis {
            index = Some(dims.len());
            ensure!(vs.len() >= 2, "need a varying parameter");
        }
        let axis_values = collect(vs.iter().map(small))?;
        ensure!(
            axis_values.iter().collect::<Set<_>>().len() == vs.len(),
            "duplicate parameter value"
        );
        dims.push(vs.len());
    }
    let i_axis = index.context("missing varying parameter")?;
    dims.push(array(&f["questions"])?.len());
    ensure!(
        dims.len() <= 9
            && !dims.contains(&0)
            && dims
                .iter()
                .try_fold(1usize, |v, d| v.checked_mul(*d))
                .is_some_and(|n| n <= limits::BATCH),
        "relational grid exceeds 32 cases"
    );
    let tail = dims[i_axis + 1..].iter().product();
    let width = dims[i_axis];
    // Preserve the symbolic verification of supplied reformulations.
    let symbolic = if has(f, "steps") {
        Some(family::prove(f, None, None)?)
    } else {
        None
    };
    let mut d = Design {
        answer: V::Null,
        source: replay::HEADER.into(),
        targets: vec![],
    };
    let mut signals = vec![];
    let mut obs = vec![];
    let cases = family::grid(f, |problem, m| {
        size += m.volume;
        ensure!(
            size <= limits::STATES,
            "combined grid work exceeds one verification batch"
        );
        let p = generate::candidate(&problem, &m)?;
        let case = verify::prepare_model(&problem, m, p, Judgment::All, signals.len())?;
        let (val, proof) = observe(mode, &case, signals.len())?;
        signals.push(val);
        obs.push(proof);
        ensure!(
            d.source.len() + case.code.len() <= limits::BYTES,
            "grid proof exceeds budget"
        );
        d.source += &case.code;
        d.targets.extend(case.targets);
        Ok(case.bundle)
    })?;
    let (mut pairs, mut changes, mut same) = (vec![], vec![], vec![]);
    for (i, x) in signals.iter().enumerate() {
        for (j, y) in signals.iter().enumerate().skip(i + 1) {
            if !limits::peers(i, j, width, tail) {
                continue;
            }
            let edge = (i, j);
            let ord = compare(x, y);
            if ord.is_eq() {
                same.push(edge);
            } else if j == i + tail {
                changes.push(edge);
            }
            if (!adjacent || j == i + tail)
                && match q {
                    "same" => ord.is_eq(),
                    "different" => ord.is_ne(),
                    "increase" => ord.is_lt(),
                    "decrease" => ord.is_gt(),
                    _ => true,
                }
            {
                pairs.push(edge);
            }
        }
    }
    let values: Vec<_> = signals
        .iter()
        .map(|n| n.as_ref().map(value).unwrap_or(j!("infinite")))
        .collect();
    d.answer =
        j!({"cases":cases,"values":values,"pairs":pairs,"boundaries":changes,"transfer":same});
    if let Some(s) = symbolic {
        d.answer["symbolic"] = s;
    }
    let lean_values = signals
        .iter()
        .map(|n| {
            n.as_ref()
                .map_or_else(|| "none".into(), |x| format!("some {x}"))
        })
        .collect::<Vec<_>>()
        .join(",");
    let body = format!(
        r#"open Problema.Relation
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def observations : List Observation := [{}]
def rows := table {dims:?} {i_axis} observations
theorem complete : (grid {dims:?}).length = observations.length ∧ rows.map (fun x => x.obs.value) = [{lean_values}] := by decide +kernel
def selected : List Edge := {pairs:?}
def changes : List Edge := {changes:?}
def transfers : List Edge := {same:?}
def question := Relation.compiled rows {adjacent} .{q}
theorem faithful : Faithful (Relation.reference rows {adjacent} .{q}) question question.problem := Relation.faithful ..
theorem released : Released (Relation.reference rows {adjacent} .{q}) question question.problem (· ∈ selected) :=
  Relation.release _ _ _ _ (by decide +kernel)
theorem coherent : question.problem.coherent := released.coherence
theorem correct : question.problem.valid (· ∈ selected) := released.validity
theorem boundaries : Released (Relation.reference rows true .different) (Relation.compiled rows true .different)
    (Relation.compiled rows true .different).problem (· ∈ changes) :=
  Relation.release _ _ _ _ (by decide +kernel)
theorem transfer (e : Edge) : e ∈ transfers ↔ ∃ x ∈ rows, ∃ y ∈ rows,
    controls false x y ∧ (x.id,y.id)=e ∧ ∀ a, x.obs.holds a ↔ y.obs.holds a := by
  rw [show transfers=edges rows false .same by decide +kernel]
  exact transferable e"#,
        obs.join(",\n")
    );
    Ok(d.finish(
        &body,
        &[
            "complete",
            "faithful",
            "coherent",
            "correct",
            "released",
            "boundaries",
            "transfer",
        ],
    ))
}
