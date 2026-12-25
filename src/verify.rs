//! Construct all Lean goals from a validated public input and a closed proof grammar.
use super::*;
use model::{Kind, Model};
mod named;
mod scalar;
pub(crate) use scalar::power_replay;

/// Only `All` checks the complete release contract. `Coverage` includes fidelity.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Judgment {
    #[default]
    All,
    Fidelity,
    Coverage,
    Coherence,
    Validity,
}
use Judgment::*;
impl std::str::FromStr for Judgment {
    type Err = anyhow::Error;
    fn from_str(s: &str) -> Result<Self> {
        Ok(match s {
            "all" | "both" => All,
            "fidelity" => Fidelity,
            "coverage" => Coverage,
            "coherence" => Coherence,
            "validity" => Validity,
            _ => bail!("unknown verification mode"),
        })
    }
}
/// Verification options. An emission path must be new. Strict coverage requires
/// a witness and is available with `All` or `Coverage`.
#[derive(Default, Clone, Copy)]
pub struct Check<'a> {
    pub only: Judgment,
    pub require_coverage: bool,
    pub emit: Option<&'a Path>,
}
/// A completed verification. A success may certify a refutation. Only the
/// judgments listed in `certificate["provenance"]["axioms"]` were checked.
#[derive(Debug)]
pub struct Outcome {
    pub certificate: V,
    pub status: String,
}
impl Outcome {
    pub fn refuted(&self) -> bool {
        self.status.contains("REFUTED")
    }
}

#[derive(Default)]
pub(crate) struct Proofs {
    pub(crate) coherence: String,
    pub(crate) answer: String,
    pub(crate) validity: String,
}
pub(crate) fn common_answer(q: &str, a: &V) -> Result<String> {
    Ok(match q {
        "classify"
            if matches!(
                a.as_str(),
                Some("empty" | "singleton" | "boundedMany" | "unbounded")
            ) =>
        {
            format!("Ask.Shape.{}", string(a)?)
        }
        "count" if a == "infinite" => "(none : Option Nat)".into(),
        "count" => {
            let n = int(a)?;
            ensure!(!n.is_negative() && n.bits() <= 512, "invalid count");
            format!("(some {n} : Option Nat)")
        }
        "prove" | "prove-le" if a == true => "()".into(),
        _ => bail!("wrong answer type"),
    })
}
fn coverage(p: &V, m: &Model, obs: &V) -> Result<(String, String)> {
    match string(&obs["status"])? {
        "inhabited" => {
            fields(obs, &["status", "witness"])?;
            let w = m.witness(&obs["witness"])?;
            if m.kind == Kind::Scalar && p["where"][0] == "power" {
                return Ok((
                    format!("Coverage reference.feasible (some {w})"),
                    scalar::power_member(&p["where"], &w)?,
                ));
            }
            if m.kind == Kind::Ratio {
                return Ok((
                    format!("Coverage reference.feasible (some {w})"),
                    ratios::member(&p["where"], &w),
                ));
            }
            if m.kind == Kind::Rational {
                return Ok((
                    format!("Coverage reference.feasible (some {w})"),
                    format!(
                        "by rw [faithful.agree]; exact solutions.member {w} (by decide +kernel)"
                    ),
                ));
            }
            if m.kind == Kind::Logic {
                return Ok((
                    format!("Coverage reference.feasible (some {w})"),
                    "rfl".into(),
                ));
            }
            Ok((
                format!("Coverage reference.feasible (some {w})"),
                "by dsimp only [Coverage, Meaning.feasible, reference] <;> decide".into(),
            ))
        }
        "empty" => {
            fields(obs, &["status"])?;
            Ok((
                "Coverage reference.feasible none".into(),
                match m.kind {
                    Kind::Logic => "by rw [faithful.agree]; exact Logic.empty tally".into(),
                    Kind::System => "(changeOfVars.one region.choose).no rfl".into(),
                    Kind::Finite => "solutions.empty rfl".into(),
                    Kind::Ratio=>"by change ¬ ∃ x, expr.holds x; rw [expr.exact]; exact region.choose.no (by decide +kernel)".into(),
                    Kind::Rational => {
                        "by rw [faithful.agree]; exact solutions.empty (by decide +kernel)".into()
                    }
                    Kind::Scalar => scalar::empty(&p["where"])?,
                },
            ))
        }
        _ => bail!("invalid coverage"),
    }
}
pub(crate) fn fidelity_proof(m: &Model, p: &V) -> &'static str {
    if let Some(f) = fragments::find(&p["where"])
        && m.kind == Kind::Rational
    {
        f.fidelity
    } else if regression::several(&p["where"]) && m.kind == Kind::Rational {
        "by simp only [reference, LeastSquares.exact]; exact ⟨rfl, rfl, rfl, rfl⟩"
    } else if p["where"][0] == "regression" && m.kind == Kind::Rational {
        "by simp only [reference, Regression.exact]; exact ⟨rfl, rfl, rfl, rfl⟩"
    } else if p["where"][0] == "moments" && m.kind == Kind::Rational {
        "by simp only [reference, Moment.exact]; exact ⟨rfl, rfl, rfl, rfl⟩"
    } else if p["where"][0] == "probabilities" && m.kind == Kind::Rational {
        "by simp only [reference, Probability.exact]; exact ⟨rfl, rfl, rfl, rfl⟩"
    } else if m.sets.is_some() {
        "⟨rfl, by set_rfl, by set_rfl, rfl⟩"
    } else {
        "⟨rfl, rfl, rfl, rfl⟩"
    }
}
pub(crate) struct Case {
    pub code: String,
    pub targets: Vec<String>,
    pub status: String,
    pub bundle: V,
}

pub(crate) fn prepare(p: &V, b: V, only: Judgment, i: usize) -> Result<Case> {
    external(p)?;
    prepare_model(p, Model::new(p, false)?, b, only, i)
}

// The model is compiled from p before search and only borrowed by the proposer.
pub(crate) fn prepare_model(
    p: &V,
    mut m: Model,
    mut b: V,
    only: Judgment,
    i: usize,
) -> Result<Case> {
    external(&b)?;
    if let Some(f) = fragments::find(&p["where"]) {
        m.defs.insert_str(0, f.options);
    }
    let negative = has(&b, "refutation");
    let counter = has(&b, "counterexample");
    let standalone = matches!(only, Fidelity | Coverage)
        && obj(&b)?.keys().all(|k| {
            matches!(
                k.as_str(),
                "problem" | "fidelity" | "provenance" | "coverage"
            )
        });
    let mut keys = vec!["problem"];
    if !standalone {
        if negative {
            ensure!(only != Validity, "no solution in a refutation");
            keys.push("refutation");
        } else {
            keys.extend([
                "coherence",
                "answer",
                if counter {
                    "counterexample"
                } else {
                    "validity"
                },
            ]);
        }
        if m.kind == Kind::Scalar {
            keys.push("normal");
        }
    }
    for k in ["fidelity", "provenance", "coverage"] {
        if has(&b, k) {
            keys.push(k);
        }
    }
    fields(&b, &keys)?;
    ensure!(
        &b["problem"] == p,
        "certificate bound to a different problem"
    );
    if has(&b, "fidelity") {
        string(&b["fidelity"])?;
    }
    if matches!(only, All | Coverage) && !has(&b, "coverage") {
        b["coverage"] = generate::support(p, &m)?;
    }
    let arithmetic = if only == Fidelity {
        None
    } else {
        arithmetic::plan(p, &m)?
    };
    let checked = arithmetic.is_some() && (only != Coverage || b["coverage"]["status"] == "empty");
    let proofs = if let Some(plan) = arithmetic {
        let a = common_answer("count", &plan.answer)?;
        if checked {
            m.defs += &format!(
                "theorem counted : (Ask.count feasible).valid {a} := {}\n",
                plan.proof
            );
        }
        let mut ps = Proofs::default();
        if only != Coverage {
            ensure!(!negative && !counter, "invalid count certificate");
            if only != Validity {
                ensure!(
                    b["coherence"] == j!(["total"]),
                    "invalid arithmetic coherence"
                );
                ps.coherence = "True.intro".into();
            }
            if only != Coherence {
                ensure!(b["validity"] == plan.rule, "invalid arithmetic reduction");
                ps.answer = common_answer("count", &b["answer"])?;
                ps.validity = "counted".into();
            }
        }
        ps
    } else {
        match (only, m.kind) {
            (Fidelity, _) => Proofs::default(),
            (_, Kind::Logic) => logic::proofs(p, &b, &mut m, only)?,
            (Coverage, kind) => {
                if kind == Kind::System && b["coverage"]["status"] == "empty" {
                    systems::reduce(p, &mut m)?;
                }
                Proofs::default()
            }
            (_, Kind::Scalar) => scalar::proofs(p, &b, only)?,
            (_, Kind::Ratio) => ratios::proofs(p, &b, only)?,
            (_, Kind::Finite | Kind::Rational) => named::finite(p, &b, &m, only)?,
            (_, Kind::System) => named::system(p, &b, &mut m, only)?,
        }
    };
    let stmt = &m.stmt;
    let prefix = format!("Case{i}");
    let mut targets = vec![];
    if checked
        || (!matches!(only, Fidelity | Coverage)
            && m.kind == Kind::Logic
            && b.get("refutation").unwrap_or(&b["validity"])[0] == "reformulate")
    {
        targets.push(format!("{prefix}.counted"));
    }
    let mut proofs_code = vec![];
    let mut stated: Option<String> = None;
    let mut unread = false;
    let mut add = |name: &str, goal: String, proof: &str| {
        targets.push(format!("{prefix}.{name}"));
        proofs_code.push(format!("theorem {name} : {goal} := {proof}\n"));
    };
    if matches!(only, Fidelity | Coverage | All) {
        if !has(&b, "fidelity") {
            b["fidelity"] = j!(language::wording(p)?);
        }
        // Decode independently. Equality with the validated public input
        // makes a second compilation of this same question redundant.
        let reading = language::decode_checked(string(&b["fidelity"])?, false, Some(p))?;
        m.defs += &reference::meaning(&reading)?;
        add(
            "faithful",
            format!("Faithful reference compiled {stmt}"),
            fidelity_proof(&m, p),
        );
        // Lean reads the very texts shown to the reader: the problem as
        // compact JSON and the statement in the certificate.
        if let Some(topic) = reference::topic(p) {
            let goal = format!(
                "Stated Topic.{topic} {} {} reference",
                reference::literal(&p.to_string()),
                reference::literal(string(&b["fidelity"])?)
            );
            add("stated", goal.clone(), "by stated");
            stated = Some(goal);
        } else {
            unread = true;
        }
    }
    let mut support = String::new();
    let mut label = String::new();
    if matches!(only, Coverage | All) {
        let (goal, mut cert) = coverage(p, &m, &b["coverage"])?;
        if checked && b["coverage"]["status"] == "empty" {
            cert = "by rw [faithful.agree]; exact Arithmetic.zero counted".into();
        }
        support = goal;
        add("coverage", support.clone(), &cert);
        label = string(&b["coverage"]["status"])?.to_owned();
        if label == "empty" && matches!(p["ask"].as_str(), Some("prove" | "prove-le")) {
            label += " (vacuous)";
        }
    }
    let mut status = if only == Coverage {
        format!("VERIFIED fidelity / VERIFIED coverage {label}")
    } else if only == Fidelity {
        "VERIFIED fidelity".into()
    } else if negative {
        add("refuted", format!("¬ {stmt}.coherent"), &proofs.coherence);
        if let Some(s) = &stated {
            add(
                "refused",
                format!("{s} ∧ Faithful reference compiled {stmt} ∧ ¬ {stmt}.coherent"),
                "⟨stated, faithful, refuted⟩",
            );
        }
        "REFUTED coherence".into()
    } else {
        let a = &proofs.answer;
        if only != Validity {
            add("coherent", format!("{stmt}.coherent"), &proofs.coherence);
        }
        if only != Coherence {
            if counter {
                add("incorrect", format!("¬ {stmt}.valid {a}"), &proofs.validity);
                if let Some(s) = &stated {
                    add(
                        "rebutted",
                        format!("{s} ∧ Faithful reference compiled {stmt} ∧ ¬ {stmt}.valid {a}"),
                        "⟨stated, faithful, incorrect⟩",
                    );
                }
            } else {
                add("correct", format!("{stmt}.valid {a}"), &proofs.validity);
            }
        }
        if only == All && !counter {
            let released = format!("Released reference compiled {stmt} {a} ∧ {support}");
            match &stated {
                Some(s) => add(
                    "released",
                    format!("{s} ∧ {released}"),
                    "⟨stated, ⟨faithful, coherent, correct⟩, coverage⟩",
                ),
                None => add(
                    "released",
                    released,
                    "⟨⟨faithful, coherent, correct⟩, coverage⟩",
                ),
            }
        }
        match (only, counter) {
            (Coherence, _) => "VERIFIED coherence",
            (Validity, true) => "REFUTED validity",
            (Validity, false) => "VERIFIED validity",
            (_, true) => "VERIFIED coherence / REFUTED validity",
            _ => "VERIFIED coherence + validity",
        }
        .into()
    };
    if only == All {
        status = format!("VERIFIED fidelity / VERIFIED coverage {label} / {status}");
    }
    if unread {
        status += " / UNPROVED wording: Lean has no reading for this family";
    }
    let code = format!(
        "namespace {prefix}\n{}{}\nend {prefix}\n",
        m.defs,
        proofs_code.join("\n")
    );
    Ok(Case {
        code,
        targets,
        status,
        bundle: b,
    })
}

pub(crate) fn batch(pairs: Vec<(V, V)>, options: Check<'_>) -> Result<Vec<Outcome>> {
    let mut cases = collect(
        pairs
            .into_iter()
            .enumerate()
            .map(|(i, (p, b))| prepare(&p, b, options.only, i)),
    )?;
    release(&mut cases, options)
}

pub(crate) fn release(cases: &mut [Case], options: Check<'_>) -> Result<Vec<Outcome>> {
    ensure!(
        !options.require_coverage || matches!(options.only, All | Coverage),
        "coverage check required"
    );
    let mut source = replay::HEADER.to_owned();
    let mut names = vec![];
    for case in cases.iter() {
        source += &case.code;
        names.extend_from_slice(&case.targets);
    }
    let report = replay::check(&source, &names)?;
    for case in cases.iter_mut() {
        let b = &mut case.bundle;
        let mut deps = j!({});
        for name in &case.targets {
            deps[name.rsplit('.').next().unwrap()] = report["axioms"][name].clone();
        }
        let actual = j!({"lean":report["lean"],"axioms":deps});
        if let Some(claimed) = b.get("provenance") {
            fields(claimed, &["lean", "axioms"])?;
            let mut claimed = claimed.clone();
            if options.only != All {
                claimed["axioms"]
                    .as_object_mut()
                    .context("invalid provenance")?
                    .retain(|k, _| has(&deps, k));
            }
            ensure!(
                claimed == actual,
                "provenance does not match the checked proof"
            );
        }
        ensure!(
            !options.require_coverage || b["coverage"]["status"] == "inhabited",
            "coverage required but no feasible assignment exists"
        );
        b["provenance"] = actual;
        ensure!(
            serde_json::to_vec(&b)?.len() <= limits::BYTES,
            "certificate too large"
        );
    }
    replay::emit(options.emit, source, &names)?;
    // Keep the prepared cases intact on failure for isolated replay.
    Ok(cases
        .iter_mut()
        .map(|case| Outcome {
            certificate: case.bundle.take(),
            status: std::mem::take(&mut case.status),
        })
        .collect())
}

/// Check an untrusted submission against an independently supplied problem.
/// Missing evidence, a failed proof or a tool failure returns an error.
pub fn verify(p: &V, bundle: &V, options: Check<'_>) -> Result<Outcome> {
    let case = prepare(p, bundle.clone(), options.only, 0)?;
    Ok(release(&mut [case], options)?.remove(0))
}
/// Search for an answer or refutation and check the full release contract.
/// Set `require_coverage` to reject even certified empty solution spaces.
pub fn generate(p: &V, require_coverage: bool) -> Result<Outcome> {
    external(p)?;
    let m = Model::new(p, false)?;
    let proposal = generate::candidate(p, &m)?;
    let case = prepare_model(p, m, proposal, All, 0)?;
    Ok(release(
        &mut [case],
        Check {
            require_coverage,
            ..Check::default()
        },
    )?
    .remove(0))
}
