use super::*;

pub(super) fn finite(p: &V, b: &V, m: &Model, only: Judgment) -> Result<Proofs> {
    let q = string(&p["ask"])?;
    let q = if q == "prove-le" { "prove" } else { q };
    // Rat operations are irreducible during tactic elaboration. Ask Lean's
    // kernel to reduce concrete equalities. Nanoda rechecks the exported terms.
    let (dec, eq) = if m.kind == Kind::Rational {
        ("(by decide +kernel)", "(by decide +kernel)")
    } else {
        ("(by decide)", "rfl")
    };
    let w = |x: &V| m.witness(x);
    let many = |x: &V, y: &V| -> Result<String> {
        Ok(format!(
            "solutions.many {} {} {dec} {dec} {dec}",
            w(x)?,
            w(y)?
        ))
    };
    let optimal =
        |x: &V| -> Result<String> { Ok(format!("solutions.optimal cost {} {dec} {dec}", w(x)?)) };
    let mut proofs = Proofs::default();
    if let Some(reason) = b.get("refutation") {
        proofs.coherence = match (q, op(reason)?) {
            ("one", ("empty", [])) => format!("solutions.empty {eq}"),
            ("unique", ("empty", [])) => format!("fun ⟨x, hx, _⟩ => solutions.empty {eq} ⟨x, hx⟩"),
            ("min" | "max", ("empty", [])) => format!("solutions.no_optimum cost {eq}"),
            ("unique", ("two", [x, y])) => format!("solutions.nonunique ({})", many(x, y)?),
            ("prove", ("counterexample", [x])) => {
                format!("solutions.counter claim {} {dec} {eq}", w(x)?)
            }
            _ => bail!("invalid finite refutation"),
        };
        return Ok(proofs);
    }
    if only != Validity {
        proofs.coherence = match (q, op(&b["coherence"])?) {
            ("count" | "all" | "classify", ("total", [])) => "True.intro".into(),
            ("one", ("exists", [x])) => format!("solutions.exists_of_mem {} {dec}", w(x)?),
            ("unique", ("unique", [])) => format!("solutions.unique_iff.mpr {eq}"),
            ("min" | "max", ("optimum", [x])) => format!("⟨{}, {}⟩", w(x)?, optimal(x)?),
            ("prove", ("universal", [])) => format!("solutions.universal claim {eq}"),
            _ => bail!("invalid finite coherence rule"),
        };
    }
    if only == Coherence {
        return Ok(proofs);
    }
    let a = &b["answer"];
    if q == "all" {
        let xs = array(a)?;
        let blocks = b["validity"] == j!(["blocks", limits::LIST]);
        ensure!(
            xs.len() <= if blocks { limits::STATES } else { limits::LIST },
            "too many answers"
        );
        // Canonicalize sets in the order of the declared axes, retaining
        // out-of-domain entries so that incorrect supersets cannot pass.
        let mut rows = Set::new();
        let fractions = if m.kind == Kind::Rational {
            Some(m.rational.as_ref().unwrap().values()?)
        } else {
            None
        };
        for row in xs {
            let witness = w(row)?;
            let ranks: Vec<_> = if let Some(qs) = &fractions {
                let x = fractions::Fraction::read(row)?;
                vec![qs.iter().position(|q| q == &x).unwrap_or(qs.len())]
            } else {
                m.axes
                    .iter()
                    .map(|(k, axis)| axis.iter().position(|v| v == &row[k]).unwrap_or(axis.len()))
                    .collect()
            };
            rows.insert((ranks, witness));
        }
        let entries: Vec<_> = rows.into_iter().map(|(_, x)| x).collect();
        let ys = if blocks {
            ensure!(
                entries.len() == xs.len(),
                "duplicate row in blocked listing"
            );
            let parts = entries
                .chunks(limits::LIST)
                .map(|cs| format!("[{}]", cs.join(", ")))
                .collect::<Vec<_>>();
            format!("([{}].flatten)", parts.join(", "))
        } else {
            format!("[{}]", entries.join(", "))
        };
        proofs.answer = format!("(fun x => x ∈ {ys})");
        proofs.validity = if let Some(x) = b.get("counterexample") {
            format!("solutions.incorrect {ys} {} {dec}", w(x)?)
        } else {
            ensure!(
                blocks || b["validity"] == j!(["extensional"]),
                "expected extensional proof"
            );
            format!("solutions.all {ys} {eq}")
        };
        return Ok(proofs);
    }
    ensure!(
        !has(b, "counterexample"),
        "only set comparisons take a counterexample"
    );
    (proofs.answer, proofs.validity) = match (q, op(&b["validity"])?) {
        ("one" | "unique", ("member", [])) => (w(a)?, format!("solutions.member {} {dec}", w(a)?)),
        ("min" | "max", ("optimal", [])) => (w(a)?, optimal(a)?),
        ("count", ("count", [])) => {
            let n = a.as_u64().context("expected finite count")?;
            ensure!(n <= limits::STATES as u64, "count exceeds limit");
            (
                format!("(some {n} : Option Nat)"),
                format!("solutions.count {n} {eq}"),
            )
        }
        ("prove", ("universal", [])) if a == true => {
            ("()".into(), format!("solutions.universal claim {eq}"))
        }
        ("classify", ("empty", [])) if a == "empty" => {
            ("Ask.Shape.empty".into(), format!("solutions.empty {eq}"))
        }
        ("classify", ("unique", [])) if a == "singleton" => (
            "Ask.Shape.singleton".into(),
            format!("solutions.unique_iff.mpr {eq}"),
        ),
        ("classify", ("two", [x, y])) if a == "boundedMany" => {
            ("Ask.Shape.boundedMany".into(), many(x, y)?)
        }
        _ => bail!("invalid finite validity rule"),
    };
    Ok(proofs)
}

pub(super) fn system(p: &V, b: &V, m: &mut Model, only: Judgment) -> Result<Proofs> {
    let q = string(&p["ask"])?;
    let total = matches!(q, "all" | "count" | "classify");
    let direct = only == Validity && matches!(q, "one" | "unique") || only == Coherence && total;
    if !direct || has(b, "refutation") {
        let response = systems::decision(p, m)?;
        m.defs += &format!("def result : Decision {} := {response}\n", m.stmt);
    }
    let mut proofs = Proofs::default();
    if let Some(code) = b.get("refutation") {
        ensure!(*code == j!(["reduce"]), "invalid system refutation");
        proofs.coherence = "result.no rfl".into();
        return Ok(proofs);
    }
    if only != Validity {
        ensure!(b["coherence"] == j!(["reduce"]), "expected reduction proof");
    }
    proofs.coherence = if total {
        "True.intro"
    } else {
        "result.coherent rfl"
    }
    .into();
    if only == Coherence {
        return Ok(proofs);
    }
    ensure!(!has(b, "counterexample"), "unexpected counterexample");
    let a = &b["answer"];
    (proofs.answer, proofs.validity) = match (q, op(&b["validity"])?) {
        ("one" | "unique", ("member", [])) => (
            m.witness(a)?,
            "by change feasible _; unfold feasible; decide".into(),
        ),
        ("min" | "max", ("optimal", [opt])) => {
            let w = m.witness(a)?;
            let v = format!(
                "result.tied {} {w} rfl (by unfold feasible; decide) rfl",
                m.witness(opt)?
            );
            (w, v)
        }
        ("all", ("image", [])) => systems::image(m, a)?,
        ("count" | "classify" | "prove", ("reduce", [])) => {
            let ans = common_answer(q, a)?;
            let v = format!("(result.yes {ans} rfl).validity");
            (ans, v)
        }
        _ => bail!("invalid system proof"),
    };
    Ok(proofs)
}
