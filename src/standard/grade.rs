use super::*;

// These records are constructed only by measure, after workload validation.
pub(super) fn cells(r: &V) -> impl Iterator<Item = &str> {
    r["rows"]
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|row| row.as_array().into_iter().flatten())
        .map(|v| v.as_str().unwrap_or("unverified"))
}
pub(super) fn matched(v: &str) -> bool {
    matches!(v, "answer" | "refuted")
}
pub(super) fn qualified(r: &V) -> bool {
    let proof = r["proof"] == "verified" || (r["tier"] != "core" && r["proof"].is_null());
    let Some(rows) = r["rows"].as_array() else {
        return false;
    };
    let Some(q) = r["roles"].as_array() else {
        return false;
    };
    proof
        && !rows.is_empty()
        && !q.is_empty()
        && r["n"].as_array().is_some_and(|ns| ns.len() == rows.len())
        && rows
            .iter()
            .all(|row| row.as_array().is_some_and(|a| a.len() == q.len()))
        && cells(r).all(|v| matched(v) || r["tier"] == "probe" && matches!(v, "input" | "search"))
}
pub(super) fn maturity(records: &[&V]) -> Option<u8> {
    if records.is_empty() {
        return None;
    }
    let live = |r: &V, i: usize| r["expect"][i]["count"] != 0;
    if !records.iter().any(|r| {
        r["rows"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .any(|(i, row)| live(r, i) && row.as_array().unwrap().iter().any(|v| v == "answer"))
    }) {
        return Some(0);
    }
    let Some(core) = records.iter().find(|r| r["tier"] == "core") else {
        return Some(1);
    };
    if !qualified(core) || core["n"].as_array()?.len() < 2 {
        return Some(1);
    }
    let counts = core["expect"].as_array()?;
    if !counts.iter().any(|e| e["count"] == 0)
        || !counts.iter().any(|e| e["count"] == 1)
        || !counts.iter().any(|e| e["count"] != 0 && e["count"] != 1)
        || !["boundary", "scale"]
            .iter()
            .all(|tier| records.iter().any(|r| r["tier"] == *tier))
        || !records.iter().all(|r| qualified(r))
    {
        return Some(2);
    }
    for q in ROLES {
        let Some(col) = core["roles"].as_array()?.iter().position(|v| v == q) else {
            return Some(2);
        };
        let observed = |v: &str| {
            counts
                .iter()
                .enumerate()
                .any(|(i, _)| live(core, i) && core["rows"][i][col] == v)
        };
        if !observed("answer") || (q == "prove" && !observed("refuted")) {
            return Some(2);
        }
    }
    Some(3)
}
pub(super) fn tally(records: &[&V]) -> V {
    let mut attempts = 0;
    let (mut input, mut search, mut successes, mut mismatches, mut refutations) = (0, 0, 0, 0, 0);
    for v in records.iter().flat_map(|r| cells(r)) {
        attempts += 1;
        if v == "wrong-input" || v.starts_with("input") {
            input += 1;
        }
        if v.starts_with("search") {
            search += 1;
        }
        if matched(v) {
            successes += 1;
        }
        if v == "mismatch" {
            mismatches += 1;
        }
        if v == "refuted" {
            refutations += 1;
        }
    }
    let generated = attempts - input;
    j!({"attempts":attempts,"generated":generated,"proposed":generated-search,"certified":successes+mismatches,"matched":successes,"refutations":refutations})
}

// Require exact universal signatures. A theorem with the right name but a
// weaker statement cannot discharge a level.
pub(super) fn discharge(levels: &mut V) -> Result<V> {
    let mut source =
        String::from("import Problema\nopen Problema.Standard\nset_option autoImplicit false\n");
    let mut targets = j!({});
    let mut names = vec![];
    for (family, module, binders, reference) in [
        ("integer-bands", "Bands", "", "Bands.reference"),
        ("integer-unions", "Unions", "", "Unions.reference"),
        ("rational-values", "Rationals", "", "Rationals.reference"),
        ("rational-ratios", "Ratios", "", "Ratios.reference"),
        ("probability-events", "Events", "", "Events.reference"),
        ("probability-moments", "Moments", "", "Moments.reference"),
        (
            "statistics-estimation",
            "Estimators",
            "",
            "Estimators.reference",
        ),
        (
            "statistics-regression",
            "Regressions",
            "",
            "Regressions.reference",
        ),
        (
            "logic-entailment",
            "Booleans",
            "∀ n : Nat, ",
            "(Booleans.reference (n := n))",
        ),
        (
            "finite-sets",
            "Sets",
            "∀ s : Problema.Sets.Schema, ",
            "(Sets.reference (s := s))",
        ),
        (
            "graph-colorings",
            "Colorings",
            "∀ v k : Nat, ",
            "(Colorings.reference (v := v) (k := k))",
        ),
        (
            "finite-permutations",
            "Arrangements",
            "∀ n k : Nat, ",
            "(Arrangements.reference (n := n) (k := k))",
        ),
        (
            "graph-paths",
            "Graphs",
            "∀ s : Problema.Sets.Schema, ",
            "(Graphs.reference (s := s))",
        ),
        (
            "graph-flows",
            "Networks",
            "∀ s : Problema.Sets.Schema, ",
            "(Networks.reference (s := s))",
        ),
        (
            "statistics-inference",
            "Inferences",
            "",
            "Inferences.reference",
        ),
        ("sequence-sums", "Summations", "", "Summations.reference"),
        (
            "geometry-coordinate",
            "Coordinates",
            "",
            "Coordinates.reference",
        ),
        ("linear-matrices", "Matrices", "", "Matrices.reference"),
        (
            "polynomial-identities",
            "Polynomials",
            "",
            "Polynomials.reference",
        ),
        (
            "polynomial-identities",
            "RingPolynomials",
            "",
            "RingPolynomials.reference",
        ),
        (
            "sequence-recurrences",
            "Recurrences",
            "",
            "Recurrences.reference",
        ),
        ("combinatorics-counting", "Counts", "", "Counts.reference"),
        (
            "combinatorics-generating",
            "GeneratingFunctions",
            "",
            "GeneratingFunctions.reference",
        ),
        (
            "probability-distributions",
            "Distributions",
            "",
            "Distributions.reference",
        ),
        ("topology-spaces", "Topologies", "", "Topologies.reference"),
        (
            "linear-systems",
            "FieldSystems",
            "",
            "FieldSystems.reference",
        ),
        (
            "linear-systems",
            "ExactSystems",
            "",
            "ExactSystems.reference",
        ),
        ("linear-spaces", "Subspaces", "", "Subspaces.reference"),
        ("linear-spectra", "Spectra", "", "Spectra.reference"),
        (
            "polynomial-factors",
            "Factorizations",
            "",
            "Factorizations.reference",
        ),
        (
            "polynomial-roots",
            "PolynomialRoots",
            "",
            "PolynomialRoots.reference",
        ),
        ("combinatorics-symmetry", "Orbits", "", "Orbits.reference"),
        (
            "topology-connectedness",
            "Connectivity",
            "",
            "Connectivity.reference",
        ),
        (
            "topology-equivalence",
            "Homeomorphisms",
            "",
            "Homeomorphisms.reference",
        ),
        (
            "logic-quantifiers",
            "FirstOrder",
            "",
            "FirstOrder.reference",
        ),
        ("geometry-solid", "Solids", "", "Solids.reference"),
        ("integer-regions", "Regions", "", "Regions.reference"),
        (
            "integer-quantifiers",
            "Projections",
            "",
            "Projections.reference",
        ),
        (
            "integer-divisibility",
            "Divisibility",
            "",
            "Divisibility.reference",
        ),
        (
            "integer-nonlinear-systems",
            "NonlinearSystems",
            "",
            "NonlinearSystems.reference",
        ),
        ("rational-equations", "Equations", "", "Equations.reference"),
        (
            "polynomial-systems",
            "PolySystems",
            "",
            "PolySystems.reference",
        ),
        ("geometry-plane", "Planes", "", "Planes.reference"),
        ("real-algebraic", "Radicals", "", "Radicals.reference"),
        (
            "real-inequalities",
            "SignCharts",
            "",
            "SignCharts.reference",
        ),
        (
            "real-absolute",
            "PiecewiseFunctions",
            "",
            "PiecewiseFunctions.reference",
        ),
        (
            "trigonometry-triangles",
            "Triangles",
            "",
            "Triangles.reference",
        ),
        (
            "trigonometry-identities",
            "TrigIdentities",
            "",
            "TrigIdentities.reference",
        ),
        (
            "trigonometry-equations",
            "Rotations",
            "",
            "Rotations.reference",
        ),
        (
            "calculus-limits",
            "FunctionLimits",
            "",
            "FunctionLimits.reference",
        ),
        (
            "calculus-derivatives",
            "Derivatives",
            "",
            "Derivatives.reference",
        ),
        ("calculus-integrals", "Integrals", "", "Integrals.reference"),
        (
            "sequence-convergence",
            "ConvergentSeries",
            "",
            "ConvergentSeries.reference",
        ),
        ("groups", "Groups", "", "Groups.reference"),
        ("rings", "Rings", "", "Rings.reference"),
        ("fields", "Fields", "", "Fields.reference"),
        ("ode", "ODEs", "", "ODEs.reference"),
        ("ode", "Evolutions", "", "Evolutions.reference"),
        ("pde", "PDEs", "", "PDEs.reference"),
        ("pde", "Evolutions", "", "Evolutions.reference"),
        (
            "analysis-continuity",
            "Continuity",
            "",
            "Continuity.reference",
        ),
        (
            "analysis-compactness",
            "Compactness",
            "",
            "Compactness.reference",
        ),
        ("analysis-measure", "Measures", "", "Measures.reference"),
        (
            "logic-induction",
            "InductiveRules",
            "",
            "InductiveRules.reference",
        ),
        (
            "logic-conjectures",
            "Conjectures",
            "",
            "Conjectures.reference",
        ),
        ("integer-squares", "Squares", "", "Squares.reference"),
        ("integer-powers", "Powers", "", "Powers.reference"),
        (
            "integer-quadratics",
            "Quadratics",
            "",
            "Quadratics.reference",
        ),
        (
            "finite-products",
            "Products",
            "∀ X : Type, ",
            "(Products.reference (X := X))",
        ),
        (
            "integer-lines",
            "Lines",
            "∀ n m : Nat, ",
            "(Lines.reference (n := n) (m := m))",
        ),
    ] {
        // A target can have several proofs, and a proof several targets.
        let mut proofs = targets[family].as_array().cloned().unwrap_or_default();
        for obligation in ["Complete", "Composable"] {
            let field = obligation.to_lowercase();
            let name = format!("Register.{module}.{field}");
            proofs.push(j!(name));
            if !names.contains(&name) {
                source += &format!(
                    "theorem {name} : {binders}{obligation} {reference} {module}.run := Problema.Standard.{module}.{field}\n"
                );
                names.push(name);
            }
        }
        targets[family] = j!(proofs);
    }
    let receipt = replay::check(&source, &names)?;
    fields(
        &receipt["axioms"],
        &names.iter().map(String::as_str).collect::<Vec<_>>(),
    )?;
    for f in obj(&targets)?.keys() {
        if levels[f] == 3 {
            levels[f] = j!(5);
        }
    }
    Ok(j!({"targets":targets,"axioms":receipt["axioms"],"lean":receipt["lean"]}))
}
