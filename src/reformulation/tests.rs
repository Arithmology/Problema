use super::*;

// Small independent oracles. No use of the planner's arithmetic or Lean's
// recurrences. Include loops, the empty graph and unmatched rows.
fn acyclic(n: usize, bits: usize) -> bool {
    let edge = |i: usize, j: usize| bits & (1 << (i * n + j)) != 0;
    let mut remaining = (0..n).collect::<Vec<_>>();
    while !remaining.is_empty() {
        let Some(i) = remaining
            .iter()
            .position(|&x| remaining.iter().all(|&y| !edge(y, x)))
        else {
            return false;
        };
        remaining.remove(i);
    }
    true
}

fn proposed(f: V) -> Result<V> {
    let p = design(&f)?;
    let b = generate::propose(&p)?;
    Ok(b["answer"].clone())
}

#[test]
fn arithmetic_agrees_with_exhaustion() -> Result<()> {
    for n in 0..=4 {
        let count = (0..1 << (n * n)).filter(|&b| acyclic(n, b)).count();
        assert_eq!(proposed(j!(["acyclic", n]))?, count);
        for m in 0..=3 {
            let count = (0..1usize << (m * n))
                .filter(|&b| {
                    let set = |i: usize, j: usize| b & (1 << (i * n + j)) != 0;
                    (0..m).all(|i| (0..n).filter(|&j| set(i, j)).count() <= 1)
                        && (0..n).all(|j| (0..m).filter(|&i| set(i, j)).count() <= 1)
                })
                .count();
            assert_eq!(proposed(j!(["matching", m, n]))?, count);
        }
    }
    for n in 0..=6 {
        let mut counts = Map::new();
        for mut word in 0..3usize.pow(n) {
            let mut qs = [0; 3];
            for _ in 0..n {
                qs[word % 3] += 1;
                word /= 3;
            }
            *counts.entry(qs).or_insert(0usize) += 1;
        }
        for (qs, count) in counts {
            assert_eq!(proposed(j!(["interleave", qs]))?, count);
            if qs[2] == 0 {
                assert_eq!(proposed(j!(["choose", n, qs[0]]))?, count);
            }
        }
    }
    Ok(())
}

#[test]
fn invert_and_recover_design() -> Result<()> {
    let f = read("examples/reformulation/product.json")?;
    let b = synthesize(&f)?.certificate;
    assert_eq!(b["answer"], 193209764932800u64);
    assert_eq!(b["validity"][1]["formula"], f);
    assert!(has(&b["provenance"]["axioms"], "counted"));
    let simpler = &b["validity"][1]["reduced"];
    assert_eq!(simpler["where"][1][0], "exactly");
    assert_eq!(simpler["where"][2][0], "matching");
    assert_eq!(simpler["where"][3][0], "acyclic");
    assert_eq!(generate::propose(simpler)?["answer"], b["answer"]);
    for f in [
        j!(["product", [["choose", 4, 2], ["interleave", [3, 2]]]]),
        j!(["matching", 0, 3]),
        j!(["interleave", [0]]),
        j!(["choose", 0, 0]),
    ] {
        let p = design(&f)?;
        model::Model::new(&p, false)?;
        assert!(reform::candidates(&p)?.iter().any(|plan| plan.formula == f));
    }
    for bad in [
        j!(["choose", 2, 3]),
        j!(["interleave", []]),
        j!(["matching", -1, 3]),
        j!(["acyclic", 12]),
        j!(["product", [["choose", 100, 1], ["choose", 40, 3]]]),
        j!(["product", []]),
        j!(["choose", 2, 1, 1]),
        j!(["count", 3]),
    ] {
        assert!(design(&bad).is_err());
    }
    Ok(())
}

#[test]
fn binding_and_declines() -> Result<()> {
    let p = design(&j!(["choose", 4, 2]))?;
    let b = generate::propose(&p)?;
    for (field, wrong) in [
        ("formula", j!(["choose", 4, 1])),
        ("steps", j!(["choose"])),
        ("reduced", p.clone()),
    ] {
        let mut bad = b.clone();
        bad["validity"][1][field] = wrong;
        assert!(verify::prepare(&p, bad, Judgment::All, 0).is_err());
    }
    let mut forged = b.clone();
    forged["answer"] = j!(5);
    let case = verify::prepare(&p, forged, Judgment::All, 0)?;
    crate::tests::reject_lean(&case.code, &case.targets);
    let case = verify::prepare(&p, b, Judgment::All, 0)?;
    let reduced_reading = |p: &V| -> Result<String> {
        Ok(
            logic::sets::meaning(&reform::candidates(p)?[0].normal)?.replacen(
                "def reference",
                "def simpler",
                1,
            ),
        )
    };
    let other = design(&j!(["choose", 4, 1]))?;
    for code in [
        case.code
            .replace("Counting.binary 4 2", "Counting.binary 4 1"),
        case.code
            .replace(&reduced_reading(&p)?, &reduced_reading(&other)?),
    ] {
        assert_ne!(code, case.code);
        crate::tests::reject_lean(&code, &case.targets);
    }
    for (f, n) in [(j!(["matching", 2, 2]), 3), (j!(["acyclic", 2]), 2)] {
        let mut guarded = design(&f)?;
        guarded["where"][2][2] = j!(0);
        assert!(reform::candidates(&guarded)?.is_empty());
        let ordinary = generate::propose(&guarded)?;
        assert_eq!(ordinary["validity"], j!(["diagram"]));
        assert_eq!(ordinary["answer"], n);
    }
    let mut shared = design(&j!(["product", [["choose", 4, 1], ["choose", 4, 1]]]))?;
    shared["where"][2] = shared["where"][1].clone();
    assert!(reform::candidates(&shared)?.is_empty());
    assert_eq!(generate::propose(&shared)?["answer"], 4 * 256);
    for role in ["min", "max", "all", "prove"] {
        let mut other = p.clone();
        other["ask"] = j!(role);
        assert!(reform::candidates(&other)?.is_empty());
    }
    Ok(())
}

#[test]
fn witnesses_uniqueness_and_classification() -> Result<()> {
    let mut pairs = vec![];
    for (f, role) in [
        (j!(["choose", 3, 1]), "one"),
        (j!(["choose", 3, 3]), "unique"),
        (j!(["matching", 2, 2]), "unique"),
        (j!(["acyclic", 0]), "classify"),
        (j!(["interleave", [2, 0, 1]]), "classify"),
        (j!(["matching", 3, 0]), "count"),
    ] {
        let mut p = design(&f)?;
        p["ask"] = j!(role);
        let mut b = generate::propose(&p)?;
        if role == "one" {
            b["answer"] = j!({"x0":[[0,"B"],[1,"B"],[2,"A"]]});
            assert_ne!(b["answer"], b["coverage"]["witness"]);
        }
        pairs.push((p, b));
    }
    let results = verify::batch(pairs, Check::default())?;
    for (i, r) in results.iter().enumerate() {
        assert_eq!(r.refuted(), i == 2);
        assert!(has(&r.certificate["provenance"]["axioms"], "counted"));
    }
    assert_eq!(results[3].certificate["answer"], "singleton");
    assert_eq!(results[4].certificate["answer"], "boundedMany");
    assert_eq!(results[5].certificate["answer"], 1);
    Ok(())
}

#[test]
fn compare_same_question_including_legacy_certificate() -> Result<()> {
    let p = design(&j!(["choose", 4, 2]))?;
    assert!(compare(&p, 2, true).is_err());
    let report = compare(&p, 1, true)?;
    let routes = array(&report["routes"])?;
    assert_eq!(routes.len(), 3);
    assert_eq!(routes[2]["route"], "diagram");
    for r in routes {
        assert!(r["lean_bytes"].as_u64().unwrap() > 0);
        assert_eq!(r["total_ns"][0], r["median_total_ns"]);
    }
    assert_eq!(report["fastest"]["problem"], p);
    assert_eq!(report["fastest"]["answer"], 6);
    Ok(())
}
