use super::*;
use crate::tests::reject_lean;

#[test]
fn words_agree_with_direct_enumeration() -> Result<()> {
    // Enumerate the words themselves, never numbering repeated copies.
    let mut p = j!({"sets":{"universes":{"P":[],"S":[0,1,2]},
        "variables":[["w","P","S"]]},"ask":"count"});
    for n in 0..=5 {
        p["sets"]["universes"]["P"] = j!((0..n).collect::<Vec<_>>());
        let mut counts = Map::new();
        for mut word in 0..3_usize.pow(n) {
            let mut q = [0; 3];
            for _ in 0..n {
                q[word % 3] += 1;
                word /= 3;
            }
            *counts.entry(q).or_insert(0) += 1;
        }
        for ([a, b, c], expected) in counts {
            p["where"] = j!(["arrange", ["var", "w"], a, b, c]);
            assert_eq!(propose(&p)?["answer"], expected, "{p}");
        }
        p["where"] = j!(["permutation", ["var", "w"]]);
        assert_eq!(propose(&p)?["answer"], if n == 3 { 6 } else { 0 });
    }
    Ok(())
}

#[test]
fn check_empty_axes_and_signed_quotas() -> Result<()> {
    let mut pairs = vec![];
    for (positions, symbols, quotas, expected) in [
        (j!([]), j!([]), j!([]), 1),
        (j!([0]), j!([]), j!([]), 0),
        (j!([]), j!([false, true]), j!([0, 0]), 1),
        (j!([0, 1]), j!(["a"]), j!([2]), 1),
        (j!([0, 1]), j!(["a", "b"]), j!([1, 0]), 0),
        (j!([0, 1]), j!(["a", "b"]), j!([3, -1]), 0),
        (j!([0, 1]), j!(["a", "b"]), j!([-1, 3]), 0),
    ] {
        let mut rule = vec![j!("arrange"), j!(["var", "w"])];
        rule.extend_from_slice(array(&quotas)?);
        let p = j!({"sets":{"universes":{"P":positions,"S":symbols},
            "variables":[["w","P","S"]]},"where":rule,"ask":"count"});
        assert_eq!(language::parse(&language::render(&p)?)?, p);
        let b = propose(&p)?;
        assert_eq!(b["answer"], expected);
        pairs.push((p, b));
    }
    verify::batch(pairs, Check::default())?;
    Ok(())
}

#[test]
fn reject_ambiguous_multiplicities_and_false_evidence() -> Result<()> {
    let mut p = j!({"sets":{"universes":{"P":[0,1,2],"S":["A","B"]},
        "variables":[["w","P","S"]]},"ask":"count"});
    let w = j!(["var", "w"]);
    for bad in [
        j!(["arrange", w, 3]),
        j!(["arrange", w, 2, 1, 0]),
        j!(["arrange", w, true, 1]),
        j!(["arrange", w, 3, "B"]),
        j!(["arrange", ["empty", "P"], 1]),
        j!(["permutation", w, 1]),
        j!(["permutation", ["project", w]]),
    ] {
        p["where"] = bad;
        assert!(Model::new(&p, false).is_err());
    }
    p["where"] = j!(["arrange", w, 2, 1]);
    let mut q = p.clone();
    q["where"] = j!(["arrange", w, 1, 2]);
    assert_eq!(propose(&p)?["answer"], propose(&q)?["answer"]);
    assert_eq!(compare(&p, &q, None)?["field"], "rule");
    let case = verify::prepare(&p, j!({"problem":p}), Judgment::Fidelity, 0)?;
    let changed = case.code.replace(&meaning(&p)?, &meaning(&q)?);
    assert_ne!(case.code, changed);
    reject_lean(&changed, &case.targets);
    for (ask, wrong) in [
        ("count", j!(6)),
        ("one", j!({"w":[[0,"A"],[1,"B"],[2,"B"]]})),
    ] {
        p["ask"] = j!(ask);
        let mut b = propose(&p)?;
        b["answer"] = wrong;
        let case = verify::prepare(&p, b, Judgment::Validity, 0)?;
        reject_lean(&case.code, &case.targets);
    }
    Ok(())
}

#[test]
fn definitions_preserve_counts_and_weighted_positions() -> Result<()> {
    let mut f = read("examples/arrangements.json")?;
    f["parameters"]["n"] = j!([1]);
    f["steps"] = read("examples/arrangement-design.json")?["steps"].clone();
    let output = family::certify(&f, None, false)?;
    assert_eq!(output[3]["answer"], 3);
    assert_eq!(output[4]["answer"]["first"], j!([1, 2]));
    assert_eq!(output[5]["answer"]["first"], j!([0, 1]));
    assert!(has(&output[7], "refutation"));
    Ok(())
}
