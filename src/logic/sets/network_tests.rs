use super::*;
use crate::tests::reject_lean;

#[test]
fn capacities_agree_with_integer_flows_and_cut_enumeration() -> Result<()> {
    // All assignments of capacities 0..2 on four arcs. Enumerate quantities,
    // independently of the prefix bits, including a reverse arc.
    let mut p = j!({"sets":{"universes":{"V":[0,1,2],"E":[0,1,2,3],"U":[1,2]},
        "variables":[["f","E","U"]]},"ask":"count"});
    let arcs = j!([
        "arcs",
        "E",
        "V",
        ["pair", 0, 1],
        ["pair", 1, 2],
        ["pair", 0, 2],
        ["pair", 1, 0]
    ]);
    let f = j!(["var", "f"]);
    for a in 0..=2 {
        for b in 0..=2 {
            for c in 0..=2 {
                for d in 0..=2 {
                    let mut allowed = vec![j!("relation"), j!("E"), j!("U")];
                    for (e, cap) in [a, b, c, d].into_iter().enumerate() {
                        allowed.extend((1..=cap).map(|k| j!(["pair", e, k])));
                    }
                    let mut counts = [0; 5];
                    for x in 0..=a {
                        for y in 0..=b {
                            for z in 0..=c {
                                for w in 0..=d {
                                    if x == y + w {
                                        counts[y + z] += 1;
                                    }
                                }
                            }
                        }
                    }
                    let largest = counts.iter().rposition(|&n| n > 0).unwrap();
                    assert_eq!(largest, (a + c).min(b + c));
                    for (q, count) in counts.iter().enumerate() {
                        p["where"] =
                            j!(["and", ["subset", f, allowed], ["flow", f, arcs, 0, 2, q]]);
                        assert_eq!(propose(&p)?["answer"], *count, "{p}");
                    }
                    p["where"] = j!(["and", ["subset", f, allowed], ["flow", f, arcs, 0, 2]]);
                    assert_eq!(propose(&p)?["answer"], counts.iter().sum::<usize>());
                }
            }
        }
    }
    Ok(())
}

#[test]
fn every_small_eligibility_graph_agrees_with_partial_assignments() -> Result<()> {
    let mut p = j!({"sets":{"universes":{"L":[0,1],"R":[0,1,2]},
        "variables":[["m","L","R"]]},"ask":"count"});
    for mask in 0..64 {
        let eligible = |i: usize, j: usize| j == 3 || mask & (1 << (i * 3 + j)) != 0;
        let mut edges = vec![j!("relation"), j!("L"), j!("R")];
        for i in 0..2 {
            for j in 0..3 {
                if eligible(i, j) {
                    edges.push(j!(["pair", i, j]));
                }
            }
        }
        let count = (0..16)
            .filter(|k| {
                let (a, b) = (k / 4, k % 4);
                (a != b || a == 3) && eligible(0, a) && eligible(1, b)
            })
            .count();
        p["where"] = j!([
            "and",
            ["matching", ["var", "m"]],
            ["subset", ["var", "m"], edges]
        ]);
        assert_eq!(propose(&p)?["answer"], count);
    }
    Ok(())
}

#[test]
fn matching_flow_and_cut_certificates() -> Result<()> {
    let flow = read("examples/max-flow.json")?;
    let cut = read("examples/min-cut.json")?;
    let out = verify::batch(
        vec![
            (flow.clone(), propose(&flow)?),
            (cut.clone(), propose(&cut)?),
        ],
        Check::default(),
    )?;
    for (p, b) in [(&flow, &out[0]), (&cut, &out[1])] {
        let row = &b.certificate["answer"];
        assert_eq!(Layout::new(p)?.observe(p, row)?["cost"], 3);
    }
    assert_eq!(
        out[1].certificate["answer"]["boundary"],
        j!(["SB", "AB", "AT"])
    );
    Ok(())
}

#[test]
fn empty_flow_coverage_transfers_to_the_reference() -> Result<()> {
    let p = j!({"sets":{"universes":{"V":["S","H","T"],"E":["a","b","c"],"U":[1,2]},
        "variables":[["f","E","U"]]},"ask":"count",
        "where":["flow",["var","f"],["arcs","E","V",
            ["pair","S","H"],["pair","H","T"],["pair","S","T"]],"S","T",5]});
    let b = generate(&p, false)?;
    assert_eq!(b.certificate["coverage"], j!({"status":"empty"}));
    assert_eq!(b.certificate["answer"], 0);
    Ok(())
}

#[test]
fn reject_bad_incidence_relabeling_and_noncanonical_witnesses() -> Result<()> {
    let f = j!(["var", "f"]);
    let mut p = j!({"sets":{"universes":{"E":["a","b"],"V":[0,1],"U":[1,2]},
        "variables":[["f","E","U"]]},"ask":"one",
        "where":["flow",f,["arcs","E","V",["pair",0,1],["pair",1,0]],0,1,1]});
    let arcs = &p["where"][2];
    let mut q = p.clone();
    for bad in [
        j!(["flow", f, ["arcs", "E", "V", ["pair", 0, 1]], 0, 1]),
        j!([
            "flow",
            f,
            ["arcs", "V", "V", ["pair", 0, 1], ["pair", 0, 1]],
            0,
            1
        ]),
        j!(["flow", f, arcs, 0, 2, 1]),
        j!(["flow", f, arcs, 0, 1, true]),
        j!(["cut", f, 0, 1]),
        j!(["matching", ["empty", "V"]]),
        j!(["exactly", ["crossing", ["empty", "U"], arcs], 1]),
    ] {
        q["where"] = bad;
        assert!(Model::new(&q, false).is_err());
    }
    q = p.clone();
    q["where"][2].as_array_mut().unwrap().swap(3, 4);
    let case = verify::prepare(&p, j!({"problem":p}), Judgment::Fidelity, 0)?;
    let changed = case.code.replace(&meaning(&p)?, &meaning(&q)?);
    assert_ne!(case.code, changed);
    reject_lean(&changed, &case.targets);
    let mut b = propose(&p)?;
    b["answer"]["f"] = j!([["a", 2]]);
    let bad = verify::prepare(&p, b, Judgment::Validity, 0)?;
    reject_lean(&bad.code, &bad.targets);
    p["ask"] = j!("count");
    p["where"][4] = j!(0);
    let b = generate(&p, false)?;
    assert_eq!(b.certificate["answer"], 0);
    Ok(())
}
