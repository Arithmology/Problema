use super::*;
use crate::tests::reject_lean;
use diagram::Diagram;

fn accepts(answer: &V, row: &V) -> bool {
    let mut id = answer["root"].as_u64().unwrap();
    while id > 1 {
        let node = &answer["nodes"][(id - 2) as usize];
        id = node[if row[node[0].as_str().unwrap()] == true {
            2
        } else {
            1
        }]
        .as_u64()
        .unwrap();
    }
    id == 1
}

#[test]
fn every_three_bit_function_with_a_free_coordinate() -> Result<()> {
    fn formula(mask: u16, names: &[&str]) -> V {
        let Some((name, rest)) = names.split_first() else {
            return j!(mask & 1 == 1);
        };
        j!([
            "if",
            ["var", name],
            formula(mask >> (1 << rest.len()), rest),
            formula(mask, rest)
        ])
    }
    let coords = ["z", "a", "b"];
    for mask in 0u16..256 {
        let rule = formula(mask, &coords);
        for role in ["min", "max"] {
            let p = j!({"booleans":["z","free","a","b"],"where":rule,"ask":role,"cost":["weights",-3,4,0,1]});
            let mut d = Diagram::build(&p)?;
            let diagram = d.answer();
            assert_eq!(d.solve()?, Z::from(2 * mask.count_ones()));
            let mut hits = vec![];
            for k in 0..8 {
                for free in [false, true] {
                    let row = j!({"z":k&4!=0,"a":k&2!=0,"b":k&1!=0,"free":free});
                    let expected = mask & (1 << k) != 0;
                    assert_eq!(accepts(&diagram, &row), expected);
                    if expected {
                        hits.push(row)
                    }
                }
            }
            let cost = |r: &V| {
                -3 * i32::from(r["z"] == true)
                    + 4 * i32::from(r["free"] == true)
                    + i32::from(r["b"] == true)
            };
            let actual = d.row(d.root, true);
            if let Some(row) = &actual {
                assert!(hits.contains(row));
            }
            let values = hits.iter().map(cost);
            assert_eq!(
                actual.as_ref().map(cost),
                if role == "min" {
                    values.min()
                } else {
                    values.max()
                }
            );
        }
    }
    Ok(())
}

#[test]
fn independent_components_and_conjunction_order() -> Result<()> {
    let names = ["x", "y"]
        .into_iter()
        .flat_map(|side| (0..32).map(move |i| format!("{side}{i}")))
        .collect::<Vec<_>>();
    let mut rule = vec![j!("and")];
    rule.extend((0..32).map(|i| j!(["iff", ["var", names[i]], ["var", names[32 + i]]])));
    let p = j!({"booleans":names,"where":rule,"ask":"count"});
    let mut d = Diagram::build(&p)?;
    assert_eq!(d.solve()?, Z::one() << 32);
    assert!(d.code.is_empty());
    assert_eq!(generate(&p, false)?.certificate["answer"], 4294967296u64);

    let mut chain = read("examples/no-adjacent.json")?;
    chain["where"].as_array_mut().unwrap()[1..].reverse();
    assert_eq!(
        int(&propose(&chain)?["answer"])?,
        Z::from(927372692193078999176u128)
    );

    // Both the gate order and the bit order differ from the public input.
    let mut p = j!({"booleans":["a","b","c","d","free"],"where":["and",
        ["xor",["var","b"],["var","d"]],["iff",["var","a"],["var","c"]]],
        "ask":"min","cost":["weights",-3,2,1,2,-1]});
    let b = generate(&p, false)?.certificate;
    assert_eq!(
        b["answer"],
        j!({"a":true,"b":false,"c":true,"d":true,"free":true})
    );
    assert_eq!(
        b["coverage"]["witness"],
        j!({"a":false,"b":false,"c":false,"d":true,"free":false})
    );
    assert_eq!(
        obj(&b["answer"])?.keys().collect::<Vec<_>>(),
        ["a", "b", "c", "d", "free"]
    );
    p.as_object_mut().unwrap().shift_remove("cost");
    p["ask"] = j!("prove");
    p["claim"] = j!(["var", "a"]);
    assert_eq!(
        generate(&p, false)?.certificate["refutation"][1],
        b["coverage"]["witness"]
    );
    p.as_object_mut().unwrap().shift_remove("claim");
    p["ask"] = j!("all");
    let all = generate(&p, false)?.certificate;
    assert!(accepts(&all["answer"], &b["answer"]));
    assert_eq!(all["provenance"]["axioms"]["correct"], j!(["Quot.sound"]));
    Ok(())
}

#[test]
fn scale_and_limits() -> Result<()> {
    let p = read("examples/no-adjacent.json")?;
    let mut d = Diagram::build(&p)?;
    assert_eq!(d.solve()?, Z::from(927372692193078999176u128));
    assert_eq!(array(&d.answer()["nodes"])?.len(), 198);
    let mut free = j!({"booleans":(0..128).map(|k|format!("x{k}")).collect::<Vec<_>>(),"where":true,"ask":"count"});
    assert_eq!(int(&propose(&free)?["answer"])?, Z::one() << 128);
    free["booleans"].as_array_mut().unwrap().push(j!("extra"));
    assert!(Model::new(&free, false).is_err());
    for bad in [
        j!({"booleans":["p","p"],"where":true,"ask":"count"}),
        j!({"booleans":["p"],"where":["var","q"],"ask":"count"}),
        j!({"booleans":["p"],"where":true,"ask":"min","cost":["weights"]}),
        j!({"booleans":["p"],"where":["iff",true,1],"ask":"one"}),
        j!({"booleans":[],"domains":{},"where":true,"ask":"count"}),
    ] {
        assert!(Model::new(&bad, false).is_err());
    }
    Ok(())
}

#[test]
fn check_alternate_solutions_and_boundaries() -> Result<()> {
    let mut pairs = vec![];
    for p in [
        j!({"booleans":[],"where":true,"ask":"min","cost":["weights"]}),
        j!({"booleans":[],"where":true,"ask":"unique"}),
        j!({"booleans":[],"where":false,"ask":"prove","claim":false}),
        j!({"booleans":["x","y"],"where":["xor",["var","x"],["var","y"]],"ask":"all"}),
        j!({"booleans":["x","y"],"where":["ne",["var","x"],["var","y"]],"ask":"max","cost":["weights",1,1]}),
        j!({"booleans":["x","y"],"where":["if",["var","x"],true,["var","y"]],"ask":"one"}),
    ] {
        assert_eq!(language::parse(&language::render(&p)?)?, p);
        let mut b = propose(&p)?;
        if p["ask"] == "one" || p["ask"] == "max" {
            assert_ne!(b["answer"]["x"], true);
            b["answer"] = j!({"x":true,"y":false});
        }
        pairs.push((p, b));
    }
    verify::batch(pairs, Check::default())?;
    Ok(())
}

#[test]
fn reject_tampered_graphs_counts_costs_and_refutations() -> Result<()> {
    let mut p = j!({"booleans":["x","y"],"where":["var","x"],"ask":"all"});
    let fidelity = verify::prepare(&p, j!({"problem":p}), Judgment::Fidelity, 0)?;
    let changed = fidelity.code.replacen("fun e => e 1", "fun e => e 0", 1);
    assert_ne!(changed, fidelity.code);
    reject_lean(&changed, &fidelity.targets);
    let mut b = propose(&p)?;
    for invalid in [j!(["x", 0, 2]), j!(["x", 0, 0]), j!(["other", 0, 1])] {
        let mut bad = b.clone();
        bad["answer"]["nodes"][0] = invalid;
        assert!(verify::prepare(&p, bad, Judgment::All, 0).is_err());
    }
    let reject = |p: &V, b: V| -> Result<()> {
        let case = verify::prepare(p, b, Judgment::All, 0)?;
        reject_lean(&case.code, &case.targets);
        Ok(())
    };
    b["answer"]["nodes"][0] = j!(["x", 1, 0]);
    reject(&p, b)?;
    p["ask"] = j!("count");
    let mut b = propose(&p)?;
    b["answer"] = j!(1);
    reject(&p, b)?;
    p["ask"] = j!("prove");
    p["claim"] = j!(["var", "y"]);
    let mut b = propose(&p)?;
    b["refutation"][1]["y"] = j!(true);
    reject(&p, b)?;
    p = j!({"booleans":["x","y"],"where":["var","x"],"ask":"min","cost":["weights",2,-1]});
    let mut b = propose(&p)?;
    b["answer"]["y"] = j!(false);
    reject(&p, b)?;
    let case = verify::prepare(&p, propose(&p)?, Judgment::All, 0)?;
    let corrupt = case
        .code
        .replacen("Logic.Tally 2 d2 2", "Logic.Tally 2 d2 1", 1);
    assert_ne!(corrupt, case.code);
    reject_lean(&corrupt, &case.targets);
    Ok(())
}

#[test]
fn designed_families_and_cross_domain_translation() -> Result<()> {
    let design = read("examples/logic-design.json")?;
    let report = family::prove(&design, None, None)?;
    for i in 0..8 {
        assert!(has(
            &report["provenance"]["axioms"],
            &format!("Family{i}.designed")
        ));
    }
    let mut pair = read("examples/encoded.json")?;
    pair["steps"] = j!([["encode"], ["define", "flag", ["var", "mode"]]]);
    let report = family::prove(&pair, None, None)?;
    assert!(has(&report["provenance"]["axioms"], "Family2.designed"));
    let grid = family::expand(&pair)?;
    assert_eq!(propose(&grid[3])?["answer"], 3);
    assert_eq!(
        propose(&grid[5])?["answer"],
        j!({"mode":false,"seat":true,"flag":false})
    );
    for step in [
        j!(["define", "flag", true]),
        j!(["define", "f", ["var", "unknown"]]),
    ] {
        pair["steps"].as_array_mut().unwrap().push(step);
        assert!(family::expand(&pair).is_err());
        pair["steps"].as_array_mut().unwrap().pop();
    }
    pair["domains"]["mode"] = j!(["bus", "car", "walk"]);
    assert!(family::expand(&pair).is_err());
    Ok(())
}

#[test]
fn difference_and_branch_witnesses() -> Result<()> {
    let p = j!({"booleans":["z","a"],"where":["implies",["var","z"],["var","a"]],"ask":"min","cost":["weights",1,2]});
    let mut q = p.clone();
    q["cost"][1] = j!(3);
    assert_eq!(compare(&p, &q, None)?["field"], "cost");
    q["where"] = j!(true);
    assert_eq!(compare(&p, &q, None)?["field"], "rule");
    let reach = audit(&p, None, true, None)?;
    assert_eq!(obj(&reach)?.len(), 3);
    Ok(())
}
