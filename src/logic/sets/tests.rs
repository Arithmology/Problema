use super::*;
use crate::tests::reject_lean;

#[test]
fn compare_every_small_relation_with_direct_set_operations() -> Result<()> {
    let schema = j!({"universes":{"U":[0,1],"V":["a","b","c"]},
        "variables":[["A","U"],["B","V"],["R","U","V"]]});
    let (a, b, r) = (j!(["var", "A"]), j!(["var", "B"]), j!(["var", "R"]));
    let image = j!(["project", ["inverse", r]]);
    let predicates = [
        j!(["subset", ["product", a, b], r]),
        j!(["member", ["compose", r, ["inverse", r]], 0, 1]),
        j!(["exactly", ["difference", b, image], 1]),
        j!([
            "atleast",
            [
                "intersection",
                ["union", a, ["set", "U", 0]],
                ["project", r]
            ],
            2
        ]),
        j!(["eq", ["complement", b], ["row", r, 1]]),
        j!([
            "disjoint",
            ["relation", "U", "V", ["pair", 0, "b"], ["pair", 1, "a"]],
            r
        ]),
        j!(["ne", ["project", r], ["full", "U"]]),
    ];
    let problems = predicates.map(|rule| j!({"sets":schema,"ask":"count","where":rule}));
    let layout = Layout::new(&problems[0])?;
    let mut counts = [0; 7];
    for mask in 0..2048 {
        let on = |i: usize| mask & (1 << i) != 0;
        let edge = |i, j| on(5 + i * 3 + j);
        let x = |i| on(i);
        let y = |j| on(2 + j);
        let expected = [
            (0..2).all(|i| (0..3).all(|j| !x(i) || !y(j) || edge(i, j))),
            (0..3).any(|j| edge(0, j) && edge(1, j)),
            (0..3)
                .filter(|&j| y(j) && !edge(0, j) && !edge(1, j))
                .count()
                == 1,
            x(1) && (0..2).all(|i| (0..3).any(|j| edge(i, j))),
            (0..3).all(|j| y(j) != edge(1, j)),
            !edge(0, 1) && !edge(1, 0),
            (0..2).any(|i| !(0..3).any(|j| edge(i, j))),
        ];
        let mut bits = j!({});
        for i in 0..11 {
            bits[format!("m{i}")] = j!(on(i));
        }
        let row = layout.decode(&bits);
        assert_eq!(layout.encode(&row)?, bits);
        for (i, p) in problems.iter().enumerate() {
            assert_eq!(layout.observe(p, &row)?["rule"], expected[i], "{mask}, {i}");
            counts[i] += usize::from(expected[i]);
        }
    }
    let mut pairs = vec![];
    for (p, count) in problems.into_iter().zip(counts) {
        let b = propose(&p)?;
        assert_eq!(b["answer"], count);
        pairs.push((p, b));
    }
    verify::batch(pairs, Check::default())?;
    Ok(())
}

#[test]
fn literal_members_and_compact_solution_sets() -> Result<()> {
    let mut p = j!({"sets":{"universes":{"X":[1,2],"Y":["red","blue"]},
        "variables":[["R","X","Y"]]},"ask":"all","where":["member",["var","R"],1,"blue"]});
    let b = propose(&p)?;
    assert_eq!(b["answer"], j!({"root":2,"nodes":[[["R",1,"blue"],0,1]]}));
    let mut bad = b.clone();
    bad["answer"]["nodes"][0][0][1] = j!(2);
    let case = verify::prepare(&p, bad, Judgment::All, 0)?;
    reject_lean(&case.code, &case.targets);
    let case = verify::prepare(&p, j!({"problem":p}), Judgment::Fidelity, 0)?;
    let changed = case.code.replacen("fun e => e 2", "fun e => e 3", 1);
    assert_ne!(changed, case.code);
    reject_lean(&changed, &case.targets);
    let mut pairs = vec![(p.clone(), b)];
    p["ask"] = j!("one");
    let mut b = propose(&p)?;
    for v in [
        j!([[1, "blue"], [1, "blue"]]),
        j!([[0, "red"]]),
        j!([1, "blue"]),
    ] {
        b["answer"]["R"] = v;
        assert!(verify::prepare(&p, b.clone(), Judgment::All, 0).is_err());
    }
    b["answer"]["R"] = j!([[2, "blue"], [1, "blue"]]);
    pairs.push((p.clone(), b));
    p["ask"] = j!("max");
    p["cost"] = j!(["weights", ["cells", -2, 1, -1, 3]]);
    let mut b = propose(&p)?;
    assert_eq!(b["answer"]["R"], j!([[1, "blue"], [2, "blue"]]));
    pairs.push((p.clone(), b.clone()));
    b["answer"]["R"] = j!([[1, "blue"]]);
    let invalid = verify::prepare(&p, b, Judgment::Validity, 0)?;
    reject_lean(&invalid.code, &invalid.targets);
    verify::batch(pairs, Check::default())?;
    Ok(())
}

#[test]
fn reject_ill_typed_universes_and_designs() -> Result<()> {
    let mut f = read("examples/set-design.json")?;
    for step in [
        j!(["define", "A", ["var", "A"]]),
        j!(["define", "B", ["var", "B"]]),
    ] {
        f["steps"] = j!([step]);
        assert!(family::expand(&f).is_err());
    }
    let mut p = j!({"sets":{"universes":{"U":[1,2],"V":[1,2]},"variables":[["A","U"],["B","V"],["R","U","V"]]},"ask":"count"});
    for rule in [
        j!(["function", ["var", "A"]]),
        j!(["coloring", ["var", "A"], ["empty", "U", "U"]]),
        j!(["coloring", ["var", "R"], ["empty", "V", "V"]]),
        j!(["coloring", ["var", "R"], ["var", "R"]]),
        j!([
            "coloring",
            ["var", "R"],
            ["relation", "U", "U", ["pair", 1, 3]]
        ]),
        j!(["subset", ["var", "A"], ["var", "B"]]),
        j!(["member", ["var", "A"], 3]),
        j!(["member", ["var", "R"], 1]),
        j!(["eq", ["var", "R"], ["compose", ["var", "R"], ["var", "R"]]]),
        j!(["exactly", ["row", ["var", "A"], 1], 0]),
        j!(["atleast", ["set", "U", 1, 1], 1]),
    ] {
        p["where"] = rule;
        assert!(Model::new(&p, false).is_err());
    }
    p["where"] = j!(true);
    for domain in [j!([1, 1]), j!(["one", 1]), j!((0..44).collect::<Vec<_>>())] {
        p["sets"]["universes"]["U"] = domain;
        assert!(Model::new(&p, false).is_err());
    }
    Ok(())
}

#[test]
fn dependent_definitions_preserve_all_roles_and_costs() -> Result<()> {
    let f = read("examples/set-design.json")?;
    let certificate = family::prove(&f, None, None)?;
    let grid = family::expand(&f)?;
    for i in 0..8 {
        assert!(has(
            &certificate["provenance"]["axioms"],
            &format!("Family{i}.designed")
        ));
    }
    let original = family::expand(&read("examples/sets.json")?)?;
    for (p, q) in original.iter().zip(&grid) {
        let (a, b) = (propose(p)?, propose(q)?);
        assert_eq!(a["coverage"]["status"], b["coverage"]["status"]);
        assert_eq!(has(&a, "refutation"), has(&b, "refutation"));
        if p["ask"] == "count" {
            assert_eq!(a["answer"], b["answer"]);
        }
    }
    let p = &grid[20];
    let best = generate(p, true)?.certificate;
    assert_eq!(best["answer"]["A"], j!(["red"]));
    assert_eq!(best["answer"]["B"], j!(["green", "blue"]));
    assert_eq!(best["answer"]["R"], j!([["red", "green"], ["red", "blue"]]));
    Ok(())
}

#[test]
fn set_diagnostics_match_the_public_reading() -> Result<()> {
    let mut p = j!({"sets":{"universes":{"V":[1,2]},"variables":[["A","V"]]},
        "where":["implies",["member",["var","A"],1],["member",["var","A"],2]],
        "ask":"max","cost":["size",["var","A"]]});
    let probes = j!({"empty":["atmost",["var","A"],0]});
    let report = audit(&p, Some(&probes), true, None)?;
    assert_eq!(report["probe/empty"]["coverage"]["witness"], j!({"A":[]}));
    let mut q = p.clone();
    q["cost"] = j!(["weights", -1]);
    assert_eq!(compare(&p, &q, None)?["field"], "cost");
    p["where"] = j!(true);
    assert_eq!(compare(&p, &q, None)?["assignment"], j!({"A":[1]}));
    Ok(())
}

#[test]
fn total_functions_and_their_inverses() -> Result<()> {
    let f = j!(["var", "f"]);
    let mut cases = vec![];
    for (rule, expected) in [
        (j!(["function", f]), 27),
        (
            j!(["and", ["function", f], ["function", ["inverse", f]]]),
            6,
        ),
        (j!(["function", ["empty", "V", "C"]]), 0),
    ] {
        let p = j!({"sets":{"universes":{"V":[0,1,2],"C":["red","green","blue"]},
            "variables":[["f","V","C"]]},"ask":"count","where":rule});
        let b = propose(&p)?;
        assert_eq!(b["answer"], expected);
        cases.push((p, b));
    }
    verify::batch(cases, Check::default())?;
    Ok(())
}

#[test]
fn every_three_vertex_graph_against_functions() -> Result<()> {
    // All directed edge sets, including loops and opposite edges. Count
    // functions straight from base-three digits without a table encoding.
    let mut p = j!({"sets":{"universes":{"V":[0,1,2],"C":["red","green","blue"]},
        "variables":[["color","V","C"]]},"ask":"count"});
    for mask in 0..512 {
        let edges: Vec<_> = (0..9)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| (i / 3, i % 3))
            .collect();
        let count = (0..27)
            .filter(|&n| {
                let at = |i| (n / 3_i32.pow(i)) % 3;
                edges.iter().all(|&(i, j)| at(i) != at(j))
            })
            .count();
        let mut graph = vec![j!("relation"), j!("V"), j!("V")];
        graph.extend(edges.iter().map(|(i, j)| j!(["pair", i, j])));
        p["where"] = j!(["coloring", ["var", "color"], graph]);
        assert_eq!(propose(&p)?["answer"], count, "edge mask {mask}");
    }
    Ok(())
}

#[test]
fn reject_false_coloring_and_equal_count_edge_change() -> Result<()> {
    let mut p = j!({"sets":{"universes":{"V":[0,1,2],"C":[false,true]},
        "variables":[["f","V","C"]]},"ask":"one",
        "where":["coloring",["var","f"],["relation","V","V",["pair",0,1]]]});
    let good = propose(&p)?;
    for assignment in [
        j!([[0, true], [1, true], [2, false]]),
        j!([[0, true], [1, false]]),
        j!([[0, true], [1, false], [2, true], [2, false]]),
    ] {
        let mut bad = good.clone();
        bad["answer"]["f"] = assignment;
        let case = verify::prepare(&p, bad, Judgment::Validity, 0)?;
        reject_lean(&case.code, &case.targets);
    }
    p["ask"] = j!("count");
    let mut other = p.clone();
    other["where"][2][3][2] = j!(2);
    assert_eq!(propose(&p)?["answer"], propose(&other)?["answer"]);
    assert_eq!(compare(&p, &other, None)?["field"], "rule");
    // Accidentally compiling the other edge must fail fidelity on its own.
    let case = verify::prepare(&p, j!({"problem":p}), Judgment::Fidelity, 0)?;
    let changed = case.code.replace(&meaning(&p)?, &meaning(&other)?);
    assert_ne!(case.code, changed);
    reject_lean(&changed, &case.targets);
    Ok(())
}

#[test]
fn coloring_design_transports_objectives_and_claims() -> Result<()> {
    let mut f = read("examples/coloring.json")?;
    f["steps"] = j!([
        ["define", "classes", ["inverse", ["var", "color"]]],
        ["define", "used", ["project", ["var", "classes"]]]
    ]);
    let report = family::prove(&f, None, None)?;
    for i in 0..8 {
        assert!(has(
            &report["provenance"]["axioms"],
            &format!("Family{i}.designed")
        ));
    }
    f["parameters"]["n"] = j!([2]);
    let grid = family::expand(&f)?;
    let pairs = collect(grid.iter().map(|p| Ok((p.clone(), propose(p)?))))?;
    let answers = verify::batch(pairs, Check::default())?;
    assert_eq!(answers[3].certificate["answer"], 2);
    assert_eq!(
        answers[4].certificate["answer"]["classes"],
        j!([["red", "a"], ["red", "c"], ["blue", "b"]])
    );
    assert_eq!(
        answers[5].certificate["answer"]["classes"],
        j!([["red", "b"], ["blue", "a"], ["blue", "c"]])
    );
    assert!(answers[7].refuted());
    Ok(())
}

#[test]
fn chromatic_number_of_an_odd_cycle() -> Result<()> {
    let p = read("examples/chromatic.json")?;
    let b = generate(&p, true)?.certificate;
    assert_eq!(array(&b["answer"]["used"])?.len(), 3);
    Ok(())
}
