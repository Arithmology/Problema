use super::*;
use crate::tests::reject_lean;

#[test]
fn all_three_vertex_graphs_agree_with_traversal_and_vertex_sequences() -> Result<()> {
    let v = j!([0, 1, 2]);
    let g = j!(["var", "g"]);
    let mut p = j!({"sets":{"universes":{"V":v},"variables":[["g","V","V"]]},"ask":"count"});
    let layout = Layout::new(&p)?;
    let mut route =
        j!({"sets":{"universes":{"P":v,"V":v},"variables":[["r","P","V"]]},"ask":"count"});
    for mask in 0..512 {
        let edge = |i: usize, j: usize| mask & (1 << (3 * i + j)) != 0;
        let mut row = j!({"g":[]});
        let mut graph = j!(["relation", "V", "V"]);
        let mut connected = true;
        let mut acyclic = true;
        for i in 0..3 {
            for j in 0..3 {
                if edge(i, j) {
                    row["g"].as_array_mut().unwrap().push(j!([i, j]));
                    graph.as_array_mut().unwrap().push(j!(["pair", i, j]));
                }
            }
        }
        for i in 0..3 {
            let mut seen = [false; 3];
            let mut stack = vec![i];
            while let Some(u) = stack.pop() {
                for (j, found) in seen.iter_mut().enumerate() {
                    if !*found && edge(u, j) {
                        *found = true;
                        stack.push(j);
                    }
                }
            }
            acyclic &= !seen[i];
            for (j, reached) in seen.into_iter().enumerate() {
                connected &= i == j || reached;
                p["where"] = j!(["member", ["paths", g], i, j]);
                assert_eq!(
                    layout.observe(&p, &row)?["rule"],
                    reached,
                    "{mask}: {i} to {j}"
                );
            }
        }
        let tree = connected
            && (0..3).all(|i| !edge(i, i) && (0..3).all(|j| edge(i, j) == edge(j, i)))
            && !(edge(0, 1) && edge(1, 2) && edge(2, 0));
        for (op, expected) in [
            ("tree", tree),
            ("acyclic", acyclic),
            ("connected", connected),
        ] {
            p["where"] = j!([op, g]);
            assert_eq!(layout.observe(&p, &row)?["rule"], expected, "{mask}: {op}");
        }
        route["where"] = j!(["path", ["var", "r"], graph]);
        let count = (0..27)
            .filter(|&word| {
                let (a, b, c) = (word / 9, word / 3 % 3, word % 3);
                a != b && b != c && a != c && edge(a, b) && edge(b, c)
            })
            .count();
        assert_eq!(propose(&route)?["answer"], count, "graph {mask}");
    }
    Ok(())
}

#[test]
fn zero_edges_and_zero_positions_differ() -> Result<()> {
    let mut cases = vec![];
    for (positions, expected) in [(j!([]), 0), (j!([5]), 2), (j!([5, 1]), 0)] {
        let p = j!({"sets":{"universes":{"V":["b","a"],"P":positions},"variables":[["r","P","V"]]},
            "where":["path",["var","r"],["empty","V","V"]],"ask":"count"});
        let b = propose(&p)?;
        assert_eq!(b["answer"], expected);
        cases.push((p, b));
    }
    verify::batch(cases, Check::default())?;
    Ok(())
}

#[test]
fn fixed_asymmetry_preserves_the_variable_loop_check() -> Result<()> {
    // The asymmetric edge rules out trees, regardless of the loop bit.
    // The compiler must still agree with the order of the grid tests.
    let p = j!({"sets":{"universes":{"V":[0,1]},"variables":[["g","V","V"]]},"ask":"count",
        "where":["tree",["union",["relation","V","V",["pair",0,1]],
            ["intersection",["relation","V","V",["pair",1,1]],["var","g"]]]]});
    let b = generate(&p, false)?.certificate;
    assert_eq!(b["coverage"]["status"], "empty");
    assert_eq!(b["answer"], 0);
    Ok(())
}

#[test]
fn reject_mixed_axes_reversed_reachability_and_repeated_vertices() -> Result<()> {
    let mut p = j!({"sets":{"universes":{"V":[0,1],"W":[0,1]},"variables":[["g","V","V"]]},
        "where":["member",["paths",["var","g"]],0,1],"ask":"count"});
    let mut q = p.clone();
    for invalid in [
        j!(["tree", ["empty", "V", "W"]]),
        j!(["connected", ["full", "V"]]),
        j!(["acyclic", ["full", "V", "W"]]),
        j!(["member", ["paths", ["empty", "W", "V"]], 0, 1]),
        j!(["path", ["var", "g"], ["empty", "W", "W"]]),
    ] {
        q["where"] = invalid;
        assert!(Model::new(&q, false).is_err());
    }
    q["where"] = j!(["member", ["paths", ["var", "g"]], 1, 0]);
    assert_eq!(propose(&p)?["answer"], propose(&q)?["answer"]);
    assert_eq!(compare(&p, &q, None)?["field"], "rule");
    let case = verify::prepare(&p, j!({"problem":p}), Judgment::Fidelity, 0)?;
    let changed = case.code.replace(&meaning(&p)?, &meaning(&q)?);
    assert_ne!(case.code, changed);
    reject_lean(&changed, &case.targets);
    p["where"] = j!(["path", ["var", "g"], ["full", "V", "V"]]);
    p["ask"] = j!("one");
    let mut b = propose(&p)?;
    b["answer"]["g"] = j!([[0, 1], [1, 1]]);
    let case = verify::prepare(&p, b, Judgment::Validity, 0)?;
    reject_lean(&case.code, &case.targets);
    Ok(())
}
