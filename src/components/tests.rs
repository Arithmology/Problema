use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn points(u: u32) -> V {
    let mut list = j!(["points"]);
    list.as_array_mut()
        .unwrap()
        .extend((0..3).filter(|i| u & (1 << i) != 0).map(|i| j!(i)));
    list
}

// Generate opens by set operations alone. Restrict them to the
// subspace and intersect all clopen neighborhoods of each point.
#[test]
fn all_three_point_subbases_and_subspaces() -> Result<()> {
    for bits in 0..256 {
        let mut space = j!(["space", 3]);
        let mut opens = Set::from([0, 7]);
        for g in 0..8 {
            if bits & (1 << g) != 0 {
                opens.insert(g);
                space.as_array_mut().unwrap().push(points(g));
            }
        }
        loop {
            let old = opens.clone();
            for x in &old {
                for y in &old {
                    opens.insert(x | y);
                    opens.insert(x & y);
                }
            }
            if old == opens {
                break;
            }
        }
        for a in 0..8 {
            let relative = opens.iter().map(|u| u & a).collect::<Set<_>>();
            let both = relative
                .iter()
                .copied()
                .filter(|v| relative.contains(&(a ^ v)))
                .collect::<Set<_>>();
            let mut e = j!([
                "components",
                space,
                points(a),
                ["connected"],
                ["clopencount"],
                ["componentcount"],
                ["representatives"],
                ["sizes"]
            ]);
            let mut blocks = vec![];
            let mut roots = vec![];
            for x in 0..3 {
                let b = both
                    .iter()
                    .filter(|u| *u & (1 << x) != 0)
                    .copied()
                    .reduce(|u, v| u & v)
                    .unwrap_or(0);
                if b != 0 && !blocks.contains(&b) {
                    roots.push(x);
                }
                blocks.push(b);
            }
            let mut expected = vec![usize::from(both.len() <= 2), both.len(), roots.len()];
            expected.extend(roots.iter().copied());
            expected.extend(roots.iter().map(|&x| blocks[x].count_ones() as usize));
            for b in 0..8 {
                e.as_array_mut().unwrap().push(j!(["clopen", points(b)]));
                expected.push(usize::from(both.contains(&b)));
            }
            for (i, b) in blocks.into_iter().enumerate() {
                e.as_array_mut().unwrap().push(j!(["component", i]));
                expected.extend((0..3).filter(|j| b & (1 << j) != 0));
            }
            let want = expected
                .into_iter()
                .map(|i| Some(Fraction(Z::from(i), Z::one())))
                .collect::<Vec<_>>();
            assert_eq!(values(&e)?, want, "{e}");
        }
    }
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let s = j!([
        "space",
        5,
        ["points", 0, 1],
        ["points", 1, 2, 3],
        ["points", 3, 4]
    ]);
    let whole = j!(["whole"]);
    let pairs = j!(["points", 0, 1, 1, 3, 4]);
    let q = |a: &V, t: V| j!({"where":["components",s,a,t],"ask":"unique"});
    let ps = vec![
        q(&whole, j!(["same", 0, 4])),
        q(&pairs, j!(["same", 0, 4])),
        q(&pairs, j!(["connected"])),
        q(&pairs, j!(["componentcount"])),
        q(&pairs, j!(["clopencount"])),
        q(&pairs, j!(["sizes"])),
        q(&pairs, j!(["clopen", ["points", 3, 4]])),
        q(&pairs, j!(["clopen", ["points", 2]])),
        q(&whole, j!(["clopen", ["points", 3, 4]])),
        q(&pairs, j!(["component", 2])),
        q(
            &j!(["sublevel", 2, ["values", 0, 1, 2, 3, ["div", 0, 0]]]),
            j!(["connected"]),
        ),
        j!({"where":["components",s,pairs,["component",4]],"ask":"all"}),
        j!({"where":["components",["space",0],whole,["connected"],["clopencount"]],"ask":"unique"}),
        q(
            &j!([
                "sublevel",
                ["div", 1, 2],
                ["values", 0, 0, ["div", 1, 2], 0, 0]
            ]),
            j!(["sizes"]),
        ),
    ];
    let bs = certify(ps.clone())?;
    for (i, answer) in [1, 0, 0, 2, 4, 2, 1, 0, 0].into_iter().enumerate() {
        assert_eq!(bs[i]["answer"], j!([answer, 1]));
    }
    for i in [9, 10] {
        assert_eq!(bs[i]["refutation"], j!(["empty"]));
    }
    assert_eq!(bs[11]["answer"], j!([[3, 1], [4, 1]]));
    assert_eq!(bs[12]["answer"], j!([1, 1]));
    assert_eq!(bs[13]["answer"], j!([5, 1]));
    let mut bad = bs[4].clone();
    bad["answer"] = j!([3, 1]);
    let case = verify::prepare(&ps[4], bad, Judgment::Validity, 0)?;
    reject_lean(&case.code, &case.targets);
    let case = verify::prepare(&ps[4], bs[4].clone(), Judgment::Fidelity, 0)?;
    reject_lean(
        &case.code.replacen(".clopencount", ".count", 1),
        &case.targets,
    );
    Ok(())
}

#[test]
fn limits_and_partiality() -> Result<()> {
    let ps = family::expand(&example("components"))?;
    assert_eq!(ps.len(), 32);
    for (i, k) in [0, 1, 2, 1].into_iter().enumerate() {
        assert_eq!(propose(&ps[i * 8 + 3])?["answer"], j!(k));
    }
    let one = |e: V| j!({"where":e,"ask":"one"});
    let q = |t: V| j!(["components", ["space", 2], ["whole"], t]);
    let subset = |a: V| j!(["components", ["space", 2], a, ["connected"]]);
    let mut many = j!(["components", ["space", 1], ["whole"]]);
    many.as_array_mut()
        .unwrap()
        .extend(vec![j!(["connected"]); 17]);
    let mut full = j!(["points"]);
    full.as_array_mut().unwrap().extend((0..32).map(|i| j!(i)));
    let mut heavy = j!(["space", 32]);
    heavy.as_array_mut().unwrap().extend(vec![full; 32]);
    let mut results = j!(["components", ["space", 32], ["whole"]]);
    results
        .as_array_mut()
        .unwrap()
        .extend(vec![j!(["sizes"]); 5]);
    for e in [
        j!(["components"]),
        j!(["components", ["space", 1]]),
        j!(["components", ["space", 33], ["whole"]]),
        j!(["components", ["space", 1, ["points", 1]], ["whole"]]),
        j!(["components", ["space", ["add", 1, 1]], ["whole"]]),
        j!(["components", heavy, ["whole"], ["sizes"]]),
        many,
        results,
        q(j!(["connected", 0])),
        q(j!(["component", 2])),
        q(j!(["same", 0, -1])),
        q(j!(["same", 0])),
        q(j!(["clopen", ["points", 2]])),
        q(j!(["clopen", ["whole"]])),
        q(j!(["sizes", 1])),
        q(j!(["unknown"])),
        subset(j!(["points", 2])),
        subset(j!(["whole", 0])),
        subset(j!(["sublevel", 0, ["values", 0]])),
        subset(j!(["sublevel", ["var", "x"], ["values", 0, 0]])),
        subset(j!(["sublevel", ["div", 0, 0], ["values", 0, ["bad"]]])),
    ] {
        assert!(propose(&one(e.clone())).is_err(), "{e}");
    }
    let mut discrete = j!(["space", 32]);
    discrete
        .as_array_mut()
        .unwrap()
        .extend((0..32).map(|i| j!(["points", i])));
    let p = one(j!(["components", discrete, ["whole"], ["clopencount"]]));
    assert_eq!(propose(&p)?["answer"], j!([4294967296u64, 1]));
    Ok(())
}
