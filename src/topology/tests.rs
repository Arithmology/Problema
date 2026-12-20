use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn literal(bits: u64) -> V {
    let mut v = j!(["points"]);
    for i in 0..3 {
        if bits & (1 << i) != 0 {
            v.as_array_mut().unwrap().push(j!(i));
        }
    }
    v
}

// Close a three-point subbasis under unions and intersections directly.
fn saturate(g: &[u64]) -> Set<u64> {
    let mut opens = Set::from([0, 7]);
    opens.extend(g.iter().copied());
    loop {
        let old = opens.clone();
        for a in &old {
            for b in &old {
                opens.insert(a | b);
                opens.insert(a & b);
            }
        }
        if old == opens {
            return opens;
        }
    }
}

#[test]
fn all_three_point_subbases() -> Result<()> {
    let ind = |b: bool| Some(Fraction(Z::from(b), Z::one()));
    let target = j!(["space", 3, ["points", 0, 1], ["points", 1, 2]]);
    let us = saturate(&[3, 6]);
    for bits in 0..256 {
        let g = (0..8)
            .filter(|i| bits & (1 << i) != 0)
            .collect::<Vec<u64>>();
        let opens = saturate(&g);
        let mut s = j!(["space", 3]);
        s.as_array_mut()
            .unwrap()
            .extend(g.iter().copied().map(literal));
        let source = Space::new(3, space(&s)?.1)?;
        for a in 0..8 {
            let v = literal(a);
            let mut inside = 0;
            let mut closure = 7;
            for &u in &opens {
                if u & !a == 0 {
                    inside |= u
                }
                if u & a == 0 {
                    closure &= !u
                }
            }
            assert_eq!(source.select(&j!(["interior", v]), 1)?, Some(inside));
            assert_eq!(source.select(&j!(["closure", v]), 1)?, Some(closure));
            assert_eq!(
                source.select(&j!(["boundary", v]), 1)?,
                Some(closure & !inside)
            );
            assert_eq!(
                values(&j!(["topology", s, ["open", v], ["closed", v]]))?,
                [ind(opens.contains(&a)), ind(opens.contains(&(7 ^ a)))]
            );
        }
        let mut b = j!(["basis"]);
        b.as_array_mut()
            .unwrap()
            .extend(g.iter().copied().map(literal));
        let basis = opens
            .iter()
            .all(|u| g.iter().filter(|v| **v & !u == 0).fold(0, |acc, v| acc | v) == *u);
        assert_eq!(values(&j!(["topology", s, b]))?, [ind(basis)]);
        for k in 0..27 {
            let f = [k % 3, k / 3 % 3, k / 9];
            let continuous = us.iter().all(|u| {
                let mut pre = 0;
                for (i, y) in f.iter().enumerate() {
                    if u & (1 << y) != 0 {
                        pre |= 1 << i;
                    }
                }
                opens.contains(&pre)
            });
            assert_eq!(
                values(&j!([
                    "topology",
                    s,
                    ["continuous", target, ["map", f[0], f[1], f[2]]]
                ]))?,
                [ind(continuous)]
            );
        }
    }
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let s = j!(["space", 3, ["points", 0, 1], ["points", 1, 2]]);
    let t = j!(["space", 2, ["points", 1]]);
    let a = j!(["points", 1, 1]);
    let b = j!(["sublevel", ["div", 1, 2], ["values", 3, ["div", 1, 2], 1]]);
    let q = |x: V| j!({"where":["topology",s,x],"ask":"unique"});
    let ps = vec![
        q(j!(["size", ["closure", a]])),
        q(j!(["members", ["interior", b]])),
        q(j!(["size", ["boundary", a]])),
        q(j!([
            "basis",
            ["points", 0, 1],
            ["points", 1, 2],
            ["points", 1]
        ])),
        q(j!(["basis", ["points", 0, 1], ["points", 1, 2]])),
        q(j!(["continuous", t, ["map", 0, 1, 0]])),
        q(j!(["continuous", t, ["map", 1, 0, 1]])),
        q(j!(["open", a])),
        q(j!(["closed", a])),
        q(j!([
            "size",
            ["sublevel", 1, ["values", 2, ["div", 0, 0], 3]]
        ])),
        j!({"where":["topology",s,["members",["neighborhood",0]]],"ask":"all"}),
        j!({"where":["topology",["space",0],["continuous",["space",0],["map"]],["basis"]],"ask":"unique"}),
        q(j!(["size", ["closure", ["interior", ["points", 0, 2]]]])),
    ];
    let bs = certify(ps.clone())?;
    for (i, x) in [3, 1, 2, 1, 0, 1, 0, 1, 0].into_iter().enumerate() {
        assert_eq!(bs[i]["answer"], j!([x, 1]));
    }
    assert_eq!(bs[9]["refutation"], j!(["empty"]));
    assert_eq!(bs[10]["answer"], j!([[0, 1], [1, 1]]));
    assert_eq!(bs[11]["answer"], j!([1, 1]));
    assert_eq!(bs[12]["answer"], j!([0, 1]));
    assert_eq!(compare(&ps[5], &ps[6], None)?["field"], "rule");
    let mut bad = bs[0].clone();
    bad["answer"] = j!([2, 1]);
    let c = verify::prepare(&ps[0], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen(".closure", ".interior", 1), &c.targets);
    Ok(())
}

#[test]
fn limits_and_partiality() -> Result<()> {
    let template = example("topology");
    let ps = crate::family::expand(&template)?;
    assert_eq!(ps.len(), 24);
    for (i, count) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&ps[i * 8 + 3])?["answer"], j!(count));
    }
    let one = |e: V| j!({"where":e,"ask":"one"});
    let query = |u: V| j!(["topology", ["space", 1], u]);
    let a = j!(["points", 0]);
    let mut many = j!(["points"]);
    many.as_array_mut().unwrap().extend(vec![j!(0); 33]);
    for e in [
        j!(["topology"]),
        j!(["topology", ["space", -1]]),
        j!(["topology", ["space", 33]]),
        j!(["topology", ["space", ["add", 1, 1]]]),
        j!(["topology", ["space", 1, ["points", 1]]]),
        query(j!(["open", many])),
        query(j!(["open", ["points", -1]])),
        query(j!(["open", ["points", 1]])),
        query(j!(["basis", ["space", 1]])),
        query(j!(["basis", ["points", 2]])),
        query(j!(["continuous", ["space", 2], ["map", 2]])),
        query(j!(["continuous", ["space", 2], ["map"]])),
        query(j!(["continuous", ["space", 2], ["map", 0, 1]])),
        query(j!(["size", ["sublevel", 1, ["values"]]])),
        query(j!(["closed", ["sublevel", ["var", "x"], ["values", 1]]])),
        query(j!(["size", ["neighborhood", 1]])),
        query(j!([
            "members",
            ["closure", ["closure", ["closure", ["closure", a]]]]
        ])),
        j!([
            "topology",
            ["space", 32],
            ["size", ["boundary", ["boundary", ["boundary", a]]]]
        ]),
    ] {
        assert!(propose(&one(e.clone())).is_err(), "{e}");
    }
    let mut full = j!(["points"]);
    full.as_array_mut().unwrap().extend((0..32).map(|i| j!(i)));
    let mut target = j!(["space", 32]);
    target.as_array_mut().unwrap().extend(vec![full; 32]);
    let mut heavy = j!(["topology", ["space", 0]]);
    heavy
        .as_array_mut()
        .unwrap()
        .extend(vec![j!(["continuous", target, ["map"]]); 4]);
    assert!(raw(&heavy).is_err());
    let partial = j!([
        "topology",
        ["space", 1],
        ["size", ["neighborhood", 0]],
        ["open", ["sublevel", ["div", 1, 0], ["values", 1]]]
    ]);
    assert_eq!(
        values(&partial)?,
        [Some(Fraction(Z::one(), Z::one())), None]
    );
    assert_eq!(
        propose(&one(j!([
            "topology",
            ["space", 32],
            ["size", ["neighborhood", 31]]
        ])))?["answer"],
        j!([32, 1])
    );
    Ok(())
}
