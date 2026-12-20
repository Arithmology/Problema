use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn cayley(n: usize, op: impl Fn(usize, usize) -> usize) -> V {
    let mut t = vec![j!("cayley")];
    for x in 0..n {
        let mut row = vec![j!("row")];
        row.extend((0..n).map(|y| j!(op(x, y))));
        t.push(V::Array(row));
    }
    V::Array(t)
}

fn dihedral(k: usize) -> V {
    cayley(2 * k, |x, y| {
        let shift = if x < k { y } else { 2 * k - y };
        (x + shift) % k + k * ((x / k) ^ (y / k))
    })
}

// Test the Latin-square check against the two-sided laws directly.
#[test]
fn every_table_through_order_three() {
    for n in 0..=3_usize {
        for mut code in 0..n.pow((n * n) as u32) {
            let mut g = vec![vec![0; n]; n];
            for v in g.iter_mut().flatten() {
                *v = code % n;
                code /= n;
            }
            let assoc =
                (0..n).all(|x| (0..n).all(|y| (0..n).all(|z| g[x][g[y][z]] == g[g[x][y]][z])));
            let unit = (0..n).find(|&e| {
                assoc
                    && (0..n).all(|x| {
                        g[e][x] == x && g[x][e] == x && (0..n).any(|y| g[x][y] == e && g[y][x] == e)
                    })
            });
            assert_eq!(identity(&g), unit, "{g:?}");
        }
    }
}

// Enumerate all subgroups by the right-quotient test, then intersect
// every subgroup containing each possible set of generators.
#[test]
fn subgroup_intersections() -> Result<()> {
    for t in [cayley(4, |x, y| (x + y + 1) % 4), dihedral(3), dihedral(4)] {
        let g = table(&t)?;
        let n = g.len();
        let e = identity(&g).unwrap();
        let inv = (0..n)
            .map(|x| (0..n).find(|&y| g[x][y] == e).unwrap())
            .collect::<Vec<_>>();
        let sets = (0..1 << n)
            .map(|bits| (0..n).filter(|i| bits & (1 << i) != 0).collect::<Set<_>>())
            .collect::<Vec<_>>();
        let subgroups = sets
            .iter()
            .filter(|s| {
                !s.is_empty()
                    && s.iter()
                        .all(|&x| s.iter().all(|&y| s.contains(&g[x][inv[y]])))
            })
            .collect::<Vec<_>>();
        for s in &sets {
            let mut a = vec![j!("elements")];
            a.extend(s.iter().map(|x| j!(x)));
            let closure = (0..n)
                .filter(|x| {
                    subgroups
                        .iter()
                        .filter(|u| s.is_subset(u))
                        .all(|u| u.contains(x))
                })
                .collect::<Vec<_>>();
            let mut expected = vec![
                scalar(usize::from(subgroups.contains(&s))),
                scalar(closure.len()),
            ];
            expected.extend(closure.into_iter().map(scalar));
            assert_eq!(
                values(&j!([
                    "finitegroups",
                    t,
                    ["subgroup", a],
                    ["generatedsize", a],
                    ["generated", a]
                ]))?,
                expected
            );
        }
    }
    Ok(())
}

// The only maps from triangle symmetries to the group of order two
// preserving multiplication are the zero map and reflection parity.
#[test]
fn all_triangle_maps() -> Result<()> {
    let g = dihedral(3);
    let t = cayley(2, |x, y| x ^ y);
    for code in 0..64 {
        let mut f = vec![j!("map")];
        f.extend((0..6).map(|i| j!((code >> i) & 1)));
        let qs = j!([
            "finitegroups",
            g,
            ["homomorphism", t, f],
            ["kernel", t, f],
            ["image", t, f]
        ]);
        let expected = match code {
            0 => vec![1, 0, 1, 2, 3, 4, 5, 0],
            56 => vec![1, 0, 1, 2, 0, 1],
            _ => vec![0],
        };
        assert_eq!(
            values(&qs)?,
            expected.into_iter().map(scalar).collect::<Vec<_>>()
        );
    }
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let c = cayley(4, |x, y| (x + y) % 4);
    let t = cayley(2, |x, y| x ^ y);
    let p = j!(["map", 0, 1, 0, ["div", 2, 2]]);
    let bad = j!(["map", 0, 0, 0, 1]);
    let no = cayley(2, |x, _| x);
    let one = |g: &V, q: V| j!({"where":["finitegroups",g,q],"ask":"unique"});
    let generated = j!(["elements", 2, 2]);
    let cases = vec![
        one(&c, j!(["generatedsize", generated])),
        one(&c, j!(["subgroup", generated])),
        one(&c, j!(["subgroup", ["elements", 0, 2]])),
        one(&c, j!(["homomorphism", t, p])),
        one(&c, j!(["homomorphism", t, bad])),
        one(&c, j!(["abelian"])),
        one(&dihedral(3), j!(["center"])),
        one(&cayley(2, |x, y| 1 - (x ^ y)), j!(["identity"])),
        one(&no, j!(["isgroup"])),
        one(&j!(["cayley"]), j!(["isgroup"])),
        one(&cayley(1, |_, _| 0), j!(["isgroup"])),
        one(&c, j!(["generated", ["elements"]])),
        one(&c, j!(["generatedsize", ["elements", ["div", 1, 2]]])),
        one(&no, j!(["identity"])),
        one(&c, j!(["kernel", t, bad])),
        one(&c, j!(["homomorphism", no, p])),
        one(&c, j!(["homomorphism", t, ["map", 0, 1, 0, 2]])),
        j!({"where":["finitegroups",c,["kernel",t,p]],"ask":"all"}),
        j!({"where":["finitegroups",c,["image",t,p]],"ask":"all"}),
    ];
    let bs = certify(cases.clone())?;
    for (i, x) in [2, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0].into_iter().enumerate() {
        assert_eq!(bs[i]["answer"], j!([x, 1]));
    }
    for b in &bs[12..17] {
        assert_eq!(b["refutation"], j!(["empty"]));
    }
    assert_eq!(bs[17]["answer"], j!([[0, 1], [2, 1]]));
    assert_eq!(bs[18]["answer"], j!([[0, 1], [1, 1]]));
    let mut forgery = bs[0].clone();
    forgery["answer"] = j!([3, 1]);
    let v = verify::prepare(&cases[0], forgery, Judgment::Validity, 0)?;
    reject_lean(&v.code, &v.targets);
    let v = verify::prepare(&cases[17], bs[17].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&v.code.replacen(".kernel", ".image", 1), &v.targets);
    Ok(())
}

#[test]
fn limits_and_partial_labels() -> Result<()> {
    let ps = crate::family::expand(&example("finitegroups"))?;
    assert_eq!(ps.len(), 24);
    for (i, count) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&ps[8 * i + 3])?["answer"], j!(count));
    }
    let g = cayley(2, |x, y| x ^ y);
    let mut many = vec![j!("finitegroups"), g.clone()];
    many.extend(vec![j!(["isgroup"]); 9]);
    let mut deep = j!(1);
    for _ in 0..12 {
        deep = j!(["abs", deep]);
    }
    for e in [
        j!(["finitegroups"]),
        j!(["finitegroups", ["row"]]),
        j!(["finitegroups", ["cayley", ["row", 0, 0]]]),
        j!(["finitegroups", ["cayley", ["row", 1]]]),
        j!(["finitegroups", ["cayley", ["row", -1]]]),
        j!(["finitegroups", ["cayley", ["row", ["neg", 0]]]]),
        j!(["finitegroups", cayley(9, |_, _| 0)]),
        j!(["finitegroups", g, ["isgroup", 1]]),
        j!([
            "finitegroups",
            g,
            ["generated", ["elements", 0, 0, 0, 0, 0, 0, 0, 0, 0]]
        ]),
        j!(["finitegroups", g, ["generated", ["elements", deep]]]),
        j!(["finitegroups", g, ["generated", ["elements", ["var", "x"]]]]),
        j!(["finitegroups", g, ["subgroup", ["map", 0, 1]]]),
        j!(["finitegroups", g, ["homomorphism", g, ["map", 0]]]),
        j!(["finitegroups", g, ["kernel", g, ["map", 0, 1, 0]]]),
        j!([
            "finitegroups",
            g,
            ["image", ["cayley", ["row", 5]], ["map", 0, 0]]
        ]),
        V::Array(many),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err(), "{e}");
    }
    assert_eq!(
        values(&j!([
            "finitegroups",
            g,
            ["subgroup", ["elements", ["div", 0, 0]]],
            ["generated", ["elements", 2]],
            ["generatedsize", ["elements", -1]],
            ["identity"]
        ]))?,
        [None, None, scalar(0)]
    );
    let t = dihedral(4);
    let q = j!(["generated", ["elements", 0, 1, 2, 3, 4, 5, 6, 7]]);
    let mut full = vec![j!("finitegroups"), t];
    full.extend(vec![q; 8]);
    assert_eq!(propose(&j!({"where":full,"ask":"count"}))?["answer"], 8);
    Ok(())
}
