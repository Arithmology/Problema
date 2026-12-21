use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn table(n: usize, op: &str, f: impl Fn(usize, usize) -> usize) -> V {
    let mut t = vec![j!(op)];
    for x in 0..n {
        let mut row = vec![j!("row")];
        row.extend((0..n).map(|y| j!(f(x, y))));
        t.push(V::Array(row));
    }
    V::Array(t)
}

fn residues(n: usize) -> V {
    let a = table(n, "addition", |x, y| (x + y) % n);
    let m = table(n, "multiplication", |x, y| (x * y) % n);
    j!(["ring", 0, usize::from(n > 1), a, m])
}

fn labels(e: &V) -> Result<Vec<usize>> {
    values(e)?
        .into_iter()
        .map(|q| {
            let Fraction(a, b) = q.context("missing label")?;
            ensure!(b.is_one(), "nonintegral label");
            a.to_usize().context("negative label")
        })
        .collect()
}

// The two-element unital ring has exactly two labellings. Compare all
// 256 operation pairs and every choice of distinguished elements.
#[test]
fn binary_tables() -> Result<()> {
    for z in 0..2 {
        for o in 0..2 {
            for a in 0usize..16 {
                for m in 0usize..16 {
                    let add = table(2, "addition", |x, y| (a >> (2 * x + y)) & 1);
                    let mul = table(2, "multiplication", |x, y| (m >> (2 * x + y)) & 1);
                    let e = j!([
                        "rings",
                        ["ring", z, o, add, mul],
                        ["subset", z],
                        ["isring"],
                        ["ideal"],
                        ["order"]
                    ]);
                    let valid = matches!((z, o, a, m), (0, 1, 6, 8) | (1, 0, 9, 14));
                    assert_eq!(
                        labels(&e)?,
                        if valid { vec![1, 1, 2] } else { vec![0, 0] },
                        "{e}"
                    );
                }
            }
        }
    }
    Ok(())
}

// Independently use the classification of ideals in Z/n and arithmetic in
// Z/d. Sweep every subset, including all nonideals and the whole carrier.
#[test]
fn all_residue_subsets() -> Result<()> {
    for n in 1usize..=8 {
        let r = residues(n);
        for mask in 0..(1 << n) {
            let mut s = vec![j!("subset")];
            s.extend((0..n).filter(|x| (mask >> x) & 1 != 0).map(|x| j!(x)));
            let x = j!(["indeterminate"]);
            let t = n - 1;
            let e = j!([
                "rings",
                r,
                s,
                ["ideal"],
                ["order"],
                ["units"],
                ["coset", t],
                ["roots", ["plus", ["times", x, x], x], ["label", t]]
            ]);
            let ideal = (1..=n).find(|d| {
                n.is_multiple_of(*d)
                    && (0..n).all(|x| ((mask >> x) & 1 != 0) == x.is_multiple_of(*d))
            });
            let mut expected = vec![usize::from(ideal.is_some())];
            if let Some(d) = ideal {
                expected.push(d);
                expected.extend((0..d).filter(|x| x.gcd(&d) == 1));
                expected.extend((0..n).filter(|x| x % d == t % d));
                expected.extend((0..d).filter(|x| (x * x + x) % d == t % d));
            }
            assert_eq!(labels(&e)?, expected, "{e}");
        }
    }
    Ok(())
}

#[test]
fn both_sides_required() -> Result<()> {
    // Upper triangular binary matrices. The three bits encode the
    // top-left, top-right and bottom-right entries, respectively.
    let a = table(8, "addition", |x, y| x ^ y);
    let m = table(8, "multiplication", |x, y| {
        let (p, q, r) = (x & 1, (x >> 1) & 1, x >> 2);
        let (s, t, u) = (y & 1, (y >> 1) & 1, y >> 2);
        p * s + 2 * ((p * t) ^ (q * u)) + 4 * r * u
    });
    let r = j!(["ring", 0, 5, a, m]);
    for subset in [j!(["subset", 0, 1]), j!(["subset", 0, 4])] {
        let e = j!(["rings", r, subset, ["isring"], ["ideal"], ["units"]]);
        assert_eq!(labels(&e)?, [1, 0]);
    }
    let e = j!([
        "rings",
        r,
        ["subset", 0, 2],
        ["ideal"],
        ["order"],
        ["units"],
        ["coset", 7]
    ]);
    assert_eq!(labels(&e)?, [1, 4, 5, 5, 7]);
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let r = residues(4);
    let i = j!(["subset", 0, 2]);
    let x = j!(["indeterminate"]);
    let mut bad = residues(2);
    bad[4][1][1] = j!(1);
    let ps = vec![
        j!({"where":["rings",r,i,["order"]],"ask":"unique"}),
        j!({"where":["rings",r,i,["units"]],"ask":"unique"}),
        j!({"where":["rings",r,i,["coset",["div",6,2]]],"ask":"all"}),
        j!({"where":["rings",r,i,["roots",["times",x,x],["plus",x,["label",2]]]],"ask":"all"}),
        j!({"where":["rings",r,["subset",0,1],["isring"],["ideal"],["order"]],"ask":"all"}),
        j!({"where":["rings",bad,["subset",0],["isring"],["ideal"],["order"]],"ask":"unique"}),
        j!({"where":["rings",r,i,["coset",["div",1,0]],["roots",["label",-1],["label",4]]],"ask":"one"}),
        j!({"where":["rings",residues(2),["subset",0,1],["units"]],"ask":"unique"}),
        j!({"where":["rings",residues(1),["subset",0],["coset",0],["order"],["units"]],"ask":"count"}),
        j!({"where":["rings",r,["subset",2,0,2],["coset",["div",1,2]],["units"]],"ask":"min"}),
    ];
    let bs = certify(ps.clone())?;
    for (j, expected) in [
        j!([2, 1]),
        j!([1, 1]),
        j!([[1, 1], [3, 1]]),
        j!([[0, 1], [1, 1]]),
        j!([[1, 1], [0, 1]]),
        j!([0, 1]),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(bs[j]["answer"], expected);
    }
    assert_eq!(bs[6]["refutation"], j!(["empty"]));
    assert_eq!(bs[7]["answer"], j!([0, 1]));
    assert_eq!(bs[8]["answer"], j!(2));
    assert_eq!(bs[9]["answer"], j!([1, 1]));
    let mut changed = bs[0].clone();
    changed["answer"] = j!([4, 1]);
    let c = verify::prepare(&ps[0], changed, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    let broken = c.code.replacen(
        "[true, false, true, false]",
        "[true, false, false, false]",
        1,
    );
    assert_ne!(broken, c.code);
    reject_lean(&broken, &c.targets);
    Ok(())
}

#[test]
fn limits_and_template() -> Result<()> {
    let ps = family::expand(&example("rings"))?;
    assert_eq!(ps.len(), 24);
    for j in 0..3 {
        assert_eq!(propose(&ps[8 * j + 3])?["answer"], j!(j));
    }
    let mut deep = j!(["indeterminate"]);
    for _ in 0..8 {
        deep = j!(["plus", deep, ["indeterminate"]]);
    }
    let mut wide = j!(["indeterminate"]);
    for _ in 0..7 {
        wide = j!(["times", wide, wide]);
    }
    let mut many = j!(["rings", residues(1), ["subset", 0]]);
    many.as_array_mut().unwrap().extend(vec![j!(["order"]); 17]);
    let r = residues(2);
    let mut ragged = r.clone();
    ragged[3][2] = j!(["row", 1]);
    let mut outside = r.clone();
    outside[4][1][2] = j!(2);
    let mut wrong_zero = r.clone();
    wrong_zero[1] = j!(-1);
    let mut wrong_one = r.clone();
    wrong_one[2] = j!(["add", 0, 1]);
    let mut asymmetric = r.clone();
    asymmetric[4] = j!(["multiplication", ["row", 0, 0]]);
    let q = |a: V| j!(["rings", r, ["subset", 0], a]);
    for e in [
        j!(["rings"]),
        many,
        j!(["rings", residues(0), ["subset"]]),
        j!(["rings", residues(9), ["subset", 0]]),
        j!(["rings", ragged, ["subset", 0]]),
        j!(["rings", asymmetric, ["subset", 0]]),
        j!(["rings", outside, ["subset", 0]]),
        j!(["rings", wrong_zero, ["subset", 0]]),
        j!(["rings", wrong_one, ["subset", 0]]),
        j!(["rings", r, ["subset", 0, 2]]),
        j!(["rings", r, ["subset", 0, 0, 1]]),
        q(j!(["roots", deep, ["label", 1]])),
        q(j!(["roots", wide, ["label", 1]])),
        q(j!(["roots", ["label", ["var", "x"]], ["label", 1]])),
        q(j!(["roots", ["indeterminate"], ["times"]])),
        q(j!(["units", 0])),
        q(j!(["coset", "bad"])),
        q(j!(["open"])),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err(), "{e}");
    }
    Ok(())
}
