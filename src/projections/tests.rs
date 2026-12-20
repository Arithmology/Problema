use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn whole(n: i64) -> Option<Fraction> {
    Some(Fraction(n.into(), Z::one()))
}

#[test]
fn guarded_direct_oracle() -> Result<()> {
    // The guard makes enumeration an independent oracle. Compare y+a*t+1/2
    // with -t+b/2 using doubled integers, for every integer t in [-5,5].
    let points = j!(["among", ["values", -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5]]);
    let range = j!(["and", ["le", -2, ["bound", 0]], ["le", ["bound", 0], 2]]);
    for a in -2..=2i64 {
        for b in -3..=3i64 {
            for cmp in ["le", "gt", "ge", "lt", "eq", "ne"] {
                let check = j!([
                    cmp,
                    ["offset", 0, a, ["div", 1, 2]],
                    ["affine", -1, ["div", b, 2]]
                ]);
                for all in [true, false] {
                    let p = if all {
                        j!(["forall", ["implies", range, check]])
                    } else {
                        j!(["exists", ["and", range, check]])
                    };
                    let want: Vec<_> = (-5..=5)
                        .map(|t| {
                            let f = |y| {
                                let (left, right) = (2 * (y + a * t) + 1, b - 2 * t);
                                match cmp {
                                    "le" => left <= right,
                                    "gt" => left > right,
                                    "ge" => left >= right,
                                    "lt" => left < right,
                                    "eq" => left == right,
                                    _ => left != right,
                                }
                            };
                            let keep = if all {
                                (-2..=2).all(f)
                            } else {
                                (-2..=2).any(f)
                            };
                            if keep { whole(t) } else { None }
                        })
                        .collect();
                    assert_eq!(values(&j!(["projections", p, points]))?, want, "{p}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn alternating_and_infinite() -> Result<()> {
    for n in -4..=4i64 {
        // For each unbounded z, choose an integer y in [z+t,z+n].
        let p = j!([
            "forall",
            [
                "exists",
                [
                    "and",
                    ["le", ["offset", 1, 1, 0], ["bound", 0]],
                    ["le", ["bound", 0], ["offset", 1, 0, n]]
                ]
            ]
        ]);
        assert_eq!(
            values(&j!([
                "projections",
                p,
                ["least"],
                ["greatest"],
                ["size"],
                ["above", ["div", -1, 2]],
                ["below", ["div", -1, 2]],
                ["possible"],
                ["necessary"]
            ]))?,
            vec![
                None,
                whole(n),
                None,
                if n >= 0 { whole(0) } else { None },
                whole(n.min(-1)),
                whole(1),
                whole(0)
            ]
        );
        // The opposite quantifier order leaves no possible constant y.
        assert_eq!(
            values(&j!([
                "projections",
                ["exists", ["forall", p[1][1]]],
                ["possible"],
                ["size"],
                ["greatest"],
                ["least"]
            ]))?,
            vec![whole(0), whole(0), None, None]
        );
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let n = 10i128.pow(30);
    let either = j!(["or", ["lt", ["axis"], -1], ["ge", ["axis"], 2]]);
    let ps = vec![
        j!({"where":["projections",["forall",["exists",["and",
            ["le",["offset",1,1,0],["bound",0]],
            ["le",["bound",0],["offset",1,0,-3]]]]],["greatest"]],"ask":"unique"}),
        j!({"where":["projections",["exists",["and",["ge",["bound",0],["axis"]],
            ["and",["le",["bound",0],n],["ge",["axis"],-n]]]],["size"]],"ask":"unique"}),
        j!({"where":["projections",either,["least"],["greatest"],["size"],
            ["above",["div",-1,2]],["below",0]],"ask":"all"}),
        j!({"where":["projections",["forall",["implies",["lt",["bound",0],1],
            ["le",["bound",0],["axis"]]]],["among",["values",-1,0,["div",1,2],["div",1,0],3]]],"ask":"all"}),
        j!({"where":["projections",["not",["le",["axis"],["div",1,0]]],["possible"]],"ask":"one"}),
        j!({"where":["projections",["eq",["affine",["div",1,2],1],2],["size"]],"ask":"one"}),
        j!({"where":["projections",["exists",["ne",["bound",0],["axis"]]],
            ["necessary"],["possible"],["size"]],"ask":"unique"}),
        j!({"where":["projections",["exists",["eq",["bound",0],["div",1,2]]],
            ["possible"],["size"]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([-3, 1]));
    assert_eq!(bs[1]["answer"], j!([value(2 * n + 1), 1]));
    assert_eq!(bs[2]["answer"], j!([[2, 1], [-2, 1]]));
    assert_eq!(bs[3]["answer"], j!([[0, 1], [3, 1]]));
    assert_eq!(bs[4]["refutation"], j!(["empty"]));
    assert_eq!(bs[5]["refutation"], j!(["empty"]));
    assert_eq!(bs[6]["answer"], j!([1, 1]));
    assert_eq!(bs[7]["answer"], j!([0, 1]));
    let mut wrong = bs[0].clone();
    wrong["answer"] = j!([-2, 1]);
    let c = verify::prepare(&ps[0], wrong, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    let altered = c
        .code
        .replacen("IntProjection.Formula.univ", "IntProjection.Formula.ex", 1);
    assert_ne!(altered, c.code);
    reject_lean(&altered, &c.targets);
    Ok(())
}

#[test]
fn examples_and_limits() -> Result<()> {
    let family = family::expand(&example("projections"))?;
    for (i, n) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&family[8 * i + 3])?["answer"], j!(n));
    }
    let atom = j!(["lt", ["axis"], 0]);
    let mut deep = atom.clone();
    let mut big = j!(["ne", ["axis"], 0]);
    for _ in 0..12 {
        deep = j!(["exists", deep]);
        big = j!(["and", big, ["ne", ["axis"], 0]]);
    }
    let mut qs = vec![j!("projections"), atom.clone()];
    qs.extend(vec![j!(["least"]); 16]);
    raw(&V::Array(qs.clone()))?;
    qs.push(j!(["greatest"]));
    for e in [
        j!(["projections"]),
        j!(["projections", ["exists", ["lt", ["bound", 1], 0]]]),
        j!(["projections", ["forall", ["lt", ["offset", -1, 1, 2], 0]]]),
        j!(["projections", ["exists", ["le", ["bound", param(0)], 0]]]),
        j!(["projections", ["eq", ["affine", 2], 0]]),
        j!(["projections", ["eq", ["axis", 0], 0]]),
        j!(["projections", ["or", atom]]),
        j!(["projections", ["xor", atom, atom]]),
        j!(["projections", deep]),
        j!(["projections", big]),
        j!(["projections", atom, ["above"]]),
        j!(["projections", atom, ["among", ["axis"]]]),
        j!(["projections", atom, ["unknown"]]),
        V::Array(qs),
    ] {
        assert!(
            raw(&e).is_err() && reading(&e).is_err() && values(&e).is_err(),
            "{e}"
        );
    }
    Ok(())
}
