use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

// Interpolate the original function at two integer samples per cell.
// This does not use slope jumps, common denominators or a sweep.
fn oracle(f: impl Fn(i64) -> i64, y: i64) -> Vec<Option<Fraction>> {
    let q = |x: i64| Fraction(x.into(), Z::one());
    let mut points = vec![];
    let mut starts = vec![];
    let mut ends = vec![];
    let mut flat = [false; 3];
    for (i, (lo, hi, x)) in [
        (None, Some(-2), -3),
        (Some(-2), Some(1), -2),
        (Some(1), None, 1),
    ]
    .into_iter()
    .enumerate()
    {
        let d = f(x + 1) - f(x);
        if d == 0 {
            if f(x) == y {
                flat[i] = true;
                starts.extend(lo.map(q));
                ends.extend(hi.map(q));
            }
        } else {
            let r = Fraction::new((x * d + y - f(x)).into(), d.into()).unwrap();
            if lo.is_none_or(|a| q(a) <= r) && hi.is_none_or(|b| r <= q(b)) {
                points.push(r);
            }
        }
    }
    let any = flat.contains(&true);
    let mut out = if any { vec![] } else { points.clone() };
    out.extend(points);
    out.extend(starts);
    out.extend(ends);
    out.extend([any, flat[0], flat[2]].map(|b| q(i64::from(b))));
    out.into_iter().map(Some).collect()
}

#[test]
fn interpolation() -> Result<()> {
    for a in -2..=2i64 {
        for w in -1..=1 {
            for l in -1..=1 {
                for r in -1..=1 {
                    for y in -3..=3 {
                        let f = |x: i64| {
                            a * x + 1 + w * (x - 1).abs() + (if x <= -2 { l } else { r }) * (x + 2)
                                - (x + 2).abs()
                        };
                        let e = j!([
                            "piecewise",
                            a,
                            1,
                            [
                                "knots",
                                ["absolute", w, 1],
                                ["bend", l, -2, r],
                                ["absolute", -1, -2]
                            ],
                            ["roots", y],
                            ["points", y],
                            ["starts", y],
                            ["ends", y],
                            ["flat", y],
                            ["lefttail", y],
                            ["righttail", y]
                        ]);
                        assert_eq!(values(&e)?, oracle(f, y), "{e}");
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let w = j!([
        "knots",
        ["absolute", 1, 2],
        ["absolute", 1, 0],
        ["bend", 0, 3, -4]
    ]);
    let ps = vec![
        j!({"where":["piecewise",["div",1,2],["div",-1,3],["knots",["absolute",["div",3,2],["div",1,2]]],["roots",["div",1,6]]],"ask":"all"}),
        j!({"where":["piecewise",0,0,w,["roots",2]],"ask":"one"}),
        j!({"where":["piecewise",0,0,w,["points",2]],"ask":"all"}),
        j!({"where":["piecewise",0,1,["knots"],["starts",1],["ends",1],["flat",1],["righttail",1],["lefttail",1]],"ask":"unique"}),
        j!({"where":["piecewise",1,0,["knots",["absolute",0,["div",1,0]]],["flat",0]],"ask":"one"}),
        j!({"where":["piecewise",0,0,["knots",["bend",0,-2,1],["bend",0,-2,-1],["absolute",0,1]],["starts",0],["ends",0],["roots",0]],"ask":"all"}),
        j!({"where":["piecewise",1,1,["knots"],["roots",["when",["lt",1,0],2]],["roots",["div",1,2]]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([[1, 4], [5, 8]]));
    assert_eq!(bs[1]["refutation"], j!(["empty"]));
    assert_eq!(bs[2]["answer"], j!([[0, 1], [2, 1], [4, 1]]));
    assert_eq!(bs[3]["answer"], j!([1, 1]));
    assert_eq!(bs[4]["refutation"], j!(["empty"]));
    assert_eq!(bs[5]["answer"], j!([[-2, 1], [1, 1]]));
    assert_eq!(bs[6]["answer"], j!([-1, 2]));
    let mut fake = bs[6].clone();
    fake["answer"] = j!([1, 2]);
    let c = verify::prepare(&ps[6], fake, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[2], bs[2].clone(), Judgment::Fidelity, 0)?;
    let wrong = c.code.replacen(".points,", ".roots,", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn boundaries() -> Result<()> {
    for (i, p) in family::expand(&example("piecewise"))?.iter().enumerate() {
        assert_eq!(language::parse(&language::render(p)?)?, *p);
        if i % 8 == 3 {
            assert_eq!(propose(p)?["answer"], j!(i / 8));
        }
    }
    for e in [
        j!(["piecewise", 1, 2]),
        j!(["piecewise", 1, 2, ["values"]]),
        j!(["piecewise", 1, 2, ["knots", ["absolute", 1]]]),
        j!(["piecewise", 1, 2, ["knots", ["bend", 1, 1, 1, 1]]]),
        j!(["piecewise", 1, 2, ["knots", ["bend", true, 1, 2]]]),
        j!(["piecewise", 1, 2, ["knots", ["root", 1, 1]]]),
        j!(["piecewise", 1, 2, ["knots"], ["roots", 2, 3]]),
        j!(["piecewise", 1, 2, ["knots"], ["roots", ["div", 1]]]),
        j!(["piecewise", 1, 2, ["knots"], ["inject)", 1]]),
    ] {
        assert!(raw(&e).is_err(), "{e}");
    }
    let mut e = j!(["piecewise", 1, 0, ["knots"]]);
    let push = |v: &mut V, x| v.as_array_mut().unwrap().push(x);
    for _ in 0..32 {
        push(&mut e, j!(["roots", 0]));
    }
    push(&mut e[3], j!(["absolute", 0, 0]));
    raw(&e)?;
    push(&mut e[3], j!(["absolute", 0, 1]));
    assert!(raw(&e).is_err());
    let mut e = j!(["piecewise", 1, 0, ["knots"], ["roots", 0]]);
    for i in 0..16 {
        push(&mut e[3], j!(["absolute", 0, i]));
    }
    raw(&e)?;
    assert_eq!(fractions::values(&e)?, vec![Fraction(Z::zero(), Z::one())]);
    push(&mut e[3], j!(["absolute", 0, 16]));
    assert!(raw(&e).is_err());
    let mut deep = j!(1);
    for _ in 0..12 {
        deep = j!(["neg", deep]);
    }
    assert!(raw(&j!(["piecewise", deep, 0, ["knots"]])).is_err());
    Ok(())
}
