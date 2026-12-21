use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn whole(x: i64) -> Option<Fraction> {
    Some(Fraction(x.into(), Z::one()))
}

#[test]
fn direct_products() -> Result<()> {
    // All cuts lie on the integer lattice. Every open unit interval
    // has constant sign, checked here by direct powers at its midpoint.
    for a in -2..=2i64 {
        for b in -2..=2i64 {
            for c in -1..=1i64 {
                for n in 1..=3u32 {
                    for tag in [
                        "zero",
                        "nonzero",
                        "positive",
                        "negative",
                        "nonnegative",
                        "nonpositive",
                    ] {
                        let p = j!([
                            tag,
                            c,
                            ["roots", ["root", a, n], ["root", 1, 2]],
                            ["roots", ["root", b, 3]]
                        ]);
                        let r = j!(["and", ["atleast", -3], ["below", 3]]);
                        let e = j!([
                            "signs",
                            p,
                            ["possible", r],
                            ["every", r],
                            ["infimum", r],
                            ["supremum", r],
                            ["least", r],
                            ["greatest", r]
                        ]);
                        let mut hits = vec![];
                        for x in -6..6i64 {
                            let den = (x - 2 * b).pow(3);
                            let num = c * (x - 2 * a).pow(n) * (x - 2).pow(2);
                            if den == 0 {
                                continue;
                            }
                            let y = num * den;
                            if match tag {
                                "zero" => y == 0,
                                "nonzero" => y != 0,
                                "positive" => y > 0,
                                "negative" => y < 0,
                                "nonnegative" => y >= 0,
                                _ => y <= 0,
                            } {
                                hits.push(x);
                            }
                        }
                        let lo = hits.first().copied();
                        let hi = hits.last().copied();
                        let attained = |x: i64| if x % 2 == 0 { whole(x / 2) } else { None };
                        assert_eq!(
                            values(&e)?,
                            vec![
                                whole(i64::from(!hits.is_empty())),
                                whole(i64::from(hits.len() == 12)),
                                lo.and_then(|x| whole(x.div_euclid(2))),
                                hi.and_then(|x| whole(-(-x).div_euclid(2))),
                                lo.and_then(attained),
                                hi.and_then(attained)
                            ],
                            "{e}"
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let n = 10i128.pow(30);
    let half = j!(["div", 1, 2]);
    let hole = j!([
        "nonnegative",
        1,
        ["roots", ["root", half, 1]],
        ["roots", ["root", half, 1]]
    ]);
    let undef = j!(["div", 1, 0]);
    let ps = vec![
        j!({"where":["signs",hole,["least",["atleast",half]]],"ask":"unique"}),
        j!({"where":["signs",hole,["infimum",["atleast",half]]],"ask":"unique"}),
        j!({"where":["signs",hole,["every",["line"]],["possible",["at",half]]],"ask":"unique"}),
        j!({"where":["signs",["negative",-1,["roots",["root",3,n-1]],["roots",["root",-4,n]]],["supremum",["line"]],["least",["line"]],["infimum",["line"]]],"ask":"all"}),
        j!({"where":["signs",["or",["at",1],["and",["above",2],["below",4]]],["least",["line"]],["greatest",["line"]],["supremum",["line"]],["every",["not",["line"]]]],"ask":"all"}),
        j!({"where":["signs",["or",["line"],["above",undef]],["possible",["line"]]],"ask":"one"}),
        j!({"where":["signs",["positive",1,["roots"],["roots"]],["possible",["at",undef]],["every",["line"]]],"ask":"unique"}),
        j!({"where":["signs",["zero",0,["roots"],["roots",["root",0,2]]],["every",["nonzero",1,["roots",["root",0,2]],["roots"]]]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["refutation"], j!(["empty"]));
    assert_eq!(bs[1]["answer"], j!([1, 2]));
    assert_eq!(bs[2]["answer"], j!([0, 1]));
    assert_eq!(bs[3]["answer"], j!([[3, 1]]));
    assert_eq!(bs[4]["answer"], j!([[4, 1], [1, 1]]));
    assert_eq!(bs[5]["refutation"], j!(["empty"]));
    assert_eq!(bs[6]["answer"], j!([1, 1]));
    assert_eq!(bs[7]["answer"], j!([1, 1]));
    let mut altered = bs[1].clone();
    altered["answer"] = j!([1, 3]);
    let c = verify::prepare(&ps[1], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[1], bs[1].clone(), Judgment::Fidelity, 0)?;
    let wrong = c
        .code
        .replacen("SignChart.ratio .ge", "SignChart.ratio .lt", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    let family = family::expand(&example("signs"))?;
    for (i, n) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&family[8 * i + 3])?["answer"], j!(n));
    }
    let test = j!(["possible", ["line"]]);
    let mut deep = j!(["line"]);
    for _ in 0..8 {
        deep = j!(["not", deep]);
    }
    for p in [
        deep,
        j!(["line", 0]),
        j!(["at", "bad"]),
        j!(["or", ["line"]]),
        j!(["negative", 1, ["values"], ["roots"]]),
        j!(["zero", 1, ["roots", ["root", 0, 0]], ["roots"]]),
        j!(["zero", 1, ["roots", ["root", 0, -1]], ["roots"]]),
        j!(["zero", 1, ["roots", ["root", 0, ["add", 1, 1]]], ["roots"]]),
        j!([
            "positive",
            1,
            ["roots", ["root", 0, 10i128.pow(30) + 1]],
            ["roots"]
        ]),
        j!(["negative", 1, ["roots", ["root", 0]], ["roots"]]),
        j!(["negative", 1, ["roots"], ["roots", ["root", 0, "$n"]]]),
    ] {
        assert!(propose(&j!({"where":["signs",p,test],"ask":"all"})).is_err())
    }
    for q in [
        j!(["unknown", ["line"]]),
        j!(["possible"]),
        j!(["least", 1]),
        j!(["every", ["line"], 0]),
    ] {
        assert!(raw(&j!(["signs", ["line"], q])).is_err());
    }
    let mut e = j!(["signs", ["line"]]);
    e.as_array_mut().unwrap().extend(vec![test.clone(); 16]);
    raw(&e)?;
    e.as_array_mut().unwrap().push(test.clone());
    assert!(raw(&e).is_err());
    let mut roots = j!(["roots"]);
    roots
        .as_array_mut()
        .unwrap()
        .extend(vec![j!(["root", 1, 1]); 21]);
    raw(&j!(["signs", ["zero", 1, roots, ["roots"]], test]))?;
    roots.as_array_mut().unwrap().push(j!(["root", 2, 1]));
    assert!(raw(&j!(["signs", ["zero", 1, roots, ["roots"]], test])).is_err());
    Ok(())
}
