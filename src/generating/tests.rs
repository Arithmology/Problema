use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

// Choose positions in a subset, then enumerate ordered tilings of the
// remaining length. This expands every term, with no coefficient table.
fn tilings(n: i32, a: i64, b: i64) -> i64 {
    match n {
        ..0 => 0,
        0 => 1,
        _ => a * tilings(n - 1, a, b) + b * tilings(n - 2, a, b),
    }
}

#[test]
fn series_against_subsets_and_tilings() -> Result<()> {
    for k in 0..=4 {
        for a in [-2, 0, 1] {
            for b in [-1, 0, 2] {
                for c in [-1i64, 1, 3] {
                    let e = j!([
                        "generating",
                        [
                            "mul",
                            ["pow", ["series", 1, ["div", c, 2]], k],
                            ["div", ["series", -3], ["series", -3, 3 * a, 3 * b]]
                        ],
                        ["coefficients", 0, 1, 2, 3, 4, 5, 6, 7]
                    ]);
                    raw(&e)?;
                    for (n, result) in values(&e)?.iter().enumerate() {
                        let sum = (0u32..1 << k)
                            .map(|s| {
                                let j = s.count_ones();
                                c.pow(j) * 2i64.pow(k - j) * tilings(n as i32 - j as i32, a, b)
                            })
                            .sum::<i64>();
                        assert_eq!(
                            *result,
                            Fraction::new(sum.into(), Z::one() << k),
                            "{e}, degree {n}"
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn verified_coefficients() -> Result<()> {
    let mut ps = family::expand(&example("generating"))?
        .into_iter()
        .filter(|p| p["ask"] == "all")
        .collect::<Vec<_>>();
    ps.extend([
        j!({"where":["generating",["div",["sub",["pow",["series",1,1],3],["series",1]],
            ["add",["series",1],["div",["series",0,2],["series",1,-1]]]],
            ["coefficients",0,1,2,3,4]],"ask":"all"}),
        j!({"where":["generating",["mul",["series",["div",-1,2],1],
            ["div",["series",1],["series",1,-1]]],
            ["coefficients",4,0,2,2]],"ask":"all"}),
        j!({"where":["generating",["pow",["series",1,["when",["eq",0,1],2]],0],
            ["coefficients",0]],"ask":"unique"}),
        j!({"where":["generating",["pow",["series"],0],["coefficients",0]],"ask":"unique"}),
        j!({"where":["generating",["series",1],["coefficients"]],"ask":"count"}),
        j!({"where":["generating",["div",["series",0,1],["series",0,1]],
            ["coefficients",1]],"ask":"one"}),
        j!({"where":["generating",["series",1],["coefficients",0,5]],
            "ask":"prove-le","bound":["div",1,2]}),
    ]);
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([]));
    assert_eq!(bs[1]["answer"], j!([[1, 1]]));
    assert_eq!(bs[2]["answer"], j!([[1, 2], [1, 4], [1, 8]]));
    assert_eq!(
        bs[3]["answer"],
        j!([[0, 1], [3, 1], [-3, 1], [1, 1], [-2, 1]])
    );
    assert_eq!(bs[4]["answer"], j!([[-1, 2], [1, 2]]));
    assert_eq!(bs[5]["refutation"], j!(["empty"]));
    assert_eq!(bs[6]["answer"], j!([1, 1]));
    assert_eq!(bs[7]["answer"], 0);
    assert_eq!(bs[8]["refutation"], j!(["empty"]));
    assert_eq!(bs[9]["refutation"], j!(["counterexample", [1, 1]]));

    let mut bad = bs[2].clone();
    bad["answer"] = j!([[1, 2], [1, 4]]);
    let check = verify::prepare(&ps[2], bad, Judgment::Validity, 0)?;
    reject_lean(&check.code, &check.targets);
    let check = verify::prepare(&ps[3], bs[3].clone(), Judgment::Fidelity, 0)?;
    let changed = check
        .code
        .replacen("Generating.Expr.div", "Generating.Expr.mul", 1);
    assert_ne!(changed, check.code);
    reject_lean(&changed, &check.targets);
    Ok(())
}

#[test]
fn bounds_and_undefined_inputs() -> Result<()> {
    let expr = j!(["series", 1, 1]);
    let problem =
        |f: V, degree: V| j!({"where":["generating",f,["coefficients",degree]],"ask":"unique"});
    let tiling = j!(["div", ["series", 1], ["series", 1, -1, -1]]);
    assert_eq!(
        propose(&problem(tiling, j!(128)))?["answer"],
        j!([value("407305795904080553832073954"), 1])
    );
    assert_eq!(
        propose(&problem(j!(["pow", expr, 64]), j!(1)))?["answer"],
        j!([64, 1])
    );
    for index in [j!(-1), j!(129), j!(["add", 1, 1]), j!("$n"), param(0)] {
        assert!(raw(&problem(expr.clone(), index)["where"]).is_err());
    }
    let mut deep = expr.clone();
    for _ in 0..12 {
        deep = j!(["pow", deep, 1]);
    }
    let mut too_many = j!(["series"]);
    too_many.as_array_mut().unwrap().extend(vec![j!(1); 65]);
    for f in [
        deep,
        too_many,
        j!(["pow", expr, -1]),
        j!(["pow", expr, 65]),
        j!(["pow", ["pow", expr, 9], 8]),
        j!(["pow", expr, param(0)]),
        j!(["pow", 1, expr]),
        j!(["mul", expr]),
        j!(["div", expr, expr, expr]),
        j!(["series", ["var", "x"]]),
        j!(["series", ["div", 1]]),
        j!(["exp", expr]),
    ] {
        assert!(raw(&problem(f, j!(1))["where"]).is_err());
    }
    for q in [j!(["coefficients", -1]), j!(["series", 1]), j!([]), j!(0)] {
        assert!(raw(&j!(["generating", expr, q])).is_err());
    }
    let mut requests = j!(["coefficients"]);
    requests.as_array_mut().unwrap().extend(vec![j!(0); 64]);
    raw(&j!(["generating", expr, requests]))?;
    requests.as_array_mut().unwrap().push(j!(0));
    assert!(raw(&j!(["generating", expr, requests])).is_err());
    assert!(raw(&problem(j!(["pow", expr, 64]), j!(16))["where"]).is_err());
    let large = value(10i128.pow(30));
    let huge = j!(["div", ["series", 1], ["series", 1, large]]);
    assert!(propose(&problem(huge, j!(128))).is_err());
    Ok(())
}
