use super::*;
use crate::tests::{certify, example, reject_lean};

#[test]
fn binomial_oracle() -> Result<()> {
    for a in -2i64..=2 {
        for b in -2i64..=2 {
            for n in 0..=5u32 {
                let x = j!(["mul", ["div", a, 2], ["monomial", 1, 0]]);
                let y = j!(["mul", ["div", b, 2], ["monomial", 0, 1]]);
                let p = j!(["pow", ["add", x, y], n]);
                let mut e = j!([
                    "polynomial",
                    2,
                    p,
                    ["evaluate", 2, -1],
                    ["identity", ["pow", ["add", y, x], n]],
                    ["identity", ["add", p, ["monomial", n + 1, 0]]],
                    ["coefficient", n + 1, 0]
                ]);
                let scaled = |v: i64| Fraction::new(v.into(), (1i64 << n).into());
                let mut want = vec![
                    scaled((2 * a - b).pow(n)),
                    scaled(1 << n),
                    scaled(0),
                    scaled(0),
                ];
                let mut choose = 1;
                let mut nonzero = Set::new();
                for i in 0..=n {
                    e.as_array_mut()
                        .unwrap()
                        .push(j!(["coefficient", i, n - i]));
                    let c = choose * a.pow(i) * b.pow(n - i);
                    if c != 0 {
                        nonzero.insert(scaled(c));
                    }
                    want.push(scaled(c));
                    choose = choose * i64::from(n - i) / i64::from(i + 1);
                }
                e.as_array_mut().unwrap().push(j!(["coefficients"]));
                want.extend(nonzero);
                assert_eq!(values(&e)?, want, "{e}");
            }
        }
    }
    Ok(())
}

#[test]
fn proofs_and_partial_values() -> Result<()> {
    let bad = j!(["div", 1, 0]);
    let x = j!(["monomial", 1, 0]);
    let y = j!(["monomial", 0, 1]);
    let diff = j!(["mul", ["sub", x, y], ["add", y, x]]);
    let square = j!(["add", ["pow", x, 2], ["neg", ["pow", y, 2]]]);
    let ps = vec![
        j!({"where":["polynomial",2,diff,["identity",square]],"ask":"unique"}),
        j!({"where":["polynomial",2,diff,["coefficients"],["coefficient",1,1],
            ["evaluate",["div",1,-2],1],["evaluate",0,bad],["identity",bad]],"ask":"all"}),
        j!({"where":["polynomial",2,["sub",diff,square],["coefficients"]],"ask":"one"}),
        j!({"where":["polynomial",0,["pow",0,0],["evaluate"],["coefficient"],
            ["identity",["monomial"]]],"ask":"unique"}),
        j!({"where":["polynomial",0,["pow",bad,0],["evaluate"]],"ask":"count"}),
        j!({"where":["polynomial",2,["sub",x,y],["identity",0],["evaluate",0,0]],"ask":"unique"}),
        j!({"where":["polynomial",2,["sub",x,y],["evaluate",["when",["gt",1,0],3],-1]],
           "ask":"prove-le","bound":3}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([1, 1]));
    assert_eq!(bs[1]["answer"], j!([[-1, 1], [1, 1], [0, 1], [-3, 4]]));
    assert_eq!(bs[2]["refutation"], j!(["empty"]));
    assert_eq!(bs[3]["answer"], j!([1, 1]));
    assert_eq!(bs[4]["answer"], 0);
    assert_eq!(bs[5]["answer"], j!([0, 1]));
    assert_eq!(bs[6]["refutation"], j!(["counterexample", [4, 1]]));
    let mut altered = bs[0].clone();
    altered["answer"] = j!([0, 1]);
    let proof = verify::prepare(&ps[0], altered, Judgment::Validity, 0)?;
    reject_lean(&proof.code, &proof.targets);
    let fidelity = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(
        &fidelity
            .code
            .replacen("Polynomial.Expr.sub", "Polynomial.Expr.add", 1),
        &fidelity.targets,
    );
    Ok(())
}

#[test]
fn interfaces_and_limits() -> Result<()> {
    let grid = family::expand(&example("polynomial"))?;
    assert_eq!(grid.len(), 24);
    for p in &grid {
        assert_eq!(language::parse(&language::render(p)?)?, *p);
    }
    for (p, c) in grid.chunks(8).zip([0, 1, 3]) {
        assert_eq!(generate::propose(&p[3])?["answer"], c);
    }
    let x = j!(["monomial", 1]);
    let sum = j!(["add", x, 1]);
    let power = |k| j!(["polynomial", 1, ["pow", sum, k], ["coefficients"]]);
    let mut deep = x.clone();
    for _ in 0..10 {
        deep = j!(["neg", deep]);
    }
    let many = j!([
        "polynomial",
        1,
        ["pow", sum, 63],
        ["coefficients"],
        ["coefficient", 0]
    ]);
    for invalid in [
        j!(["polynomial"]),
        j!(["polynomial", 9, 1]),
        j!(["polynomial", param(0), 0]),
        j!(["polynomial", 1, deep]),
        j!(["polynomial", 1, ["monomial", 0, 1]]),
        j!(["polynomial", 1, ["monomial", -1]]),
        j!(["polynomial", 1, ["mul", x, ["monomial", 64]]]),
        j!(["polynomial", 1, ["pow", x, param(0)]]),
        j!(["polynomial", 1, ["pow", x, 65]]),
        j!(["polynomial", 1, ["pow", ["pow", 2, 16], 16]]),
        power(64),
        many,
        j!(["polynomial", 1, ["div", 1, x]]),
        j!(["polynomial", 1, ["add", x]]),
        j!(["polynomial", 1, 1, ["evaluate"]]),
        j!(["polynomial", 1, 1, ["identity", x, x]]),
        j!(["polynomial", 1, 1, ["coefficient", param(0)]]),
        j!(["polynomial", 1, 1, ["coefficients", 0]]),
        j!(["polynomial", 1, x, ["unknown"]]),
        j!(["polynomial", 1, x, ["evaluate", x]]),
    ] {
        assert!(raw(&invalid).is_err(), "{invalid}");
        assert!(reading(&invalid).is_err(), "{invalid}");
        assert!(values(&invalid).is_err(), "{invalid}");
    }
    assert_eq!(values(&power(63))?.len(), 32);
    let e = j!([
        "polynomial",
        8,
        ["monomial", 0, 0, 0, 0, 0, 0, 0, 64],
        ["evaluate", 0, 0, 0, 0, 0, 0, 0, -1]
    ]);
    assert_eq!(values(&e)?, vec![Some(integer_ratio(1))]);
    Ok(())
}
