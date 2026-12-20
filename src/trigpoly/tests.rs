use super::*;
use crate::tests::{certify, example, reject_lean};

// Apply signed rotations to a unit vector using integer numerators.
fn rotate(i: i64, j: i64) -> (i64, i64, i64) {
    let (mut a, mut b, mut d) = (1, 0, 1);
    for (k, c, s, m) in [(i, 3, 4, 5), (j, 5, -12, 13)] {
        let t = s * k.signum();
        for _ in 0..k.abs() {
            (a, b, d) = (c * a - t * b, t * a + c * b, m * d);
        }
    }
    (a, b, d)
}

#[test]
fn signed_products_against_rotations() -> Result<()> {
    for i in -2..=2 {
        for j in -2..=2 {
            let (a, b, d) = rotate(i, j);
            let (c, s, e) = rotate(j, -i);
            for n in -2i64..=2 {
                let x = j!(["add", ["cos", i, j], ["mul", n, ["sin", i, j]]]);
                let y = j!(["add", ["sin", j, -i], ["cos", j, -i]]);
                let f = j!(["mul", x, y]);
                let g = j!(["mul", y, x]);
                let q = j!([
                    "trigpoly",
                    2,
                    f,
                    [
                        "evaluate",
                        ["circle", ["div", 3, 5], ["div", 4, 5]],
                        ["circle", ["div", 5, 13], ["div", -12, 13]]
                    ],
                    ["identity", g],
                    ["identity", ["add", g, ["sin", 5, 7]]],
                    ["offset", ["sub", g, ["div", n, 2]]],
                    ["offset", ["add", f, ["cos", 1, 2]]]
                ]);
                assert_eq!(
                    values(&q)?,
                    vec![
                        Fraction::new(((a + n * b) * (s + c)).into(), (d * e).into()),
                        Some(whole(1)),
                        Some(whole(0)),
                        Fraction::new(n.into(), 2.into()),
                        None
                    ],
                    "{q}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn addition_partiality_and_tampering() -> Result<()> {
    let a = j!(["cos", 1, -1]);
    let b = j!([
        "add",
        ["mul", ["cos", 1, 0], ["cos", 0, 1]],
        ["mul", ["sin", 1, 0], ["sin", 0, 1]]
    ]);
    let bad = j!(["div", 1, 0]);
    let x = j!(["sin", 1]);
    let ps = vec![
        j!({"where":["trigpoly",2,a,["identity",b]],"ask":"unique"}),
        j!({"where":["trigpoly",2,a,["identity",["cos",1,1]],["offset",["sub",b,["div",1,2]]],
            ["evaluate",["circle",["div",3,5],["div",4,5]],["circle",0,-1]],
            ["offset",0],["identity",bad]],"ask":"all"}),
        j!({"where":["trigpoly",1,x,["evaluate",["circle",0,0]],["evaluate",["circle",1,bad]],
            ["offset",["cos",1]]],"ask":"one"}),
        j!({"where":["trigpoly",0,["pow",["sin"],0],["identity",["cos"]],["evaluate"]],"ask":"unique"}),
        j!({"where":["trigpoly",0,["pow",bad,0],["identity",1]],"ask":"count"}),
        j!({"where":["trigpoly",1,["sin",-3],["identity",["sub",["mul",4,["pow",x,3]],["mul",3,x]]]],"ask":"unique"}),
        j!({"where":["trigpoly",1,["cos",1],["evaluate",["circle",-1,0]],
            ["evaluate",["circle",0,1]]],"ask":"prove-le","bound":-1}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([1, 1]));
    assert_eq!(bs[1]["answer"], j!([[0, 1], [1, 2], [-4, 5]]));
    assert_eq!(bs[2]["refutation"], j!(["empty"]));
    assert_eq!(bs[3]["answer"], j!([1, 1]));
    assert_eq!(bs[4]["answer"], 0);
    assert_eq!(bs[5]["answer"], j!([1, 1]));
    assert_eq!(bs[6]["refutation"], j!(["counterexample", [0, 1]]));
    let mut altered = bs[0].clone();
    altered["answer"] = j!([0, 1]);
    let proof = verify::prepare(&ps[0], altered, Judgment::Validity, 0)?;
    reject_lean(&proof.code, &proof.targets);
    let fidelity = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(
        &fidelity
            .code
            .replacen("TrigIdentity.Expr.cos", "TrigIdentity.Expr.sin", 1),
        &fidelity.targets,
    );
    Ok(())
}

#[test]
fn syntax_and_limits() -> Result<()> {
    let grid = family::expand(&example("trigpoly"))?;
    assert_eq!(grid.len(), 24);
    for p in &grid {
        assert_eq!(language::parse(&language::render(p)?)?, *p);
    }
    for (ps, count) in grid.chunks(8).zip([0, 1, 2]) {
        assert_eq!(generate::propose(&ps[3])?["answer"], count);
    }
    let huge = value(10i128.pow(30));
    let high = j!([
        "trigpoly",
        1,
        ["sin", huge],
        ["identity", ["neg", ["sin", value(-10i128.pow(30))]]]
    ]);
    assert_eq!(values(&high)?, vec![Some(whole(1))]);
    let x = j!(["sin", 1]);
    let mut deep = x.clone();
    for _ in 0..10 {
        deep = j!(["neg", deep]);
    }
    let mut many = j!(["trigpoly", 1, 0]);
    for _ in 0..65 {
        many.as_array_mut().unwrap().push(j!(["identity", 0]));
    }
    let mut costly = j!(["trigpoly", 1, ["cos", 40]]);
    for _ in 0..52 {
        costly
            .as_array_mut()
            .unwrap()
            .push(j!(["evaluate", ["circle", 0, 1]]));
    }
    for invalid in [
        costly,
        j!(["trigpoly"]),
        j!(["trigpoly", 9, 0]),
        j!(["trigpoly", param(0), 0]),
        j!(["trigpoly", 1, ["cos"]]),
        j!(["trigpoly", 1, ["sin", param(0)]]),
        j!(["trigpoly", 1, ["cos", value(10i128.pow(30) + 1)]]),
        j!(["trigpoly", 1, ["div", 1, x]]),
        j!(["trigpoly", 1, ["pow", x, -1]]),
        j!(["trigpoly", 1, ["pow", x, param(0)]]),
        j!(["trigpoly", 1, ["pow", 1, 33]]),
        j!(["trigpoly", 1, ["pow", ["pow", 1, 16], 16]]),
        j!(["trigpoly", 1, ["pow", x, 24]]),
        j!(["trigpoly", 1, ["pow", ["add", x, 1], 16]]),
        j!(["trigpoly", 1, deep]),
        j!(["trigpoly", 1, x, ["identity", x, x]]),
        j!(["trigpoly", 1, x, ["offset"]]),
        j!(["trigpoly", 1, x, ["evaluate"]]),
        j!(["trigpoly", 1, x, ["evaluate", ["circle", 1]]]),
        j!(["trigpoly", 1, x, ["evaluate", ["circle", 1, x]]]),
        j!(["trigpoly", 1, ["cos", huge], ["evaluate", ["circle", 1, 0]]]),
        j!([
            "trigpoly",
            1,
            ["cos", 20],
            ["evaluate", ["circle", ["div", 3, 5], ["div", 4, 5]]]
        ]),
        j!(["trigpoly", 1, x, ["unknown"]]),
        many,
    ] {
        assert!(raw(&invalid).is_err(), "{invalid}");
        assert!(reading(&invalid).is_err(), "{invalid}");
        assert!(values(&invalid).is_err(), "{invalid}");
    }
    Ok(())
}
