use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

#[test]
fn cubic_quadrature() -> Result<()> {
    // Simpson's rule is exact through degree three. Evaluate at both
    // endpoints and their midpoint, on a grid with spacing 1/12.
    for a in -4..=4i128 {
        for b in -5..=5i128 {
            for c in -2..=2i128 {
                let p = j!([
                    "values",
                    ["div", 7, 5],
                    ["div", -1, 5],
                    ["div", 3, 5],
                    ["div", c, 5]
                ]);
                let x = j!(["div", a, 2]);
                let y = j!(["div", b, 3]);
                let interval = j!(["integral", x, y, p]);
                let anchor = j!(["primitive", ["div", 4, 7], y, p]);
                let e = j!([
                    "integrals",
                    interval,
                    anchor,
                    ["add", interval, ["integral", y, x, p]],
                    ["sub", anchor, interval]
                ]);
                let sample = |u: i128| 7 * 12i128.pow(3) - u * 144 + 36 * u * u + c * u.pow(3);
                let quadrature =
                    |u: i128, v: i128| (v - u) * (sample(u) + 4 * sample((u + v) / 2) + sample(v));
                let d = 6 * 5 * 12i128.pow(4);
                let primitive =
                    |v: i128| Fraction::new((4 * d + 7 * quadrature(0, v)).into(), (7 * d).into());
                assert_eq!(
                    values(&e)?,
                    vec![
                        Fraction::new(quadrature(6 * a, 4 * b).into(), d.into()),
                        primitive(4 * b),
                        Fraction::new(0.into(), 1.into()),
                        primitive(6 * a)
                    ],
                    "{e}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let square = j!(["values", 0, 0, 1]);
    let forward = j!(["integral", -1, 2, square]);
    let reverse = j!(["integral", 2, -1, square]);
    let undefined = j!(["integral", 1, 1, ["values", ["div", 1, 0]]]);
    let ps = vec![
        j!({"where":["integrals",forward,reverse,["add",forward,reverse],undefined],"ask":"all"}),
        j!({"where":["integrals",["primitive",["div",1,3],["div",-1,2],square]],"ask":"unique"}),
        j!({"where":["integrals",["sub",forward,reverse],["integral",0,1,["values",6]]],"ask":"unique"}),
        j!({"where":["integrals",["add",forward,undefined],["primitive",["div",0,0],0,square]],"ask":"one"}),
        j!({"where":["integrals",["integral",2,3,["values"]],["primitive",0,3,["values"]],["integral",2,2,square]],"ask":"unique"}),
        j!({"where":["integrals",["integral",["div",-1,3],["div",2,3],["values",0,["div",1,2]]]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([[3, 1], [-3, 1], [0, 1]]));
    assert_eq!(bs[1]["answer"], j!([7, 24]));
    assert_eq!(bs[2]["answer"], j!([6, 1]));
    assert_eq!(bs[3]["refutation"], j!(["empty"]));
    assert_eq!(bs[4]["answer"], j!([0, 1]));
    assert_eq!(bs[5]["answer"], j!([1, 12]));
    let mut altered = bs[1].clone();
    altered["answer"] = j!([1, 3]);
    let c = verify::prepare(&ps[1], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[2], bs[2].clone(), Judgment::Fidelity, 0)?;
    let wrong = c.code.replacen("(.sub ", "(.add ", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    let family = family::expand(&example("integrals"))?;
    for (i, count) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&family[8 * i + 3])?["answer"], j!(count));
    }
    let unit = j!(["integral", 0, 1, ["values", 1]]);
    let mut deep = unit.clone();
    for _ in 0..8 {
        deep = j!(["add", deep, unit]);
    }
    let mut cs = j!(["values"]);
    cs.as_array_mut().unwrap().extend(vec![j!(0); 31]);
    cs.as_array_mut().unwrap().push(j!(32));
    let full = j!(["integrals", ["integral", -1, 2, cs]]);
    raw(&full)?;
    assert_eq!(
        values(&full)?,
        vec![Fraction::new(u32::MAX.into(), 1.into())]
    );
    let big = 10i128.pow(30);
    let power = j!([
        "integrals",
        ["integral", 0, ["mul", big, ["mul", big, big]], cs]
    ]);
    raw(&power)?;
    assert!(values(&power).is_err());
    let mut long = cs.clone();
    long.as_array_mut().unwrap().push(j!(1));
    for q in [
        j!(["integral", 0, 1, long]),
        j!(["integral", ["div", 1, 2], ["div", 1, ["mul", 2, 3]], cs]),
        j!(["primitive", 1, ["values", 1]]),
        j!(["integral", 0, 1, ["coefficients", 0, 1]]),
        j!(["integral", 0, 1, ["values", "not a scalar"]]),
        j!(["primitive", ["bad"], 1, cs]),
        j!(["area", 0, 1, cs]),
        j!(["add", unit]),
        j!(["sub", unit, 0]),
        deep,
    ] {
        assert!(propose(&j!({"where":["integrals",q],"ask":"all"})).is_err());
    }
    let mut qs = j!(["integrals"]);
    qs.as_array_mut()
        .unwrap()
        .extend(vec![j!(["integral", 0, 1, ["values"]]); 32]);
    raw(&qs)?;
    qs.as_array_mut().unwrap().push(unit);
    assert!(raw(&qs).is_err());
    Ok(())
}
