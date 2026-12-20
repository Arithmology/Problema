use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

#[test]
fn rational_enclosures() -> Result<()> {
    // At d=n/9, x=a/2+b√n/9. Bound √n between adjacent multiples
    // of 1/10000. Both endpoints must certify the same sign.
    let fraction = |x: i64, y: i64| Fraction::new(x.into(), y.into());
    for n in 0..=24i64 {
        let scale = 10000;
        let lo = (n * scale * scale).isqrt();
        let hi = lo + i64::from(lo * lo != n * scale * scale);
        for a in -3..=3i64 {
            for b in -3..=3i64 {
                let x = j!(["surd", ["div", a, 2], ["div", b, 3]]);
                let square = j!(["power", x, 2]);
                let y = j!(["conjugate", x]);
                let e = j!([
                    "radicals",
                    ["div", n, 9],
                    ["sign", x],
                    ["compare", x, y],
                    ["value", x],
                    ["constant", square],
                    ["coefficient", square],
                    ["trace", x],
                    ["norm", x],
                    ["value", ["mul", x, y]]
                ]);
                let at = |r: i64| 9 * a * scale + 2 * b * r;
                assert_eq!(at(lo).signum(), at(hi).signum());
                let norm = fraction(81 * a * a - 4 * b * b * n, 324);
                assert_eq!(
                    values(&e)?,
                    vec![
                        fraction(at(lo).signum(), 1),
                        fraction(b.signum() * n.signum(), 1),
                        if lo == hi || b == 0 {
                            fraction(at(lo), 18 * scale)
                        } else {
                            None
                        },
                        fraction(81 * a * a + 4 * b * b * n, 324),
                        fraction(a * b, 3),
                        fraction(a, 1),
                        norm.clone(),
                        norm,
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
    let x = j!(["surd", 1, 1]);
    let y = j!(["conjugate", x]);
    let bad = j!(["surd", ["div", 2, 0], 1]);
    let ps = vec![
        j!({"where":["radicals",2,["value",x]],"ask":"one"}),
        j!({"where":["radicals",2,["value",["mul",x,y]]],"ask":"unique"}),
        j!({"where":["radicals",["div",4,9],["value",y]],"ask":"unique"}),
        j!({"where":["radicals",2,["sign",["power",y,7]],["compare",y,x],
          ["coefficient",["power",x,3]],["constant",["power",x,3]],["trace",x],
          ["norm",x],["value",["add",x,y]],["sign",["sub",x,y]]],"ask":"all"}),
        j!({"where":["radicals",["div",1,0],["norm",x]],"ask":"count"}),
        j!({"where":["radicals",0,["value",["power",bad,0]],["value",x],["compare",x,bad]],"ask":"unique"}),
        j!({"where":["radicals",4,["compare",x,["surd",3,0]]],"ask":"max"}),
        j!({"where":["radicals",2,["value",["power",["surd",0,0],0]]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["refutation"], j!(["empty"]));
    assert_eq!(bs[1]["answer"], j!([-1, 1]));
    assert_eq!(bs[2]["answer"], j!([1, 3]));
    assert_eq!(
        bs[3]["answer"],
        j!([[5, 1], [7, 1], [-1, 1], [2, 1], [1, 1]])
    );
    assert_eq!(bs[4]["answer"], j!(0));
    assert_eq!(bs[5]["answer"], j!([1, 1]));
    assert_eq!(bs[6]["answer"], j!([0, 1]));
    assert_eq!(bs[7]["answer"], j!([1, 1]));
    let mut changed = bs[1].clone();
    changed["answer"] = j!([1, 1]);
    let c = verify::prepare(&ps[1], changed, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[1], bs[1].clone(), Judgment::Fidelity, 0)?;
    let wrong = c.code.replacen("Radical.Expr.mul", "Radical.Expr.add", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    let family = family::expand(&example("radicals"))?;
    for (i, n) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&family[8 * i + 3])?["answer"], j!(n));
    }
    let x = j!(["surd", 1, 1]);
    let mut deep = x.clone();
    for _ in 0..9 {
        deep = j!(["conjugate", deep]);
    }
    let last = j!(["power", ["power", x, 64], 2]);
    let edge = j!(["radicals", 2, ["norm", last]]);
    raw(&edge)?;
    assert_eq!(values(&edge)?, vec![Fraction::new(Z::one(), Z::one())]);
    raw(&j!(["radicals", 2, ["norm", deep]]))?;
    let mut many = j!(["radicals", 2]);
    for _ in 0..32 {
        many.as_array_mut().unwrap().push(j!(["trace", x]));
    }
    raw(&many)?;
    many.as_array_mut().unwrap().push(j!(["trace", x]));
    assert!(raw(&many).is_err());
    assert!(raw(&j!(["radicals"])).is_err());
    assert!(raw(&j!(["radicals", 2, ["sign", last], ["trace", x]])).is_err());
    for q in [
        j!(["sign", ["power", x, -1]]),
        j!(["sign", ["power", x, 65]]),
        j!(["sign", ["power", x, ["add", 1, 1]]]),
        j!(["sign", ["power", last, 2]]),
        j!(["sign", ["surd", 1]]),
        j!(["value", ["surd", 0, "not a rational"]]),
        j!(["compare", x]),
        j!(["compare", x, x, x]),
        j!(["trace", ["conjugate", deep]]),
        j!(["constant", ["div", x, x]]),
        j!(["sign", ["add", x, x, x]]),
        j!(["other", x]),
    ] {
        assert!(propose(&j!({"where":["radicals",2,q],"ask":"all"})).is_err());
    }
    let mut template = example("radicals");
    template["where"] = j!(["radicals", 2, ["sign", ["power", x, "$n"]]]);
    template["parameters"]["n"] = j!([2]);
    assert!(family::expand(&template).is_ok());
    assert!(family::prove(&template, None, None).is_err());
    let huge = j!(["surd", 10i128.pow(30), 0]);
    let overflow = j!(["radicals", 2, ["norm", ["power", huge, 64]]]);
    raw(&overflow)?;
    assert!(values(&overflow).is_err());
    Ok(())
}
