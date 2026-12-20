use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

#[test]
fn direct_enumeration() -> Result<()> {
    for n in 0..=8u32 {
        for a in -2..=2i128 {
            for h in -1..=1i128 {
                for q in -3..=2i128 {
                    // P(x) = -1/2 + 5x - 2x² + x⁴/3, at x=a/2+hi/3.
                    let cs = j!(["values", ["div", -1, 2], 5, -2, 0, ["div", 1, 3]]);
                    let p = j!(["powers", ["div", a, 2], ["div", h, 3], cs]);
                    let g = j!(["geometric", ["div", q, 2], ["div", a, 2], ["div", h, 3], cs]);
                    let e = j!([
                        "summation",
                        ["sum", n, p],
                        ["sum", n, g],
                        ["sum", n, ["sub", g, p]],
                        ["sum", n, ["delta", ["add", g, p]]]
                    ]);
                    let den = 3 * 6i128.pow(4);
                    let term = |i: u32| {
                        let x = 3 * a + 2 * h * i128::from(i);
                        -den / 2 + 5 * x * (den / 6) - 2 * x * x * (den / 36) + x.pow(4)
                    };
                    let weighted = |i: u32| term(i) * q.pow(i) * 2i128.pow(n - i);
                    let both = |i| weighted(i) + term(i) * 2i128.pow(n);
                    let ordinary: i128 = (0..n).map(term).sum();
                    let geometric: i128 = (0..n).map(weighted).sum();
                    let delta: i128 = (0..n).map(|i| both(i + 1) - both(i)).sum();
                    let normalized = |x: i128| Fraction::new(x.into(), (den * 2i128.pow(n)).into());
                    assert_eq!(
                        values(&e)?,
                        vec![
                            Fraction::new(ordinary.into(), den.into()),
                            normalized(geometric),
                            normalized(geometric - ordinary * 2i128.pow(n)),
                            normalized(delta),
                        ],
                        "{e}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let n = 10i128.pow(30);
    let s = j!(["powers", 1, 2, ["values", 0, 1]]);
    let g = j!(["geometric", ["div", -1, 2], 1, 1, ["values", 0, 1]]);
    let bad = j!(["powers", 1, 0, ["values", ["div", 1, 0]]]);
    let ps = vec![
        j!({"where":["summation",["sum",n,s]],"ask":"unique"}),
        j!({"where":["summation",["sum",4,g]],"ask":"unique"}),
        j!({"where":["summation",["sum",0,bad]],"ask":"unique"}),
        j!({"where":["summation",["sum",0,s],["sum",3,["delta",["delta",s]]],
          ["sum",5,["powers",1,1,["values"]]],["sum",6,bad]],"ask":"all"}),
        j!({"where":["summation",["sum",4,["sub",s,g]],["sum",4,["add",s,g]]],"ask":"all"}),
        j!({"where":["summation",["sum",4,["delta",g]]],"ask":"unique"}),
        j!({"where":["summation",["sum",3,["geometric",0,2,1,["values",0,0,1]]]],"ask":"unique"}),
        j!({"where":["summation",["sum",3,["geometric",1,2,1,["values",0,0,1]]]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([value(Z::from(n).pow(2)), 1]));
    assert_eq!(bs[1]["answer"], j!([1, 4]));
    assert_eq!(bs[2]["refutation"], j!(["empty"]));
    assert_eq!(bs[3]["answer"], j!([[0, 1]]));
    assert_eq!(bs[4]["answer"], j!([[63, 4], [65, 4]]));
    assert_eq!(bs[5]["answer"], j!([-11, 16]));
    assert_eq!(bs[6]["answer"], j!([4, 1]));
    assert_eq!(bs[7]["answer"], j!([29, 1]));
    let mut altered = bs[1].clone();
    altered["answer"] = j!([1, 3]);
    let c = verify::prepare(&ps[1], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[4], bs[4].clone(), Judgment::Fidelity, 0)?;
    let wrong = c.code.replacen("Summation.sub", "Summation.add", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    let family = family::expand(&example("summation"))?;
    for (i, count) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&family[8 * i + 3])?["answer"], j!(count));
    }
    let s = j!(["powers", 1, 1, ["values", 0, 1]]);
    let mut deep = s.clone();
    for _ in 0..8 {
        deep = j!(["delta", deep]);
    }
    for q in [
        j!(["sum", -1, s]),
        j!(["sum", ["add", 2, 3], s]),
        j!(["sum", 1, deep]),
        j!(["sum", 1, ["delta", s, s]]),
        j!([
            "sum",
            1,
            [
                "powers",
                1,
                1,
                ["values", 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
            ]
        ]),
        j!(["sum", 1, ["powers", 1, 1, ["terms", 1]]]),
        j!(["sum", 1, ["powers", 1, 1, ["values", "not a scalar"]]]),
        j!(["sum", 65, ["geometric", 1, 1, 1, ["values", 1]]]),
        j!([
            "sum",
            64,
            ["geometric", ["add", 1, ["mul", 1, 1]], 1, 1, ["values", 1]]
        ]),
        j!(["sum", 1, ["other", s]]),
        j!(["sum", 1, s, s]),
        j!(["product", 1, s]),
    ] {
        assert!(propose(&j!({"where":["summation",q],"ask":"all"})).is_err());
    }
    let mut e = j!(["summation"]);
    for _ in 0..33 {
        e.as_array_mut().unwrap().push(j!(["sum", 1, s]));
    }
    assert!(raw(&e).is_err());
    let xs = j!([
        "summation",
        ["sum", 64, ["geometric", ["div", 1, 2], 1, 1, ["values", 1]]],
        [
            "sum",
            2,
            [
                "powers",
                1,
                1,
                ["values", 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
            ]
        ]
    ]);
    raw(&xs)?;
    assert_eq!(
        values(&xs)?,
        vec![
            Fraction::new(u64::MAX.into(), Z::from(2).pow(63)),
            Fraction::new(4097.into(), 1.into())
        ]
    );
    Ok(())
}
