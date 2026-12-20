use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

#[test]
fn direct_grid() -> Result<()> {
    // All possible roots here lie on ticks of 1/480 turn. Offsets
    // are eighths and the nonzero sum and difference rates divide 60.
    let quarter = |wave| if wave == "cos" { 120 } else { 0 };
    for a in -3i32..=3 {
        for b in -3i32..=3 {
            if a.abs() == b.abs() {
                continue;
            }
            for (s, t) in [
                ("sin", "cos"),
                ("cos", "cos"),
                ("sin", "sin"),
                ("cos", "sin"),
            ] {
                for off in [-9, 0, 3] {
                    for ends in ["closed", "open", "leftopen", "rightopen"] {
                        let e = j!([
                            "rotations",
                            [ends, ["div", -3, 8], ["div", 7, 8]],
                            ["eq", [s, a, ["div", off, 8]], [t, b, ["div", 1, 4]]]
                        ]);
                        let expected: Vec<_> = (-180..=420)
                            .filter(|&x| {
                                let u = a * x + off * 60 + quarter(s);
                                let v = b * x + 120 + quarter(t);
                                (x != -180 || matches!(ends, "closed" | "rightopen"))
                                    && (x != 420 || matches!(ends, "closed" | "leftopen"))
                                    && ((u - v) % 480 == 0 || (u + v - 240) % 480 == 0)
                            })
                            .map(|x| Fraction::new(x.into(), 480.into()))
                            .collect();
                        assert_eq!(values(&e)?, expected, "{e}");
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
    let wave = j!(["eq", ["cos", -2, 0], ["sin", 1, 0]]);
    let ps = vec![
        j!({"where":["rotations",["closed",-1,1],wave,
          ["eq",["sin",["div",1,2],["div",1,8]],["sin",0,0]]],"ask":"all"}),
        j!({"where":["rotations",["rightopen",0,1],["eq",["sin",2,0],["sin",1,0]]],"ask":"all"}),
        j!({"where":["rotations",["leftopen",-1,0],["eq",["cos",-1,0],["cos",0,0]]],"ask":"unique"}),
        j!({"where":["rotations",["open",0,1],wave,["eq",["sin",1,["div",1,0]],["sin",1,0]]],"ask":"unique"}),
        j!({"where":["rotations",["closed",n,-n],wave],"ask":"all"}),
        j!({"where":["rotations",["closed",n,["add",n,["div",1,n]]],["eq",["cos",n,0],["sin",0,0]]],"ask":"all"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([[-1, 4], [3, 4]]));
    assert_eq!(bs[1]["answer"], j!([[0, 1], [1, 6], [1, 2], [5, 6]]));
    assert_eq!(bs[2]["answer"], j!([0, 1]));
    assert_eq!(bs[3]["refutation"], j!(["empty"]));
    assert_eq!(bs[4]["answer"], j!([]));
    let m = Z::from(n).pow(2) * Z::from(4);
    assert_eq!(
        bs[5]["answer"],
        j!([[value(&m + 1), 4 * n], [value(&m + 3), 4 * n]])
    );
    let mut altered = bs[2].clone();
    altered["answer"] = j!([-1, 1]);
    let c = verify::prepare(&ps[2], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    let wrong = c
        .code
        .replacen("Rotation.side .cos", "Rotation.side .sin", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    let cases = family::expand(&example("rotations"))?;
    for (i, n) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&cases[i * 8 + 3])?["answer"], j!(n));
    }
    let w = j!(["closed", 0, 1]);
    let eq = j!(["eq", ["cos", 1, 0], ["sin", 0, 0]]);
    let mut deep = j!(0);
    for _ in 0..12 {
        deep = j!(["abs", deep]);
    }
    for e in [
        j!(["rotations"]),
        j!(["rotations", w]),
        j!(["rotations", ["closed", 0], eq]),
        j!(["rotations", ["interval", 0, 1], eq]),
        j!(["rotations", w, ["le", ["sin", 1, 0], ["sin", 0, 0]]]),
        j!(["rotations", w, ["eq", ["cos", 1, 0], ["sin", -1, 0]]]),
        j!(["rotations", w, ["eq", ["cos", 0, 0], ["sin", 0, 0]]]),
        j!([
            "rotations",
            w,
            ["eq", ["sin", ["div", 1, 2], 0], ["cos", 0, 0]]
        ]),
        j!(["rotations", w, ["eq", ["cos", 1, 0], ["tan", 0, 0]]]),
        j!(["rotations", w, ["eq", ["sin", 1], ["sin", 0, 0]]]),
        j!([
            "rotations",
            w,
            eq,
            ["eq", ["sin", "invalid", 0], ["cos", 1, 0]]
        ]),
        j!(["rotations", ["closed", deep, 1], eq]),
        j!(["rotations", ["closed", 0, 10i128.pow(30)], eq]),
        j!(["rotations", ["closed", 0, 33], eq]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"count"})).is_err(), "{e}");
    }
    let mut many = j!(["rotations", ["closed", 0, 32], eq]);
    assert_eq!(values(&many)?.len(), 64);
    for _ in 1..16 {
        many.as_array_mut().unwrap().push(eq.clone());
    }
    assert!(check_size(&many).is_err());
    many[1] = w;
    raw(&many)?;
    many.as_array_mut().unwrap().push(eq);
    assert!(raw(&many).is_err());
    Ok(())
}
