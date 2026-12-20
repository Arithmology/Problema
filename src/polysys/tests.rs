use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

#[test]
fn simultaneous_equations() -> Result<()> {
    // u = 2x and v = 2y solve monic integer equations, so any rational
    // roots are integers. |u| ≤ 2 and |v| ≤ 6 cover the entire grid.
    for a in -1..=4 {
        for b in -2..=2 {
            for c in -2..=2 {
                for coupled in [false, true] {
                    let side = if coupled {
                        j!([
                            "zeros",
                            [
                                "sparse",
                                ["term", 1, 1, 0, 0],
                                ["term", 1, 0, 1, 0],
                                ["term", -2, 0, 0, 1]
                            ]
                        ])
                    } else {
                        j!(["zeros"])
                    };
                    let e = j!([
                        "polysys",
                        [
                            "triangular",
                            ["monic", ["div", -a, 4], 0],
                            ["monic", ["div", c, 4], ["sparse", ["term", b, 1]]],
                            ["monic", ["sparse", ["term", -1, 1, 1]]]
                        ],
                        side,
                        [
                            "sparse",
                            ["term", 1, 1, 0, 0],
                            ["term", 2, 0, 1, 0],
                            ["term", 1, 0, 0, 1]
                        ]
                    ]);
                    let mut expected = Set::new();
                    for u in -2..=2 {
                        for v in -6..=6 {
                            if u * u == a
                                && v * v + b * u * v + c == 0
                                && (!coupled || u + v == u * v)
                            {
                                expected.insert(
                                    Fraction::new((2 * u + 4 * v + u * v).into(), 4.into())
                                        .unwrap(),
                                );
                            }
                        }
                    }
                    let actual: Set<_> = fractions::values(&e)?.into_iter().collect();
                    assert_eq!(actual, expected, "{e}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let bad = j!(["div", 1, 0]);
    let square = j!([
        "triangular",
        ["monic", -1, 0],
        ["monic", 0, ["sparse", ["term", -1, 1]]]
    ]);
    let product = j!(["sparse", ["term", 1, 1, 1]]);
    let cases = vec![
        j!({"where":["polysys",square,["zeros"],product],"ask":"count"}),
        j!({"where":["polysys",square,["zeros",product],["sparse",["term",1,1,0]]],"ask":"all"}),
        j!({"where":["polysys",["triangular",["monic",["div",-1,4],0]],["zeros"],["sparse",["term",1,1]]],"ask":"min"}),
        j!({"where":["polysys",["triangular"],["zeros"],["div",7,3]],"ask":"unique"}),
        j!({"where":["polysys",["triangular",["monic",bad]],["zeros"],1],"ask":"count"}),
        j!({"where":["polysys",square,["zeros",bad],1],"ask":"count"}),
        j!({"where":["polysys",square,["zeros"],["sparse",["term",bad,1,0]]],"ask":"count"}),
        j!({"where":["polysys",["triangular",["monic",0,0,-1,1]],["zeros"],["sparse",["term",1,1]]],"ask":"all"}),
    ];
    let bs = certify(cases.clone())?;
    assert_eq!(bs[0]["answer"], 2);
    assert_eq!(bs[1]["answer"], j!([[1, 1], [-1, 1]]));
    assert_eq!(bs[2]["answer"], j!([-1, 2]));
    assert_eq!(bs[3]["answer"], j!([7, 3]));
    for b in &bs[4..7] {
        assert_eq!(b["answer"], 0);
    }
    assert_eq!(bs[7]["answer"], j!([[0, 1]]));
    let mut wrong = bs[0].clone();
    wrong["answer"] = j!(4);
    let case = verify::prepare(&cases[0], wrong, Judgment::Validity, 0)?;
    reject_lean(&case.code, &case.targets);
    let case = verify::prepare(&cases[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    let altered = case.code.replacen("[1, 1]", "[1, 0]", 1);
    assert_ne!(altered, case.code);
    reject_lean(&altered, &case.targets);
    Ok(())
}

#[test]
fn bounds_and_grammar() -> Result<()> {
    let grid = family::expand(&example("polysys"))?;
    for (i, n) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&grid[8 * i + 3])?["answer"], n);
    }
    for e in [
        j!(["polysys", ["triangular"], ["zeros"]]),
        j!(["polysys", ["triangular"], ["zeros"], 1, 2]),
        j!(["polysys", ["monic", 1], ["zeros"], 1]),
        j!(["polysys", ["triangular", ["equation", 1]], ["zeros"], 1]),
        j!(["polysys", ["triangular", ["monic"]], ["zeros"], 1]),
        j!(["polysys", ["triangular"], ["values"], 1]),
        j!(["polysys", ["triangular"], ["zeros"], ["sparse"]]),
        j!(["polysys", ["triangular"], ["zeros"], ["sparse", ["term"]]]),
        j!([
            "polysys",
            ["triangular"],
            ["zeros"],
            ["sparse", ["term", "bad"]]
        ]),
        j!([
            "polysys",
            ["triangular", ["monic", ["sparse", ["term", 1, 1]]]],
            ["zeros"],
            1
        ]),
        j!([
            "polysys",
            ["triangular", ["monic", 1]],
            ["zeros"],
            ["sparse", ["term", 1, -1]]
        ]),
        j!([
            "polysys",
            ["triangular", ["monic", 1]],
            ["zeros"],
            ["sparse", ["term", 1, param(0)]]
        ]),
        j!([
            "polysys",
            ["triangular", ["monic", 1], ["monic", 1]],
            ["zeros", ["sparse", ["term", 1, 32, 1]]],
            1
        ]),
        j!([
            "polysys",
            ["triangular", ["monic", 1]],
            ["zeros"],
            ["sparse", ["term", 1, 33]]
        ]),
        j!(["polysys", ["triangular", ["monic", 65536, 0]], ["zeros"], 1]),
        j!([
            "polysys",
            ["triangular", ["monic", ["div", 1, 10000000000_i64], 0]],
            ["zeros"],
            1
        ]),
        j!([
            "polysys",
            [
                "triangular",
                ["monic", ["div", 360, 361], 1, 1, 1, 1, 1, 1, 1]
            ],
            ["zeros"],
            1
        ]),
        j!([
            "polysys",
            [
                "triangular",
                ["monic", 10_i128.pow(30)],
                ["monic", ["sparse", ["term", 1, 32]]]
            ],
            ["zeros"],
            ["sparse", ["term", 1, 0, 32]]
        ]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"count"})).is_err(), "{e}");
    }
    let mut e = j!(["polysys", ["triangular"], ["zeros"], 1]);
    let push = |v: &mut V, r: V| v.as_array_mut().unwrap().push(r);
    for _ in 0..6 {
        push(&mut e[1], j!(["monic", -1, 0]));
    }
    assert_eq!(values(&e)?.len(), 64);
    push(&mut e[1], j!(["monic", -1, 0]));
    assert!(raw(&e).is_err());
    e[1] = j!(["triangular"]);
    for _ in 0..12 {
        push(&mut e[1], j!(["monic", 0]));
    }
    raw(&e)?;
    push(&mut e[1], j!(["monic", 0]));
    assert!(raw(&e).is_err());
    e[1] = j!(["triangular", ["monic"]]);
    for _ in 0..16 {
        push(&mut e[1][1], j!(0));
    }
    raw(&e)?;
    push(&mut e[1][1], j!(0));
    assert!(raw(&e).is_err());
    Ok(())
}
