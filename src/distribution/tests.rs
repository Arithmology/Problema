use super::*;
use crate::{
    generate::propose,
    tests::{certify, reject_lean},
};

fn rational(n: i32, d: i32) -> Option<Fraction> {
    Fraction::new(n.into(), d.into())
}

#[test]
fn compare_direct_lengths_and_grid_inverse() -> Result<()> {
    for atom in -1..=1 {
        for start in -1..=1 {
            for s in 0..=2 {
                for t in 0..=2 {
                    let mixture = j!([
                        "mixture",
                        ["uniform", s, start, start + 2],
                        ["atom", 1, atom],
                        ["uniform", t, -2, 2],
                        ["atom", 1, atom]
                    ]);
                    // Use quarters of weight units. Every slope is an integer from
                    // 0 through 6, so a grid of sixtieths contains each inverse.
                    let total = 4 * (2 + s + t);
                    let cumulative = |x: i32| {
                        8 * 60 * i32::from(atom * 60 <= x)
                            + 2 * s * (x - start * 60).clamp(0, 120)
                            + t * (x + 120).clamp(0, 240)
                    };
                    for target in 1..=total {
                        let x = (-120..=180)
                            .find(|&x| cumulative(x) >= 60 * target)
                            .unwrap();
                        let e = j!([
                            "distribution",
                            mixture,
                            ["quantile", ["div", target, total]]
                        ]);
                        assert_eq!(values(&e)?, vec![rational(x, 60)], "{e}");
                    }
                    for x in -2..=2 {
                        for y in -2..=2 {
                            let f = |n| rational(n, total);
                            let interval = |l: bool, h: bool| {
                                let point = (if l { x <= atom } else { x < atom })
                                    && (if h { atom <= y } else { atom < y });
                                let overlap = |a: i32, b: i32| (b.min(y) - a.max(x)).max(0);
                                f(8 * i32::from(point)
                                    + 2 * s * overlap(start, start + 2)
                                    + t * overlap(-2, 2))
                            };
                            let cdf = cumulative(60 * x) / 60;
                            let mass = 8 * i32::from(x == atom);
                            let e = j!([
                                "distribution",
                                mixture,
                                ["cdf", x],
                                ["below", x],
                                ["mass", x],
                                ["open", x, y],
                                ["closed", x, y],
                                ["leftclosed", x, y],
                                ["rightclosed", x, y]
                            ]);
                            assert_eq!(
                                values(&e)?,
                                vec![
                                    f(cdf),
                                    f(cdf - mass),
                                    f(mass),
                                    interval(false, false),
                                    interval(true, true),
                                    interval(true, false),
                                    interval(false, true)
                                ],
                                "{e}"
                            );
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn distribution_certificates_and_rejection() -> Result<()> {
    let mixed = j!([
        "mixture",
        ["atom", 1, 1],
        ["uniform", 2, 0, 2],
        ["atom", 1, 0]
    ]);
    let two = j!(["mixture", ["uniform", 1, 2, 3], ["uniform", 1, -2, -1]]);
    let p = |d: V, q: V| j!({"where":["distribution",d,q],"ask":"unique"});
    let ps = vec![
        p(mixed.clone(), j!(["closed", 0, 1])),
        p(mixed.clone(), j!(["rightclosed", 0, 1])),
        p(mixed.clone(), j!(["leftclosed", 0, 1])),
        p(mixed.clone(), j!(["open", 0, 1])),
        p(mixed.clone(), j!(["quantile", ["div", 5, 8]])),
        p(two.clone(), j!(["quantile", ["div", 1, 2]])),
        p(two, j!(["quantile", 1])),
        p(j!(["mixture", ["uniform", 1, 1, 1]]), j!(["mass", 1])),
        j!({"where":["distribution",mixed,["mass",1],["below",1],["cdf",1],
                    ["quantile",0],["quantile",2],["open",["div",1,0],2]],"ask":"all"}),
        p(
            j!([
                "mixture",
                ["uniform", ["div", 1, 2], 0, 3],
                ["uniform", ["div", 1, 2], 1, 4]
            ]),
            j!(["quantile", ["div", 1, 2]]),
        ),
    ];
    let bs = certify(ps.clone())?;
    for (i, expected) in [
        (0, [3, 4]),
        (1, [1, 2]),
        (2, [1, 2]),
        (3, [1, 4]),
        (4, [1, 1]),
        (5, [-1, 1]),
        (6, [3, 1]),
        (9, [2, 1]),
    ] {
        assert_eq!(bs[i]["answer"], j!(expected));
    }
    assert_eq!(bs[7]["refutation"], j!(["empty"]));
    assert_eq!(bs[8]["answer"], j!([[1, 4], [1, 2], [3, 4]]));
    let mut bad = bs[5].clone();
    bad["answer"] = j!([2, 1]);
    let c = verify::prepare(&ps[5], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(
        &c.code
            .replacen(".interval true true", ".interval false true", 1),
        &c.targets,
    );
    Ok(())
}

#[test]
fn invalid_components_and_structural_limits() -> Result<()> {
    let none = j!(["div", 1, 0]);
    for component in [
        j!(["atom", -1, 0]),
        j!(["atom", none, 0]),
        j!(["atom", 1, none]),
        j!(["uniform", 1, 1, 0]),
        j!(["uniform", 1, 0, 0]),
        j!(["uniform", 1, none, 0]),
        j!(["uniform", 1, 0, none]),
    ] {
        assert!(
            values(&j!([
                "distribution",
                ["mixture", ["atom", 1, 0], component],
                ["cdf", 1]
            ]))?
            .is_empty()
        );
    }
    let atom = j!(["atom", 1, 0]);
    let law = j!(["mixture", atom, ["uniform", 0, none, none]]);
    assert_eq!(
        values(&j!([
            "distribution",
            law,
            ["mass", 0],
            ["below", none],
            ["quantile", 0]
        ]))?,
        vec![rational(1, 1), None, None]
    );
    for e in [
        j!(["distribution", ["mixture"], ["mass", 0]]),
        j!(["distribution", ["mixture", ["atom", 0, 0]], ["mass", 0]]),
        j!(["distribution", law]),
    ] {
        assert!(values(&e)?.is_empty());
    }
    let mut deep = j!(1);
    for _ in 0..12 {
        deep = j!(["neg", deep]);
    }
    let mut parts = vec![j!("mixture")];
    parts.extend(vec![atom.clone(); 32]);
    let question = |e: V| j!({"where":e,"ask":"count"});
    assert_eq!(
        propose(&question(j!(["distribution", parts, ["cdf", 0]])))?["answer"],
        1
    );
    assert!(raw(&j!(["distribution", parts, ["quantile", 1]])).is_err());
    parts.push(atom.clone());
    let mut qs = vec![j!("distribution"), law.clone()];
    qs.extend(vec![j!(["cdf", 0]); 33]);
    for e in [
        j!(["distribution"]),
        j!(["distribution", atom]),
        j!(["distribution", parts]),
        j!(qs),
        j!(["distribution", ["mixture", ["atom", 1]]]),
        j!(["distribution", ["mixture", ["uniform", 1, 0]]]),
        j!(["distribution", ["mixture", ["point", 1, 0]]]),
        j!(["distribution", law, ["cdf", deep]]),
        j!(["distribution", law, ["cdf", 0, 1]]),
        j!(["distribution", law, ["open", 0]]),
        j!(["distribution", law, ["quantile"]]),
        j!(["distribution", law, ["density", 0]]),
        j!(["distribution", law, ["mass", ["var", "x"]]]),
    ] {
        assert!(propose(&question(e)).is_err());
    }
    Ok(())
}
