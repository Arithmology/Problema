use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

// For this grid, 4 f(i+2)-f(i) removes every decaying term after index zero.
// Applied to sequences or partial sums it must then be constant. Four
// consecutive first differences detect all four unstable ratios ±1, ±2.
#[test]
fn direct_samples() -> Result<()> {
    for q in [-4i64, -2, -1, 0, 1, 2, 4] {
        for r in [-4i64, -2, -1, 0, 1, 2, 4] {
            for a in -2..=2i64 {
                for b in -2..=2i64 {
                    let x = j!(["mode", a, ["div", q, 2]]);
                    let y = j!(["mode", b, ["div", r * 2, 4]]);
                    let f = |i| (a * q.pow(i) + b * r.pow(i)) * 2i64.pow(7 - i);
                    for series in [false, true] {
                        let query = if series {
                            j!(["infinitesum", x, y])
                        } else {
                            j!(["limit", x, y])
                        };
                        let problem = j!(["convergence", query, ["converges", query]]);
                        let sample = |i| {
                            if series {
                                (0..i).map(f).sum::<i64>()
                            } else {
                                f(i)
                            }
                        };
                        let value = |i| 4 * sample(i + 2) - sample(i);
                        let ok = (2..=5).all(|i| value(i) == value(1));
                        let answer = if ok {
                            Fraction::new(value(1).into(), 384.into())
                        } else {
                            None
                        };
                        let test = Fraction::new(u8::from(ok).into(), 1.into());
                        assert_eq!(values(&problem)?, vec![answer, test], "{problem}");
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let bad = j!(["mode", 0, ["div", 1, 0]]);
    let mixed = j!([
        "infinitesum",
        ["mode", 3, -2],
        ["mode", 3, ["div", -1, 2]],
        ["telescope", -1, ["div", 2, 3], 2],
        ["mode", -3, ["div", 4, -2]]
    ]);
    let ps = vec![
        j!({"where":["convergence",mixed],"ask":"unique"}),
        j!({"where":["convergence",["limit",["mode",7,1],["reciprocal",-2,3,16]],
                ["limit",["mode",1,-1]],["infinitesum",["mode",2,1]]],"ask":"all"}),
        j!({"where":["convergence",["converges",["limit",bad]],
                ["converges",["infinitesum",["telescope",2,0,1]]]],"ask":"unique"}),
        j!({"where":["convergence",["converges",["limit",["mode",2,-2],["mode",2,2]]],
                ["converges",mixed]],"ask":"count"}),
        j!({"where":["convergence",["limit"],["infinitesum",["mode",0,-2]],
                ["infinitesum",["mode",3,0],["telescope",-3,1,3]]],"ask":"unique"}),
        j!({"where":["convergence",["limit",["mode",1,1],["mode",2,2],["mode",-2,2]],
                ["infinitesum",["mode",1,1],["mode",-1,1],["telescope",2,2,1]]],"ask":"unique"}),
        j!({"where":["convergence",["converges",["infinitesum",["mode",2,1]]],
                ["converges",["limit",["mode",1,-1]]]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([-1, 4]));
    assert_eq!(bs[1]["answer"], j!([[7, 1]]));
    assert_eq!(bs[2]["refutation"], j!(["empty"]));
    assert_eq!(bs[3]["answer"], j!(2));
    assert_eq!(bs[4]["answer"], j!([0, 1]));
    assert_eq!(bs[5]["answer"], j!([1, 1]));
    assert_eq!(bs[6]["answer"], j!([0, 1]));
    let mut altered = bs[0].clone();
    altered["answer"] = j!([1, 4]);
    let c = verify::prepare(&ps[0], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    let wrong = c
        .code
        .replacen("Convergence.query .series", "Convergence.query .limit", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    for (i, p) in family::expand(&example("convergence"))?.iter().enumerate() {
        assert_eq!(language::parse(&language::render(p)?)?, *p);
        if i % 8 == 3 {
            assert_eq!(propose(p)?["answer"], j!(i / 8));
        }
    }
    for q in [
        j!(["limit", ["telescope", 1, 2, 3]]),
        j!(["infinitesum", ["reciprocal", 1, 2, 3]]),
        j!(["limit", ["reciprocal", 1, 2, 0]]),
        j!(["infinitesum", ["telescope", 1, 2, 17]]),
        j!(["infinitesum", ["telescope", 1, 2, ["add", 1, 2]]]),
        j!(["limit", ["mode", 1]]),
        j!(["limit", ["mode", 1, 2, 3]]),
        j!(["limit", ["mode", 1, "unknown"]]),
        j!(["converges", ["converges", ["limit"]]]),
        j!(["converges", ["limit"], ["limit"]]),
        j!(["limit", ["other", 1, 2]]),
        j!(["infinite", ["mode", 1, 2]]),
        j!([
            "infinitesum",
            ["telescope", 1, ["add", 1, ["mul", 2, 2]], 16]
        ]),
    ] {
        assert!(
            propose(&j!({"where":["convergence",q],"ask":"one"})).is_err(),
            "{q}"
        );
    }
    let mut e = j!(["convergence"]);
    for _ in 0..32 {
        e.as_array_mut().unwrap().push(j!(["infinitesum"]));
    }
    raw(&e)?;
    e.as_array_mut().unwrap().push(j!(["limit"]));
    assert!(raw(&e).is_err());
    let mut q = j!(["limit"]);
    for _ in 0..16 {
        q.as_array_mut().unwrap().push(j!(["mode", 1, 1]));
    }
    raw(&j!(["convergence", q]))?;
    q.as_array_mut().unwrap().push(j!(["mode", 1, 1]));
    assert!(raw(&j!(["convergence", q])).is_err());
    Ok(())
}
