use super::*;
use crate::tests::{certify, example, reject_lean};

fn fraction(n: i32, d: i32) -> Option<Fraction> {
    Fraction::new(Z::from(n), Z::from(d))
}

#[test]
fn plane_comparisons_against_maps() -> Result<()> {
    // All nonzero source vectors here have squared length one or two.
    // A nonzero source edge forces half-integer matrix entries in [-1,1].
    // For two singletons this range already exhibits multiple scales.
    let grid = [(0, 0), (1, 0), (0, 1), (1, 1)];
    for (x, y) in grid {
        for (u, v) in grid {
            let a = j!(["triangle", ["xy", 0, 0], ["xy", x, y], ["xy", u, v]]);
            for (p, q) in grid {
                for (r, s) in grid {
                    let b = j!([
                        "triangle",
                        ["xy", 2, -1],
                        ["xy", p + 2, q - 1],
                        ["xy", r + 2, s - 1]
                    ]);
                    let mut scales = Set::new();
                    for i in -2..=2 {
                        for j in -2..=2 {
                            if (i, j) == (0, 0) {
                                continue;
                            }
                            for sign in [-1, 1] {
                                let map = |a, b| (i * a - sign * j * b, j * a + sign * i * b);
                                if map(x, y) == (2 * p, 2 * q) && map(u, v) == (2 * r, 2 * s) {
                                    scales.insert(i * i + j * j);
                                }
                            }
                        }
                    }
                    let e = j!([
                        "plane",
                        ["congruent", a, b],
                        ["similar", a, b],
                        ["scalesquared", a, b]
                    ]);
                    let unique = if scales.len() == 1 {
                        fraction(*scales.first().unwrap(), 4)
                    } else {
                        None
                    };
                    assert_eq!(
                        values(&e)?,
                        [
                            fraction(i32::from(scales.contains(&4)), 1),
                            fraction(i32::from(!scales.is_empty()), 1),
                            unique,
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
fn plane_centers_against_equidistance() -> Result<()> {
    // In this grid the absolute nonzero determinant is one or two.
    // Every isolated center lies on the quarter grid in [-2,2]².
    let points = (-1..=1)
        .flat_map(|x| (-1..=1).map(move |y| (x, y)))
        .collect::<Vec<_>>();
    for &(x, y) in &points {
        for &(u, v) in &points {
            let z = j!([
                "circumcenter",
                ["triangle", ["xy", 0, 0], ["xy", x, y], ["xy", u, v]]
            ]);
            let e = j!(["plane", ["abscissa", z], ["ordinate", z]]);
            let mut candidates = Vec::new();
            for a in -8..=8 {
                for b in -8..=8 {
                    let d = |x, y| (a - 4 * x) * (a - 4 * x) + (b - 4 * y) * (b - 4 * y);
                    if d(0, 0) == d(x, y) && d(0, 0) == d(u, v) {
                        candidates.push((a, b));
                    }
                }
            }
            let expected = match candidates.as_slice() {
                &[(a, b)] => [fraction(a, 4), fraction(b, 4)],
                _ => [None, None],
            };
            assert_eq!(values(&e)?, expected, "{e}");
        }
    }
    Ok(())
}

#[test]
fn plane_copies_against_oriented_distances() -> Result<()> {
    // A copy on (0,0) to (2,-1) lies on the half grid because the source
    // edge has squared length one or two. Its radius is at most sqrt(10).
    let points = (-1..=1)
        .flat_map(|x| (-1..=1).map(move |y| (x, y)))
        .collect::<Vec<_>>();
    for &(u, v) in &points {
        let d = u * u + v * v;
        for &(x, y) in &points {
            let t = j!(["triangle", ["xy", 0, 0], ["xy", u, v], ["xy", x, y]]);
            for (tag, sign) in [("direct", 1), ("opposite", -1)] {
                let z = j!([tag, t, ["xy", 0, 0], ["xy", 2, -1]]);
                let e = j!(["plane", ["abscissa", z], ["ordinate", z]]);
                let mut expected = [None, None];
                for i in -7..=7 {
                    for j in -7..=7 {
                        let sq = |a, b| a * a + b * b;
                        if d != 0
                            && d * sq(i, j) == 20 * sq(x, y)
                            && d * sq(i - 4, j + 2) == 20 * sq(x - u, y - v)
                            && d * (2 * j + i) == 10 * sign * (u * y - v * x)
                        {
                            assert!(expected[0].is_none());
                            expected = [fraction(i, 2), fraction(j, 2)];
                        }
                    }
                }
                assert_eq!(values(&e)?, expected, "{e}");
            }
        }
    }
    Ok(())
}

#[test]
fn plane_certificates() -> Result<()> {
    let a = j!(["xy", 0, 0]);
    let b = j!(["xy", 1, 1]);
    let c = j!(["xy", 1, 0]);
    let t = j!(["triangle", a, b, c]);
    let direct = j!(["direct", t, a, c]);
    let opposite = j!(["opposite", t, a, c]);
    let mirror = j!(["reflect", direct, a, c]);
    let image = j!(["triangle", a, c, opposite]);
    let center = j!(["circumcenter", image]);
    let tasks = vec![
        j!({"where":["plane",["ordinate",direct]],"ask":"unique"}),
        j!({"where":["plane",["abscissa",center],["ordinate",center],["distancesquared",opposite,mirror]],"ask":"all"}),
        j!({"where":["plane",["similar",t,image],["congruent",t,image],["scalesquared",t,image]],"ask":"all"}),
        j!({"where":["plane",["ordinate",["reflect",b,a,a]],["ordinate",["direct",["triangle",a,a,c],a,b]],["abscissa",["opposite",t,b,b]]],"ask":"one"}),
        j!({"where":["plane",["ordinate",["reflect",["xy",["div",1,2],-3],a,b]]],"ask":"prove-le","bound":0}),
        j!({"where":["plane",["similar",["triangle",a,b,["xy",["when",["lt",1,0],0],0]],t],["congruent",t,["triangle",c,b,a]]],"ask":"unique"}),
    ];
    let bs = certify(tasks.clone())?;
    assert_eq!(bs[0]["answer"], j!([-1, 2]));
    assert_eq!(bs[1]["answer"], j!([[1, 2], [0, 1]]));
    assert_eq!(bs[2]["answer"], j!([[1, 1], [0, 1], [1, 2]]));
    assert_eq!(bs[3]["refutation"], j!(["empty"]));
    assert_eq!(bs[4]["refutation"], j!(["counterexample", [1, 2]]));
    assert_eq!(bs[5]["answer"], j!([0, 1]));
    let case = verify::prepare(&tasks[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(
        &case.code.replacen(".transfer false", ".transfer true", 1),
        &case.targets,
    );
    let mut bad = bs[0].clone();
    bad["answer"] = j!([1, 2]);
    let case = verify::prepare(&tasks[0], bad, Judgment::Validity, 0)?;
    reject_lean(&case.code, &case.targets);
    Ok(())
}

#[test]
fn plane_limits() -> Result<()> {
    assert_eq!(family::expand(&example("plane"))?.len(), 24);
    let a = j!(["xy", 1, 0]);
    let t = j!(["triangle", a, a, a]);
    for q in [
        j!(["congruent", a, t]),
        j!(["similar", t]),
        j!(["scalesquared", t, ["triangle", a, a]]),
        j!(["ordinate", ["xy", 1]]),
        j!(["ordinate", ["xy", "injected", 0]]),
        j!(["abscissa", ["direct", t, a]]),
        j!(["distancesquared", ["opposite", a, a, a], a]),
        j!(["abscissa", ["reflect", t, a, a]]),
        j!(["ordinate", ["circumcenter", a]]),
        j!(["triangle", a, a, a]),
        j!(["distancesquared", a]),
    ] {
        assert!(
            generate::propose(&j!({"where":["plane",q],"ask":"all"})).is_err(),
            "{q}"
        );
    }
    let mut nested = a.clone();
    for _ in 0..3 {
        nested = j!(["reflect", nested, a, a]);
    }
    raw(&j!(["plane", ["ordinate", nested]]))?;
    assert!(raw(&j!(["plane", ["ordinate", ["reflect", nested, a, a]]])).is_err());
    let mut e = j!(["plane"]);
    e.as_array_mut().unwrap().extend(vec![
        j!([
            "ordinate",
            ["reflect", a, a, ["xy", ["add", 1, 1], 0]]
        ]);
        32
    ]);
    raw(&e)?;
    e[1][1][1][1] = j!(["neg", 1]);
    assert!(raw(&e).is_err());
    let mut e = j!(["plane"]);
    e.as_array_mut()
        .unwrap()
        .extend(vec![j!(["ordinate", a]); 33]);
    assert!(raw(&e).is_err());
    Ok(())
}
