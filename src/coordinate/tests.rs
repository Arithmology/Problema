use super::*;
use crate::tests::{certify, example, reject_lean};

fn fraction(n: i32, d: i32) -> Option<Fraction> {
    Fraction::new(Z::from(n), Z::from(d))
}

#[test]
fn intersections_against_grid() -> Result<()> {
    // At coefficients in {-1,0,1}, every isolated solution is in
    // [-2,2]² on this half-unit grid. Each inhabited singular system
    // contains at least two grid points.
    let rows = (-1..=1)
        .flat_map(|a| (-1..=1).flat_map(move |b| (-1..=1).map(move |c| (a, b, c))))
        .collect::<Vec<_>>();
    for &(a, b, c) in &rows {
        for &(d, e, f) in &rows {
            let p = j!(["intersection", ["line", a, b, c], ["line", d, e, f]]);
            let q = j!(["coordinate", ["abscissa", p], ["ordinate", p]]);
            let mut hits = vec![];
            for x in -4..=4 {
                for y in -4..=4 {
                    if a * x + b * y == 2 * c && d * x + e * y == 2 * f {
                        hits.push((x, y));
                    }
                }
            }
            let expected = match hits.as_slice() {
                &[(x, y)] => [fraction(x, 2), fraction(y, 2)],
                _ => [None, None],
            };
            assert_eq!(values(&q)?, expected, "{q}");
        }
    }
    Ok(())
}

#[test]
fn projections_against_distance_formula() -> Result<()> {
    for a in -2..=2 {
        for b in -2..=2 {
            for c in -2..=2 {
                let p = j!(["xy", ["div", 1, 2], -3]);
                let line = j!(["line", a, b, c]);
                let foot = j!(["foot", p, line]);
                let q = j!([
                    "coordinate",
                    ["distancesquared", p, foot],
                    ["incident", foot, line]
                ]);
                let gap: i32 = a - 6 * b - 2 * c;
                let norm = a * a + b * b;
                let d = if norm == 0 && c == 0 {
                    fraction(0, 1)
                } else {
                    fraction(gap * gap, 4 * norm)
                };
                let hit = d.as_ref().and(fraction(1, 1));
                assert_eq!(values(&q)?, [d, hit], "{q}");
            }
        }
    }
    Ok(())
}

#[test]
fn coordinate_certificates() -> Result<()> {
    let a = j!(["xy", ["div", -1, 2], 0]);
    let b = j!(["xy", 2, 4]);
    let l = j!(["through", a, b]);
    let m = j!(["bisector", a, b]);
    let middle = j!(["midpoint", a, b]);
    let foot = j!(["foot", b, ["line", 1, 2, 1]]);
    let p = j!(["xy", 1, 0]);
    let axis = j!(["radical", a, ["div", 9, 4], ["xy", 3, 0], 4]);
    let tasks = vec![
        j!({"where":["coordinate",["abscissa",["intersection",l,m]]],"ask":"unique"}),
        j!({"where":["coordinate",["ordinate",middle],["incident",middle,l],["incident",middle,m]],"ask":"all"}),
        j!({"where":["coordinate",["distancesquared",b,foot]],"ask":"unique"}),
        j!({"where":["coordinate",["incident",p,axis],["oncircle",p,a,["div",9,4]],["oncircle",p,b,1]],"ask":"all"}),
        j!({"where":["coordinate",["abscissa",["intersection",l,l]],["incident",["xy",1,["div",2,0]],m]],"ask":"one"}),
        j!({"where":["coordinate",["ordinate",["foot",b,["line",0,0,0]]],["ordinate",["foot",b,["line",0,0,1]]]],"ask":"unique"}),
        j!({"where":["coordinate",["incident",a,["through",b,b]],["abscissa",["xy",["when",["lt",1,0],2],3]]],"ask":"prove-le","bound":0}),
    ];
    let bs = certify(tasks.clone())?;
    assert_eq!(bs[0]["answer"], j!([3, 4]));
    assert_eq!(bs[1]["answer"], j!([[2, 1], [1, 1]]));
    assert_eq!(bs[2]["answer"], j!([81, 5]));
    assert_eq!(bs[3]["answer"], j!([[1, 1], [0, 1]]));
    assert_eq!(bs[4]["refutation"], j!(["empty"]));
    assert_eq!(bs[5]["answer"], j!([4, 1]));
    assert_eq!(bs[6]["refutation"], j!(["counterexample", [1, 1]]));
    let case = verify::prepare(&tasks[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(
        &case.code.replacen(".abscissa", ".ordinate", 1),
        &case.targets,
    );
    let mut bad = bs[2].clone();
    bad["answer"] = j!([81, 4]);
    let case = verify::prepare(&tasks[2], bad, Judgment::Validity, 0)?;
    reject_lean(&case.code, &case.targets);
    Ok(())
}

#[test]
fn coordinate_limits() -> Result<()> {
    let grid = family::expand(&example("coordinate"))?;
    assert_eq!(grid.len(), 24);
    let p = j!(["xy", 0, 1]);
    let l = j!(["line", 1, 0, 2]);
    for q in [
        j!(["xy", 1, 2]),
        j!(["abscissa", l]),
        j!(["ordinate", ["xy", 1]]),
        j!(["distancesquared", p]),
        j!(["incident", p, ["through", p]]),
        j!(["oncircle", p, p]),
        j!(["abscissa", ["foot", l, p]]),
        j!(["abscissa", ["intersection", l, ["line", 1, 2]]]),
        j!(["ordinate", ["midpoint", p, ["midpoint", p, p]]]),
        j!(["incident", p, ["bisector", p, ["xy", 0, ["var", "x"]]]]),
        j!(["incident", p, ["radical", p, 1, p]]),
        j!(["incident", p, ["line", "injected", 0, 0]]),
    ] {
        assert!(
            generate::propose(&j!({"where":["coordinate",q],"ask":"all"})).is_err(),
            "{q}"
        );
    }
    let q = j!(["abscissa", ["midpoint", p, p]]);
    let mut e = j!(["coordinate"]);
    e.as_array_mut().unwrap().extend(vec![q; 64]);
    raw(&e)?;
    e[1][1][1][1] = j!(["neg", 1]);
    assert!(raw(&e).is_err());
    let mut e = j!(["coordinate"]);
    e.as_array_mut()
        .unwrap()
        .extend(vec![j!(["ordinate", p]); 65]);
    assert!(raw(&e).is_err());
    Ok(())
}

#[test]
fn symbolic_partial_coordinates() -> Result<()> {
    let template = j!({
        "parameters":{"n":[0,1]},
        "where":["coordinate",
            ["incident",["xy",["div",1,"$n"],["when",["le",0,"$n"],3]],
                ["bisector",["xy",0,["div",1,"$n"]],["xy",["div",2,"$n"],0]]]
        ],
        "questions":[{"ask":"min"}]
    });
    family::prove(&template, None, None)?;
    Ok(())
}
