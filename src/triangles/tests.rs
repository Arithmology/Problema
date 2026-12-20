use super::*;
use crate::tests::{certify, example, reject_lean};

fn f(n: i32, d: i32) -> Option<Fraction> {
    Fraction::new(Z::from(n), Z::from(d))
}

// On this grid a ray has squared length at most 32. Recover integer
// lengths by enumeration and compare projections in every cyclic frame.
#[test]
fn triangles_against_projections() -> Result<()> {
    let grid = (-2i32..=2)
        .flat_map(|x| (-2..=2).map(move |y| (x, y)))
        .collect::<Vec<_>>();
    let norm = |(x, y): (i32, i32)| x * x + y * y;
    let diff = |a: (i32, i32), b: (i32, i32)| (a.0 - b.0, a.1 - b.1);
    let len = |q| (0..=32).find(|u| u * u == q);
    for &(x, y) in &grid {
        for &(u, v) in &grid {
            let ps = [(0, 0), (x, y), (u, v)];
            let mut input = j!([
                "triangles",
                ["triangle", ["xy", 0, 0], ["xy", x, y], ["xy", u, v]],
                ["area"],
                ["signedarea"],
                ["circumradiussquared"],
                ["circumradius"]
            ]);
            let cross = x * v - y * u;
            // Directly solve for the equidistant point in translated coordinates.
            let (m, n) = (norm(ps[1]), norm(ps[2]));
            let oq = norm((m * v - n * y, n * x - m * u));
            let od = 2 * cross.abs();
            let mut expected = vec![
                f(cross.abs(), 2),
                f(cross, 2),
                f(oq, od * od),
                (0..=128).find(|r| r * r == oq).and_then(|r| f(r, od)),
            ];
            for i in 0..3 {
                let b = diff(ps[(i + 1) % 3], ps[i]);
                let c = diff(ps[(i + 2) % 3], ps[i]);
                let d = b.0 * c.0 + b.1 * c.1;
                let h = (b.0 * c.1 - b.1 * c.0).abs();
                let prod = norm(b) * norm(c);
                let base = norm(diff(b, c));
                for (tag, answer) in [
                    ("side", len(base).and_then(|l| f(l, 1))),
                    ("quadrance", f(base, 1)),
                    ("sine", len(prod).and_then(|l| f(h, l))),
                    ("cosine", len(prod).and_then(|l| f(d, l))),
                    ("spread", f(prod - d * d, prod)),
                    ("cosinesquared", f(d * d, prod)),
                    ("tangent", f(h, d)),
                    ("cotangent", f(d, h)),
                    (
                        "altitude",
                        if h == 0 {
                            f(0, base)
                        } else {
                            len(base).and_then(|l| f(h, l))
                        },
                    ),
                    ("altitudesquared", f(h * h, base)),
                ] {
                    input.as_array_mut().unwrap().push(j!([tag, i]));
                    expected.push(answer);
                }
            }
            assert_eq!(values(&input)?, expected, "{input}");
        }
    }
    Ok(())
}

#[test]
fn triangles_certificates() -> Result<()> {
    let a = j!(["xy", 0, 0]);
    let right = j!(["triangle", a, ["xy", 3, 0], ["xy", 0, 4]]);
    let obtuse = j!(["triangle", a, ["xy", -3, 4], ["xy", 5, 0]]);
    let diag = j!(["triangle", a, ["xy", 1, 1], ["xy", -1, 1]]);
    let tasks = vec![
        j!({"where":["triangles",right,["altitude",0]],"ask":"unique"}),
        j!({"where":["triangles",right,["side",0],["quadrance",0],["circumradius"],["circumradiussquared"],["altitudesquared",0]],"ask":"all"}),
        j!({"where":["triangles",obtuse,["sine",0],["cosine",0],["tangent",0],["cotangent",0],["signedarea"],["area"]],"ask":"all"}),
        j!({"where":["triangles",diag,["side",1],["sine",1],["sine",0],["cosine",0],["tangent",0]],"ask":"all"}),
        j!({"where":["triangles",["triangle",a,["xy",1,0],["xy",-2,0]],["circumradius"],["cotangent",0],["cosine",0],["altitude",0]],"ask":"all"}),
        j!({"where":["triangles",["triangle",a,a,["xy",1,1]],["spread",0],["altitude",2],["circumradiussquared"]],"ask":"one"}),
        j!({"where":["triangles",["triangle",a,["xy",["div",2,3],0],["xy",0,["div",1,2]]],["side",0]],"ask":"prove-le","bound":["div",4,5]}),
        j!({"where":["triangles",["triangle",a,a,["xy",["when",["lt",1,0],2],4]],["side",2],["signedarea"]],"ask":"count"}),
        j!({"where":["triangles",right,["spread",1],["cosinesquared",2]],"ask":"unique"}),
    ];
    let bs = certify(tasks.clone())?;
    assert_eq!(bs[0]["answer"], j!([12, 5]));
    assert_eq!(
        bs[1]["answer"],
        j!([[5, 1], [25, 1], [5, 2], [25, 4], [144, 25]])
    );
    assert_eq!(
        bs[2]["answer"],
        j!([[4, 5], [-3, 5], [-4, 3], [-3, 4], [-10, 1], [10, 1]])
    );
    assert_eq!(bs[3]["answer"], j!([[1, 1], [0, 1]]));
    assert_eq!(bs[4]["answer"], j!([[-1, 1], [0, 1]]));
    assert_eq!(bs[5]["refutation"], j!(["empty"]));
    assert_eq!(bs[6]["refutation"], j!(["counterexample", [5, 6]]));
    assert_eq!(bs[7]["answer"], j!(0));
    assert_eq!(bs[8]["answer"], j!([16, 25]));
    let case = verify::prepare(&tasks[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&case.code.replacen(".altitude", ".side", 1), &case.targets);
    let mut bad = bs[0].clone();
    bad["answer"] = j!([5, 12]);
    let case = verify::prepare(&tasks[0], bad, Judgment::Validity, 0)?;
    reject_lean(&case.code, &case.targets);
    Ok(())
}

#[test]
fn triangles_limits() -> Result<()> {
    assert_eq!(family::expand(&example("triangles"))?.len(), 24);
    let a = j!(["xy", 1, 0]);
    let t = j!(["triangle", a, a, a]);
    for e in [
        j!(["triangles"]),
        j!(["triangles", a]),
        j!(["triangles", ["triangle", a, a]]),
        j!(["triangles", ["triangle", a, a, ["xy", 1]]]),
        j!(["triangles", ["triangle", a, a, ["xy", "injected", 0]]]),
        j!(["triangles", t, ["side", 3]]),
        j!(["triangles", t, ["sine", -1]]),
        j!(["triangles", t, ["spread", ["sub", 2, 1]]]),
        j!(["triangles", t, ["cosine"]]),
        j!(["triangles", t, ["area", 0]]),
        j!(["triangles", t, ["radius"]]),
        j!(["triangles", t, ["side", 0, 1]]),
    ] {
        assert!(
            generate::propose(&j!({"where":e,"ask":"all"})).is_err(),
            "{e}"
        );
    }
    let mut e = j!(["triangles", t]);
    assert!(values(&e)?.is_empty());
    e.as_array_mut().unwrap().extend(vec![j!(["side", 2]); 64]);
    raw(&e)?;
    e.as_array_mut().unwrap().push(j!(["area"]));
    assert!(raw(&e).is_err());
    let mut term = j!(1);
    for _ in 0..4 {
        term = j!(["add", term, term]);
    }
    let b = j!(["xy", term, term]);
    let mut full = j!([
        "triangles",
        ["triangle", b, b, ["xy", ["neg", 1], 0]],
        ["area"]
    ]);
    raw(&full)?;
    full[1][3][2] = j!(["neg", 0]);
    assert!(raw(&full).is_err());
    let mut arg = j!(1);
    for _ in 0..11 {
        arg = j!(["neg", arg]);
    }
    raw(&j!(["triangles", ["triangle", a, a, ["xy", arg, 0]]]))?;
    assert!(
        raw(&j!([
            "triangles",
            ["triangle", a, a, ["xy", ["neg", arg], 0]]
        ]))
        .is_err()
    );
    Ok(())
}
