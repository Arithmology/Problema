use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn whole(n: i32) -> Option<Fraction> {
    Some(Fraction(n.into(), Z::one()))
}

#[test]
fn compare_with_integer_eigenvectors() -> Result<()> {
    // For entries of magnitude ≤ 2, rational roots are integers of magnitude
    // ≤ 4. Each eigenspace has a spanning set in the box below.
    for mut id in 0..625 {
        let [a, b, c, d] = std::array::from_fn(|_| {
            let n = id % 5 - 2;
            id /= 5;
            n
        });
        let mut vectors = vec![];
        let mut roots = vec![];
        for t in -4..=4 {
            for x in -6..=6 {
                for y in -6..=6 {
                    if (x != 0 || y != 0) && a * x + b * y == t * x && c * x + d * y == t * y {
                        vectors.push((t, x, y));
                        if roots.last() != Some(&t) {
                            roots.push(t);
                        }
                    }
                }
            }
        }
        let split = vectors
            .first()
            .is_some_and(|&(_, v, w)| vectors.iter().any(|&(_, x, y)| v * y != w * x));
        let m = j!(["matrix", ["row", a, b], ["row", c, d]]);
        let e = j!(["spectrum", m, ["diagonalizable"], ["eigenvalues"]]);
        let mut expected = vec![whole(i32::from(split))];
        if let Some(t) = roots.first() {
            expected.extend([whole(*t), whole(*roots.last().unwrap())]);
        }
        assert_eq!(values(&e)?, expected, "{m}");
        for t in roots {
            let e = j!([
                "spectrum",
                m,
                ["eigenvector", t, 0],
                ["eigenvector", t, 1],
                ["projector", t, 0, 0],
                ["projector", t, 0, 1],
                ["projector", t, 1, 0],
                ["projector", t, 1, 1]
            ]);
            let r = values(&e)?;
            assert!(
                vectors
                    .iter()
                    .any(|&(u, x, y)| t == u && whole(x) == r[0] && whole(y) == r[1]),
                "{e}"
            );
            if !split {
                assert_eq!(r[2..], [None, None, None, None]);
                continue;
            }
            for &(s, x, y) in &vectors {
                for (i, z) in [(2, x), (4, y)] {
                    let p = r[i].as_ref().unwrap();
                    let q = r[i + 1].as_ref().unwrap();
                    assert_eq!(
                        &p.0 * x * &q.1 + &q.0 * y * &p.1,
                        &p.1 * &q.1 * if t == s { z } else { 0 },
                        "{e}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn replay_and_reject_tampering() -> Result<()> {
    for p in family::expand(&example("spectrum"))? {
        assert_eq!(language::parse(&language::render(&p)?)?, p);
    }
    let half = j!(["div", 1, 2]);
    let m = j!(["matrix", ["row", 0, half], ["row", 2, 0]]);
    let scalar = j!(["matrix", ["row", -2, 0], ["row", 0, -2]]);
    let lower = j!(["matrix", ["row", 0, 0], ["row", -1, 3]]);
    let missing = j!(["div", 1, 0]);
    let problems = vec![
        j!({"where":["spectrum",m,["projector",1,0,1]],"ask":"unique"}),
        j!({"where":["spectrum",m,["eigenvalues"],["basis",0,1],["diagonal",0],["diagonalizable"]],"ask":"count"}),
        j!({"where":["spectrum",scalar,["eigenpair",-2,half,0],["basis",1,1],["projector",-2,0,0]],"ask":"unique"}),
        j!({"where":["spectrum",lower,["eigenvector",0,0],["diagonal",0],["projector",0,1,0]],"ask":"min"}),
        j!({"where":["spectrum",m,["eigenpair",1,0,0],["eigenpair",1,1,-2]],"ask":"unique"}),
        j!({"where":["spectrum",m,["projector",0,0,0],["eigenvector",missing,1],["eigenpair",1,1,missing]],"ask":"one"}),
        j!({"where":["spectrum",["matrix",["row",1,missing],["row",0,0]],["diagonalizable"]],"ask":"count"}),
        j!({"where":["spectrum",["matrix",["row",0,half],["row",half,0]],["eigenvalues"]],"ask":"prove-le","bound":0}),
    ];
    let certificates = certify(problems.clone())?;
    assert_eq!(certificates[0]["answer"], j!([1, 4]));
    assert_eq!(certificates[1]["answer"], 3);
    assert_eq!(certificates[2]["answer"], j!([1, 1]));
    assert_eq!(certificates[3]["answer"], j!([-3, 1]));
    assert_eq!(certificates[4]["answer"], j!([0, 1]));
    assert_eq!(certificates[5]["refutation"], j!(["empty"]));
    assert_eq!(certificates[6]["answer"], 0);
    assert_eq!(
        certificates[7]["refutation"],
        j!(["counterexample", [1, 2]])
    );
    let mut bad = certificates[0].clone();
    bad["answer"] = j!([1, 2]);
    let c = verify::prepare(&problems[0], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&problems[1], certificates[1].clone(), Judgment::Fidelity, 0)?;
    reject_lean(
        &c.code.replacen("(.diagonal 0)", "(.diagonal 1)", 1),
        &c.targets,
    );
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    let m = j!(["matrix", ["row", 1, 0], ["row", 0, 1]]);
    for bad in [
        j!(["spectrum"]),
        j!(["spectrum", ["matrix", ["row", 1, 0]]]),
        j!(["spectrum", ["matrix", ["row", 1, 0], ["row", 2]]]),
        j!(["spectrum", ["matrix", ["row", 1, 0], ["row", 2, "x"]]]),
        j!(["spectrum", ["matrix", ["row", 1, 0], ["column", 2, 3]]]),
        j!(["spectrum", m, ["unknown"]]),
        j!(["spectrum", m, ["basis", 0, 2]]),
        j!(["spectrum", m, ["diagonal", -1]]),
        j!(["spectrum", m, ["projector", 0, param(0), 0]]),
        j!(["spectrum", m, ["eigenvector", 0, ["add", 0, 1]]]),
        j!(["spectrum", m, ["eigenpair", 1, 2]]),
        j!(["spectrum", m, ["diagonalizable", 0]]),
        j!(["spectrum", m, ["eigenvalues", 0]]),
    ] {
        assert!(raw(&bad).is_err(), "{bad}");
    }
    let mut list = vec![j!("spectrum"), m.clone()];
    list.extend(vec![j!(["eigenvalues"]); 32]);
    assert_eq!(propose(&j!({"where":list,"ask":"count"}))?["answer"], 1);
    list.push(j!(["diagonalizable"]));
    assert!(raw(&V::Array(list)).is_err());
    let mut list = vec![j!("spectrum"), m];
    list.extend(vec![j!(["eigenpair", 1, 0, 1]); 41]);
    assert!(raw(&V::Array(list.clone())).is_ok());
    list.push(j!(["eigenvector", 1, 1]));
    assert!(raw(&V::Array(list)).is_err());
    Ok(())
}
