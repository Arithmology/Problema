use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

#[test]
fn compare_with_unrestricted_equations() -> Result<()> {
    // All six conic coefficients in {-1,0,1}. Here |z| ≤ 2. A nonzero
    // restriction has |B| ≤ 8 and |C| ≤ 7, so |u| ≤ 9 and |v| ≤ 11.
    // A surviving line contributes at least 21 pairs in this box.
    for i in 0..729 {
        let mut code = i;
        let [a, b, c, d, e, f] = std::array::from_fn(|_| {
            let v = code % 3 - 1;
            code /= 3;
            v
        });
        for m in -1..=1 {
            let k = (i / 3) % 3 - 1;
            let n = i % 5 - 2;
            let mut expected = Set::new();
            for u in -10..=10 {
                for v in -12..=12 {
                    let z = m * u + v;
                    if z * z + k * z == n && a * u * u + b * u * v + c * v * v + d * u + e * v == f
                    {
                        expected.insert((Z::from(u), Z::from(v)));
                    }
                }
            }
            let conic = [a, b, c, d, e, f].map(Z::from);
            let ts = roots(Z::one(), k.into(), (-n).into());
            let actual = pairs(&m.into(), &ts, std::slice::from_ref(&conic));
            assert_eq!(
                actual,
                (expected.len() <= 4).then_some(expected),
                "{m} {k} {n} {conic:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn replay_branches_and_reject_tampering() -> Result<()> {
    for p in family::expand(&example("nonlinear"))? {
        assert_eq!(language::parse(&language::render(&p)?)?, p);
    }
    let split = j!(["split", 1, 0, 25]);
    let circle = j!(["conic", 1, 0, 1, 0, 0, 13]);
    let product = j!(["conic", 0, 1, 0, 0, 0, 6]);
    let equations = j!(["equations", circle, product]);
    let line = j!(["line", 1, 5]);
    let half = j!(["div", 1, 2]);
    let missing = j!(["div", 1, 0]);
    let component = j!(["equations", ["conic", 0, 1, 0, 0, 0, 0]]);
    let mixed = j!(["split", 0, -1, 0]);
    let problems = vec![
        j!({"where":["nonlinear",split,equations,["pairs"]],"ask":"unique"}),
        j!({"where":["nonlinear",split,equations,["project",half,-1,0]],"ask":"min"}),
        j!({"where":["nonlinear",line,equations,["project",1,1,0]],"ask":"unique"}),
        j!({"where":["nonlinear",mixed,component,["pairs"],["project",1,0,0],["infinite"],["contains",-99,0],["contains",0,1]],"ask":"unique"}),
        j!({"where":["nonlinear",mixed,component,["contains",1,1]],"ask":"one"}),
        j!({"where":["nonlinear",["line",0,0],["equations",["conic",2,0,0,-1,0,1]],["project",1,0,0]],"ask":"unique"}),
        j!({"where":["nonlinear",["line",0,0],["equations",["conic",0,1,0,0,0,0],["conic",0,0,0,2,0,1]],["project",1,0,0]],"ask":"one"}),
        j!({"where":["nonlinear",["line",half,1],equations,["infinite"]],"ask":"count"}),
        j!({"where":["nonlinear",line,["equations",["conic",0,1,0,0,0,missing]],["pairs"]],"ask":"count"}),
        j!({"where":["nonlinear",line,equations,["project",missing,1,0],["contains",half,1],["contains",2,3]],"ask":"unique"}),
    ];
    let certs = certify(problems.clone())?;
    assert_eq!(certs[0]["answer"], j!([4, 1]));
    assert_eq!(certs[1]["answer"], j!([-2, 1]));
    assert_eq!(certs[2]["answer"], j!([5, 1]));
    assert_eq!(certs[3]["answer"], j!([1, 1]));
    assert_eq!(certs[4]["answer"], j!([0, 1]));
    assert_eq!(certs[5]["answer"], j!([1, 1]));
    assert_eq!(certs[6]["refutation"], j!(["empty"]));
    assert_eq!(certs[7]["answer"], 0);
    assert_eq!(certs[8]["answer"], 0);
    assert_eq!(certs[9]["answer"], j!([1, 1]));
    let mut bad = certs[0].clone();
    bad["answer"] = j!([2, 1]);
    let c = verify::prepare(&problems[0], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&problems[0], certs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen(".pairs", ".infinite", 1), &c.targets);
    Ok(())
}

#[test]
fn bounds_and_shapes() -> Result<()> {
    let line = j!(["line", 1, 1]);
    let p = j!(["conic", 0, 1, 0, 0, 0, 0]);
    let rows = j!(["equations", p]);
    for bad in [
        j!(["nonlinear"]),
        j!(["nonlinear", line]),
        j!(["nonlinear", ["line", 1], rows]),
        j!(["nonlinear", ["split", 0, 0], rows]),
        j!(["nonlinear", ["split", 0, 0, "bad"], rows]),
        j!(["nonlinear", ["unknown", 0, 1], rows]),
        j!(["nonlinear", line, ["equations"]]),
        j!(["nonlinear", line, ["equations", ["conic", 1, 2]]]),
        j!(["nonlinear", line, ["equations", ["row", 0, 1, 0, 0, 0, 1]]]),
        j!(["nonlinear", line, rows, ["infinite", 1]]),
        j!(["nonlinear", line, rows, ["pairs", 0]]),
        j!(["nonlinear", line, rows, ["project", 0, 0]]),
        j!(["nonlinear", line, rows, ["contains", 1, 2, 3]]),
        j!(["nonlinear", line, rows, ["contains", 1, ["invalid", 2]]]),
        j!(["nonlinear", line, rows, ["unknown"]]),
    ] {
        assert!(raw(&bad).is_err(), "{bad}");
    }
    let mut eqs = vec![j!("equations")];
    eqs.extend(vec![p.clone(); 8]);
    let mut list = vec![j!("nonlinear"), line.clone(), j!(eqs)];
    list.extend(vec![j!(["project", 1, 0, 0]); 16]);
    assert_eq!(propose(&j!({"where":list,"ask":"count"}))?["answer"], 2);
    list.push(j!(["infinite"]));
    assert!(raw(&V::Array(list)).is_err());
    eqs.push(p);
    assert!(raw(&j!(["nonlinear", line, eqs])).is_err());
    let mut deep = j!(0);
    for _ in 0..11 {
        deep = j!(["neg", deep]);
    }
    assert!(raw(&j!(["nonlinear", line, rows, ["project", deep, 1, 0]])).is_ok());
    assert!(
        raw(&j!([
            "nonlinear",
            line,
            rows,
            ["project", ["neg", deep], 1, 0]
        ]))
        .is_err()
    );
    let mut many = vec![j!("nonlinear"), line, rows];
    many.extend(vec![j!(["project", deep, deep, deep]); 4]);
    assert!(raw(&V::Array(many)).is_err());
    Ok(())
}
