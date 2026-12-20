use super::*;
use crate::{
    generate::propose,
    tests::{certify, reject_lean},
};

// Independent oracle by recursive expansion and transposed cofactors.
fn minor(a: &[Vec<i32>], row: usize, col: usize) -> Vec<Vec<i32>> {
    a.iter()
        .enumerate()
        .filter(|(i, _)| *i != row)
        .map(|(_, r)| {
            r.iter()
                .enumerate()
                .filter(|(j, _)| *j != col)
                .map(|(_, x)| *x)
                .collect()
        })
        .collect()
}
fn det(a: &[Vec<i32>]) -> i32 {
    if a.is_empty() {
        return 1;
    }
    a[0].iter()
        .enumerate()
        .map(|(i, x)| x * (-1i32).pow(i as u32) * det(&minor(a, 0, i)))
        .sum()
}

#[test]
fn pivoting_against_minors() -> Result<()> {
    for (n, base) in [(1usize, 7usize), (2, 5), (3, 2)] {
        for mut digits in 0..base.pow((n * n) as u32) {
            let a: Vec<Vec<_>> = (0..n)
                .map(|_| {
                    (0..n)
                        .map(|_| {
                            let x = (digits % base) as i32 - ((base - 1) / 2) as i32;
                            digits /= base;
                            x
                        })
                        .collect()
                })
                .collect();
            let mut rows = vec![j!("matrix")];
            for r in &a {
                let mut row = vec![j!("row")];
                row.extend(r.iter().map(|x| j!(x)));
                rows.push(V::Array(row));
            }
            let e = j!([
                "matrices",
                ["determinant", rows],
                ["entries", ["inverse", rows]]
            ]);
            let d = det(&a);
            let mut expected = vec![Some(scalar(d))];
            if d != 0 {
                for i in 0..n {
                    for j in 0..n {
                        let c = (-1i32).pow((i + j) as u32) * det(&minor(&a, j, i));
                        expected.push(Fraction::new(c.into(), d.into()));
                    }
                }
            }
            assert_eq!(values(&e)?, expected, "{a:?}");
        }
    }
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let a = j!([
        "matrix",
        ["row", 0, 1, 0],
        ["row", 2, 0, 1],
        ["row", 0, 3, 4]
    ]);
    let b = j!(["matrix", ["row", 1, 2], ["row", 2, 4]]);
    let c = j!(["matrix", ["row", 1, 1], ["row", 1, 0]]);
    let d = j!(["matrix", ["row", ["div", 1, 2], -1, 2]]);
    let problems = vec![
        j!({"where":["matrices",["determinant",a]],"ask":"unique"}),
        j!({"where":["matrices",["entry",["inverse",a],0,2]],"ask":"min"}),
        j!({"where":["matrices",["entries",["inverse",b]]],"ask":"one"}),
        j!({"where":["matrices",["determinant",b],["trace",["inverse",b]],["trace",["power",b,0]]],"ask":"all"}),
        j!({"where":["matrices",["entry",["power",c,64],0,1]],"ask":"unique"}),
        j!({"where":["matrices",["trace",["mul",d,["transpose",d]]]],"ask":"unique"}),
        j!({"where":["matrices",["entries",["add",["scale",2,d],["sub",d,d]]]],"ask":"max"}),
        j!({"where":["matrices",["entry",["matrix",["row",1,["div",1,0]]],0,0]],"ask":"count"}),
        j!({"where":["matrices",["trace",["inverse",["matrix",["row",["div",-1,3]]]]]],"ask":"prove-le","bound":-4}),
    ];
    let bs = certify(problems.clone())?;
    assert_eq!(bs[0]["answer"], j!([-8, 1]));
    assert_eq!(bs[1]["answer"], j!([-1, 8]));
    assert_eq!(bs[2]["refutation"], j!(["empty"]));
    assert_eq!(bs[3]["answer"], j!([[0, 1], [2, 1]]));
    assert_eq!(bs[4]["answer"], j!([10610209857723_i64, 1]));
    assert_eq!(bs[5]["answer"], j!([21, 4]));
    assert_eq!(bs[6]["answer"], j!([4, 1]));
    assert_eq!(bs[7]["answer"], j!(0));
    assert_eq!(bs[8]["refutation"], j!(["counterexample", [-3, 1]]));
    let mut bad = bs[0].clone();
    bad["answer"] = j!([8, 1]);
    let c = verify::prepare(&problems[0], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&problems[4], bs[4].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen(" 64)", " 63)", 1), &c.targets);
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    let count = |q: V| j!({"where":["matrices",q],"ask":"count"});
    let a = j!(["matrix", ["row", 1, 2]]);
    let b = j!(["identity", 2]);
    for q in [
        j!(["trace", a]),
        j!(["trace", ["matrix"]]),
        j!(["trace", ["matrix", ["row"]]]),
        j!(["entries", ["matrix", ["row", 1, 2], ["row", 1]]]),
        j!(["entry", a, 1, 0]),
        j!(["entry", a, 0, 2]),
        j!(["entry", a, 0, -1]),
        j!(["entry", a, 0, ["add", 0, 1]]),
        j!(["entries", ["identity", 0]]),
        j!(["trace", ["identity", 9]]),
        j!(["trace", ["identity", param(0)]]),
        j!(["entries", ["inverse", a]]),
        j!(["determinant", a]),
        j!(["determinant", ["identity", 4]]),
        j!(["trace", ["inverse", ["identity", 4]]]),
        j!(["entries", ["add", a, b]]),
        j!(["entries", ["mul", b, a]]),
        j!(["trace", ["scale", "bad", b]]),
        j!(["entries", ["power", a, 2]]),
        j!(["trace", ["power", b, -1]]),
        j!(["trace", ["power", b, 65]]),
        j!(["trace", ["power", b, param(0)]]),
        j!(["trace", ["power", ["identity", 8], 9]]),
        j!([
            "entries",
            ["power", ["power", ["matrix", ["row", 1]], 9], 8]
        ]),
        j!(["trace", ["unknown", b]]),
        j!(["entry", b, 0]),
        j!(["rank", b]),
    ] {
        assert!(raw(&count(q.clone())["where"]).is_err(), "{q}");
    }
    let mut deep = b;
    for _ in 0..10 {
        deep = j!(["transpose", deep]);
    }
    assert!(propose(&count(j!(["trace", deep]))).is_err());
    let large = j!(["identity", 8]);
    assert!(raw(&j!(["matrices", ["entries", large], ["trace", large]])).is_err());
    assert_eq!(propose(&count(j!(["entries", large])))?["answer"], 2);
    let big = value("1000000000000000000000000000000");
    let enormous = j!(["matrix", ["row", ["mul", big, big]]]);
    assert!(propose(&count(j!(["trace", ["power", enormous, 64]]))).is_err());
    Ok(())
}
