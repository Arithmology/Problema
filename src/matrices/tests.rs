use super::*;
use crate::{
    generate::propose,
    tests::{certify, reject_lean},
};

// Independent oracle by recursive expansion and transposed cofactors.
fn minor(a: &[Vec<i64>], row: usize, col: usize) -> Vec<Vec<i64>> {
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
fn det(a: &[Vec<i64>]) -> i64 {
    if a.is_empty() {
        return 1;
    }
    a[0].iter()
        .enumerate()
        .map(|(i, x)| x * (-1i64).pow(i as u32) * det(&minor(a, 0, i)))
        .sum()
}
fn inverse(a: &[Vec<i64>]) -> Vec<Option<Fraction>> {
    let (n, d) = (a.len(), det(a));
    if d == 0 {
        return vec![];
    }
    let cofactor = |i: usize, j: usize| (-1i64).pow((i + j) as u32) * det(&minor(a, j, i));
    (0..n * n)
        .map(|k| Fraction::new(cofactor(k / n, k % n).into(), d.into()))
        .collect()
}
fn matrix(a: &[Vec<i64>]) -> V {
    let mut rows = vec![j!("matrix")];
    for r in a {
        let mut row = vec![j!("row")];
        row.extend(r.iter().map(|x| j!(x)));
        rows.push(V::Array(row));
    }
    V::Array(rows)
}
// Entries from -3 to 3 by a fixed congruence. The last row of a singular
// table is the sum of its first two.
fn table(n: usize, seed: u64, singular: bool) -> Vec<Vec<i64>> {
    let mut s = seed;
    let mut a: Vec<Vec<i64>> = (0..n)
        .map(|_| {
            (0..n)
                .map(|_| {
                    s = s
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    (s >> 33) as i64 % 7 - 3
                })
                .collect()
        })
        .collect();
    if singular {
        a[n - 1] = (0..n).map(|j| a[0][j] + a[1][j]).collect();
    }
    a
}
fn answer(x: &Fraction) -> V {
    j!([value(&x.0), value(&x.1)])
}

#[test]
fn pivoting_against_minors() -> Result<()> {
    let check = |a: &[Vec<i64>]| -> Result<()> {
        let rows = matrix(a);
        let e = j!([
            "matrices",
            ["determinant", rows],
            ["entries", ["inverse", rows]]
        ]);
        let mut expected = vec![Fraction::new(det(a).into(), 1.into())];
        expected.extend(inverse(a));
        assert_eq!(values(&e)?, expected, "{a:?}");
        Ok(())
    };
    for (n, base) in [(1usize, 7usize), (2, 5), (3, 2)] {
        for mut digits in 0..base.pow((n * n) as u32) {
            let a: Vec<Vec<_>> = (0..n)
                .map(|_| {
                    (0..n)
                        .map(|_| {
                            let x = (digits % base) as i64 - ((base - 1) / 2) as i64;
                            digits /= base;
                            x
                        })
                        .collect()
                })
                .collect();
            check(&a)?;
        }
    }
    for n in 4..=8 {
        for seed in 0..6 {
            let singular = seed % 3 == 2;
            let a = table(n, seed + 10 * n as u64, singular);
            assert!(!singular || det(&a) == 0);
            check(&a)?;
        }
    }
    Ok(())
}

fn product(a: &[Vec<i64>], b: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let col = |j: usize| b.iter().map(move |r| r[j]);
    let entry = |r: &Vec<i64>, j| r.iter().zip(col(j)).map(|(x, y)| x * y).sum();
    a.iter()
        .map(|r| (0..b[0].len()).map(|j| entry(r, j)).collect())
        .collect()
}
fn sum(xs: impl IntoIterator<Item = Fraction>) -> Fraction {
    xs.into_iter().fold(Fraction(Z::zero(), Z::one()), |s, x| {
        Fraction::new(&s.0 * &x.1 + &x.0 * &s.1, &s.1 * &x.1).unwrap()
    })
}

// The independent oracle supplies every expected value. Each question is
// its own Lean run, and the inverse of order 8 is the slowest the work
// limit admits.
#[test]
fn every_order_certifies() -> Result<()> {
    let s: Vec<_> = (4..=8).map(|n| table(n, 9 + n as u64, true)).collect();
    let a: Vec<_> = (4..=8).map(|n| table(n, 3 + n as u64, false)).collect();
    for (x, y) in s.iter().zip(&a) {
        assert_eq!(det(x), 0);
        assert_ne!(det(y), 0);
    }
    let both = |x: &[Vec<i64>]| {
        [
            j!(["determinant", matrix(x)]),
            j!(["trace", ["inverse", matrix(x)]]),
        ]
    };
    let m = |i: usize| matrix(&a[i]);
    let cube = product(&product(&a[0], &a[0]), &a[0]);
    let mut small = vec![j!("matrices")];
    small.extend(s[..3].iter().flat_map(|x| both(x)));
    let problems = [
        j!({"where":small,"ask":"all"}),
        j!({"where":["matrices",both(&s[3])[0],both(&s[3])[1]],"ask":"all"}),
        j!({"where":["matrices",["trace",["inverse",matrix(&s[4])]]],"ask":"all"}),
        j!({"where":["matrices",["determinant",["transpose",matrix(&s[4])]]],"ask":"all"}),
        j!({"where":["matrices",["determinant",m(0)]],"ask":"unique"}),
        j!({"where":["matrices",["entries",["inverse",m(1)]]],"ask":"max"}),
        j!({"where":["matrices",["trace",["inverse",m(2)]],["determinant",m(2)]],"ask":"all"}),
        j!({"where":["matrices",["entry",["inverse",m(3)],6,0]],"ask":"unique"}),
        j!({"where":["matrices",["entries",["inverse",m(4)]]],"ask":"count"}),
        j!({"where":["matrices",["determinant",["transpose",m(4)]],
            ["determinant",["scale",["div",1,2],m(4)]]],"ask":"all"}),
        j!({"where":["matrices",["trace",["inverse",["mul",["power",m(0),2],m(0)]]]],"ask":"unique"}),
    ];
    let mut bs = vec![];
    for p in &problems {
        let start = std::time::Instant::now();
        bs.extend(certify(vec![p.clone()])?);
        println!("{:.1} s {p}", start.elapsed().as_secs_f64());
    }
    for b in [&bs[0], &bs[1], &bs[3]] {
        assert_eq!(b["answer"], j!([[0, 1]]));
    }
    assert_eq!(bs[2]["answer"], j!([]));
    let d: Vec<_> = a
        .iter()
        .map(|x| Fraction(det(x).into(), Z::one()))
        .collect();
    let inv: Vec<_> = a.iter().map(|x| inverse(x)).collect();
    let trace = |xs: &[Option<Fraction>]| {
        let n = (1..=8).find(|n| n * n == xs.len()).unwrap();
        sum((0..n).map(|i| xs[i * (n + 1)].clone().unwrap()))
    };
    assert_eq!(bs[4]["answer"], answer(&d[0]));
    assert_eq!(
        bs[5]["answer"],
        answer(inv[1].iter().flatten().max().unwrap())
    );
    // All values are listed in the order of the queries.
    assert_eq!(
        bs[6]["answer"],
        j!([answer(&trace(&inv[2])), answer(&d[2])])
    );
    assert_eq!(bs[7]["answer"], answer(inv[3][6 * 7].as_ref().unwrap()));
    let distinct: std::collections::BTreeSet<_> = inv[4].iter().flatten().collect();
    assert_eq!(bs[8]["answer"], distinct.len());
    let scaled = Fraction::new(d[4].0.clone(), 256.into()).unwrap();
    assert_eq!(bs[9]["answer"], j!([answer(&d[4]), answer(&scaled)]));
    assert_eq!(bs[10]["answer"], answer(&trace(&inverse(&cube))));
    let mut bad = bs[4].clone();
    bad["answer"] = answer(&Fraction(&d[0].0 + 1, Z::one()));
    let c = verify::prepare(&problems[4], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&problems[8], bs[8].clone(), Judgment::Fidelity, 0)?;
    let swapped = c
        .code
        .replacen("(Matrix.Expr.inverse", "(Matrix.Expr.transpose", 1);
    assert_ne!(swapped, c.code);
    reject_lean(&swapped, &c.targets);
    Ok(())
}

// The declaration for Nietslov names minors of the entries. Apart from
// definition names, its only numbers are entries, at most 6 in a singular
// table, and the witness constant. It holds no determinant, minor or
// singularity decision that Problema computed.
#[test]
fn declarations_hold_only_entries() -> Result<()> {
    let numbers = |doc: &V| {
        let s = doc.to_string();
        let mut out = vec![];
        let mut digits = String::new();
        let mut named = false;
        for c in s.chars() {
            if c.is_ascii_digit() {
                digits.push(c);
            } else {
                if !digits.is_empty() && !named {
                    out.push(digits.parse::<u64>().unwrap_or(u64::MAX));
                }
                digits.clear();
                named = c.is_ascii_alphabetic();
            }
        }
        out
    };
    for n in 4..=8 {
        let a = matrix(&table(n, 40 + n as u64, false));
        let s = matrix(&table(n, 50 + n as u64, true));
        for q in [
            j!(["determinant", a]),
            j!(["entry", ["inverse", a], n - 1, 0]),
            j!(["trace", ["inverse", s]]),
        ] {
            let doc = crate::manifest(&j!({"where":["matrices",q],"ask":"all"}))?;
            assert!(numbers(&doc).iter().all(|x| *x <= 6), "{doc}");
        }
    }
    // Every entry of an inverse of order 8 would exceed Nietslov's 2 MiB
    // of expanded text for one equation.
    let a = matrix(&table(8, 48, false));
    let e = crate::manifest(&j!({"where":["matrices",["entries",["inverse",a]]],"ask":"all"}));
    assert!(
        e.unwrap_err()
            .to_string()
            .contains("exceeds manifest limits")
    );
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
    // An inverse of order 8 or two determinants of order 8 use all the work.
    let det = j!(["determinant", large]);
    let inv = j!(["trace", ["inverse", large]]);
    raw(&j!(["matrices", det, det]))?;
    raw(&j!(["matrices", inv, ["determinant", ["identity", 1]]]))?;
    for e in [
        j!(["matrices", det, det, ["determinant", ["identity", 2]]]),
        j!(["matrices", inv, ["trace", ["inverse", ["identity", 1]]]]),
        j!(["matrices", ["trace", ["inverse", ["mul", large, large]]]]),
        j!(["matrices", ["determinant", ["matrix", ["row", 1, 2]]]]),
        j!([
            "matrices",
            ["trace", ["inverse", ["matrix", ["row", 1, 2]]]]
        ]),
    ] {
        assert!(raw(&e).is_err(), "{e}");
    }
    assert_eq!(propose(&count(det))?["answer"], 1);
    let big = value("1000000000000000000000000000000");
    let enormous = j!(["matrix", ["row", ["mul", big, big]]]);
    assert!(propose(&count(j!(["trace", ["power", enormous, 64]]))).is_err());
    Ok(())
}
