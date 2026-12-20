use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn column(xs: &[i64], denominator: i64) -> V {
    let mut row = vec![j!("values")];
    row.extend(xs.iter().map(|x| j!(["div", x, denominator])));
    V::Array(row)
}

#[test]
fn euclidean_pairs() -> Result<()> {
    // Construct P from a chosen Q and a shorter R over common denominator 6.
    for seed in -3..=3i64 {
        for m in 0..=4 {
            let mut d: Vec<i64> = (0..m).map(|i| seed + i as i64).collect();
            d.push(2 * seed + 1);
            let d_expr = column(&d, 2);
            let q = [seed, -3, seed + 1];
            let mut p = vec![0; m + q.len()];
            for (i, a) in d.iter().enumerate() {
                for (j, b) in q.iter().enumerate() {
                    p[i + j] += a * b;
                }
            }
            let r = vec![seed; m];
            for v in &mut p[..m] {
                *v += seed;
            }
            let exact = whole((seed == 0 || m == 0) as usize);
            let mut queries = vec![
                j!("factors"),
                column(&p, 6),
                j!(["divisible", d_expr]),
                j!(["reconstruct", d_expr, column(&q, 3)]),
            ];
            let mut expected = vec![Some(exact.clone()), Some(exact)];
            for (op, coefficients, den) in [("quotient", &q[..], 3), ("remainder", &r[..], 6)] {
                for i in 0..=coefficients.len() {
                    queries.push(j!([op, d_expr, i]));
                    let c = coefficients.get(i).copied().unwrap_or_default();
                    expected.push(Fraction::new(c.into(), den.into()));
                }
            }
            let e = V::Array(queries);
            assert_eq!(values(&e)?, expected, "{e}");
        }
    }
    Ok(())
}

#[test]
fn prescribed_roots() -> Result<()> {
    // (2X-a)^s (2X-b)^t, including coincident and missing roots.
    for a in -2..=2i64 {
        for b in -2..=2i64 {
            for s in 0..=4 {
                for t in 0..=3 {
                    let mut cs = vec![1];
                    for i in 0..s + t {
                        let root = if i < s { a } else { b };
                        cs.push(0);
                        for j in (1..cs.len()).rev() {
                            cs[j] = 2 * cs[j - 1] - root * cs[j];
                        }
                        cs[0] *= -root;
                    }
                    let e = j!([
                        "factors",
                        column(&cs, 1),
                        ["multiplicity", ["div", a, 2]],
                        ["residue", ["div", a, 2]],
                        ["remainder", ["values", -a, 2], 0]
                    ]);
                    let m = if a == b { s + t } else { s };
                    let r = if s == 0 { (a - b).pow(t as u32) } else { 0 };
                    let rem = Fraction::new(r.into(), 1.into());
                    assert_eq!(values(&e)?, vec![Some(whole(m)), rem.clone(), rem], "{e}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let p = j!(["values", 2, -3, 0, 1, 0]);
    let d = j!(["values", 2, -4, 2, 0]);
    let invalid = j!(["values", ["div", 1, 0]]);
    let ps = vec![
        j!({"where":["factors",p,["quotient",d,1]],"ask":"unique"}),
        j!({"where":["factors",p,["residue",2]],"ask":"unique"}),
        j!({"where":["factors",p,["multiplicity",1],["divisible",d],
             ["reconstruct",d,["values",1,["div",1,2]]],["remainder",d,1]],"ask":"all"}),
        j!({"where":["factors",p,["divisible",["values",0]],
             ["remainder",["values"],0],["reconstruct",["values"],invalid]],"ask":"one"}),
        j!({"where":["factors",["values"],["multiplicity",2],["divisible",d],
             ["reconstruct",["values"],d]],"ask":"unique"}),
        j!({"where":["factors",invalid,["divisible",d]],"ask":"count"}),
        j!({"where":["factors",["values",2,-1],["quotient",["values",3],1]],"ask":"unique"}),
        j!({"where":["factors",["values",2,-1],["reconstruct",["values",2,1]]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([1, 2]));
    assert_eq!(bs[1]["answer"], j!([4, 1]));
    assert_eq!(bs[2]["answer"], j!([[2, 1], [1, 1], [0, 1]]));
    assert_eq!(bs[3]["refutation"], j!(["empty"]));
    assert_eq!(bs[4]["answer"], j!([1, 1]));
    assert_eq!(bs[5]["answer"], j!(0));
    assert_eq!(bs[6]["answer"], j!([-1, 3]));
    assert_eq!(bs[7]["answer"], j!([0, 1]));

    let mut wrong = bs[0].clone();
    wrong["answer"] = j!([2, 1]);
    let c = verify::prepare(&ps[0], wrong, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[1], bs[1].clone(), Judgment::Fidelity, 0)?;
    let altered = c.code.replacen(".residue", ".multiplicity", 1);
    assert_ne!(altered, c.code);
    reject_lean(&altered, &c.targets);
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    let grid = family::expand(&example("factors"))?;
    for (i, n) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&grid[8 * i + 3])?["answer"], j!(n));
    }
    let v = j!(["values", 0, 1]);
    let degree = |k: usize| {
        let mut cs = vec![j!(0); k + 1];
        cs[0] = j!("values");
        cs.push(j!(1));
        V::Array(cs)
    };
    for q in [
        j!(["quotient", v, -1]),
        j!(["remainder", v, 33]),
        j!(["quotient", v, ["add", 1, 1]]),
        j!(["remainder", ["row", 2], 0]),
        j!(["divisible"]),
        j!(["divisible", v, v]),
        j!(["residue", ["div", 1]]),
        j!(["multiplicity", v]),
        j!(["residue", 2, 3]),
        j!(["reconstruct", 1]),
        j!(["reconstruct", degree(32), v]),
        j!(["divisible", degree(33)]),
        j!(["unknown", v]),
        j!(["residue", "1); #eval 0"]),
    ] {
        assert!(
            propose(&j!({"where":["factors",v,q],"ask":"one"})).is_err(),
            "{q}"
        );
    }
    let series = |tag: &str, elem: V, n: usize| {
        let mut a = vec![j!(tag)];
        a.extend(vec![elem; n]);
        V::Array(a)
    };
    let p = degree(32);
    let large = 10i128.pow(30);
    let x = j!(["mul", large, ["mul", large, large]]);
    let overflow = j!(["factors", p, ["residue", x]]);
    raw(&overflow)?;
    assert!(check_size(&overflow).is_err());
    for e in [
        j!(["factors"]),
        j!(["factors", degree(33)]),
        j!([
            "factors",
            p,
            ["multiplicity", 0],
            ["multiplicity", 0],
            ["residue", 1]
        ]),
        j!(["factors", v, series("reconstruct", v.clone(), 17)]),
        j!([
            "factors",
            p,
            ["reconstruct", degree(32)],
            ["reconstruct", degree(32)],
            ["reconstruct", degree(32)]
        ]),
    ] {
        assert!(raw(&e).is_err(), "{e}");
    }
    let mut many = vec![j!("factors"), v];
    many.extend(vec![j!(["residue", 1]); 33]);
    assert!(raw(&V::Array(many)).is_err());
    let max = j!([
        "factors",
        p,
        ["quotient", ["values", 1], 32],
        ["multiplicity", 0]
    ]);
    raw(&max)?;
    assert_eq!(values(&max)?, vec![Some(whole(1)), Some(whole(32))]);
    Ok(())
}
