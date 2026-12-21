use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

#[test]
fn quartics() -> Result<()> {
    // All nonconstant coefficients in {-1,0,1}. Test every possible
    // reduced root of the derivative on a fixed grid. Compare exact
    // function values to either side, with a step of 1/1000.
    for code in 0..3i128.pow(4) {
        let c = |i| (code / 3i128.pow(i)) % 3 - 1;
        let (a, b, d, f) = (c(0), c(1), c(2), c(3));
        let p = j!(["values", 2, a, b, d, f]);
        let mut points = Set::new();
        let mut lo = Set::new();
        let mut hi = Set::new();
        if (a, b, d, f) != (0, 0, 0, 0) {
            for den in 1..=4i128 {
                for num in -4..=4i128 {
                    if a * den.pow(3)
                        + num * (2 * b * den.pow(2) + num * (3 * d * den + 4 * f * num))
                        != 0
                    {
                        continue;
                    }
                    let x = Fraction::new(num.into(), den.into()).unwrap();
                    points.insert(x.clone());
                    let m = den * 1000;
                    let eval = |h| {
                        let t = 1000 * num + h * den;
                        t * (a * m.pow(3) + t * (b * m.pow(2) + t * (d * m + t * f)))
                    };
                    if eval(-1) > eval(0) && eval(1) > eval(0) {
                        lo.insert(x.clone());
                    }
                    if eval(-1) < eval(0) && eval(1) < eval(0) {
                        hi.insert(x);
                    }
                }
            }
        }
        for (kind, expected) in [("stationary", points), ("minima", lo), ("maxima", hi)] {
            let got = values(&j!(["derivatives", p, [kind]]))?;
            assert_eq!(
                got.into_iter().flatten().collect::<Set<_>>(),
                expected,
                "{p} {kind}"
            );
        }
        // x = -1/2, tangent evaluated at 1/3.
        let v = 32 - 8 * a + 4 * b - 2 * d + f;
        let slope = 4 * a - 4 * b + 3 * d - 2 * f;
        let ratio = |n: i128, d: i128| Fraction::new(n.into(), d.into());
        let x = j!(["div", -1, 2]);
        let e = j!([
            "derivatives",
            p,
            ["differentiate", 0, x],
            ["differentiate", 1, x],
            ["differentiate", 2, x],
            ["differentiate", 3, x],
            ["differentiate", 4, x],
            ["differentiate", 5, x],
            ["tangent", x, ["div", 1, 3]]
        ]);
        assert_eq!(
            values(&e)?,
            vec![
                ratio(v, 16),
                ratio(slope, 4),
                ratio(2 * b - 3 * d + 3 * f, 1),
                ratio(6 * d - 12 * f, 1),
                ratio(24 * f, 1),
                ratio(0, 1),
                ratio(3 * v + 10 * slope, 48)
            ]
        );
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let q = j!(["values", 1, 0, -2, 0, 1]);
    let flat = j!(["values", 1, -8, 24, -32, 16]);
    let bad = j!(["div", 1, 0]);
    let ps = vec![
        j!({"where":["derivatives",flat,["minima"]],"ask":"unique"}),
        j!({"where":["derivatives",q,["minima"],["maxima"]],"ask":"count"}),
        j!({"where":["derivatives",q,["minvalues"],["maxvalues"]],"ask":"all"}),
        j!({"where":["derivatives",["values",0,0,0,1],["minima"],["maxima"]],"ask":"all"}),
        j!({"where":["derivatives",["values",-1,0,0],["stationary"],["differentiate",32,1]],"ask":"unique"}),
        j!({"where":["derivatives",["values",bad,1],["differentiate",1,0]],"ask":"all"}),
        j!({"where":["derivatives",["values",0,0,["div",1,2]],["differentiate",0,bad],
          ["differentiate",1,["div",-1,3]],["differentiate",2,3],["tangent",1,2]],"ask":"all"}),
        j!({"where":["derivatives",["values"],["tangent",3,2],["differentiate",0,1]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    for (b, answer) in bs.iter().zip([
        j!([1, 2]),
        j!(3),
        j!([[0, 1], [1, 1]]),
        j!([]),
        j!([0, 1]),
        j!([]),
        j!([[-1, 3], [1, 1], [3, 2]]),
        j!([0, 1]),
    ]) {
        assert_eq!(b["answer"], answer);
    }
    let mut wrong = bs[0].clone();
    wrong["answer"] = j!([1, 3]);
    let c = verify::prepare(&ps[0], wrong, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    let altered = c
        .code
        .replacen(".extrema true false", ".extrema false false", 1);
    assert_ne!(altered, c.code);
    reject_lean(&altered, &c.targets);
    Ok(())
}

#[test]
fn bounds() -> Result<()> {
    let family = family::expand(&example("derivatives"))?;
    for (i, n) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&family[8 * i + 3])?["answer"], n);
    }
    for q in [
        j!(["differentiate", 0]),
        j!(["differentiate", -1, 0]),
        j!(["differentiate", 33, 0]),
        j!(["differentiate", ["add", 1, 2], 0]),
        j!(["differentiate", 1, "bad"]),
        j!(["tangent", 1]),
        j!(["tangent", 1, 2, 3]),
        j!(["stationary", 0]),
        j!(["inflections"]),
        j!(["minima", 1]),
        j!(["maxvalues", 1]),
    ] {
        assert!(raw(&j!(["derivatives", ["values", 0, 1], q])).is_err());
    }
    for e in [
        j!(["derivatives"]),
        j!(["derivatives", ["coefficients", 0, 1]]),
        j!(["derivatives", ["values", ["neg"]]]),
        j!([
            "derivatives",
            ["values", 0, 1, 10i128.pow(30)],
            ["stationary"]
        ]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"all"})).is_err());
    }
    let mut p = vec![j!("values")];
    p.extend(vec![j!(0); 16]);
    p.push(j!(1));
    let e = j!(["derivatives", p, ["differentiate", 16, 1]]);
    raw(&e)?;
    assert_eq!(
        values(&e)?,
        vec![Fraction::new(20922789888000i64.into(), 1.into())]
    );
    p.push(j!(0));
    assert!(raw(&j!(["derivatives", p])).is_err());
    let mut qs = vec![j!("derivatives"), j!(["values"])];
    qs.extend(vec![j!(["maxima"]); 17]);
    assert!(raw(&j!(qs)).is_err());
    Ok(())
}
