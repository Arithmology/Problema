use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

#[test]
fn multiplication_oracle() -> Result<()> {
    // All nonzero factors have absolute value at least one, so this
    // search contains a witness for every divisible pair tested below.
    let product = |a: i32, b: i32| (-36..=36).any(|k| a * k == b);
    for a in -6..=6 {
        for b in -6..=6 {
            let common = |x| product(x, a) && product(x, b);
            let multiple = |x| product(a, x) && product(b, x);
            let gcd = if (a, b) == (0, 0) {
                0
            } else {
                (1..=6).rev().find(|&x| common(x)).unwrap()
            };
            let lcm = (1..=36).find(|&x| multiple(x)).unwrap_or(0);
            let mut expected = vec![
                Some(gcd),
                Some(lcm),
                Some(i32::from(product(a, b))),
                Some(i32::from(gcd == 1)),
                (-6..=6).find(|&q| b != 0 && b * q == a),
                (0..=36).find(|&q| gcd != 0 && gcd * q == lcm),
            ];
            expected.extend((-6..=6).filter(|&x| common(x)).map(Some));
            expected.extend((-6..=6).filter(|&x| multiple(x)).map(Some));
            let e = j!([
                "divisors",
                ["gcd", a, b],
                ["lcm", a, b],
                ["divides", a, b],
                ["coprime", a, b],
                ["exactdiv", a, b],
                ["exactdiv", ["lcm", a, b], ["gcd", a, b]],
                ["commondivisors", -6, 13, a, b],
                ["commonmultiples", -6, 13, a, b]
            ]);
            raw(&e)?;
            let answers: Vec<_> = expected
                .into_iter()
                .map(|q| q.map(|x| Fraction(x.into(), Z::one())))
                .collect();
            assert_eq!(values(&e)?, answers, "{e}");
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let problems = vec![
        j!({"where":["divisors",["commondivisors",-3,7,-12,18,0]],"ask":"all"}),
        j!({"where":["divisors",["commonmultiples",-7,15,-2,3]],"ask":"all"}),
        j!({"where":["divisors",["exactdiv",["lcm",-8,6],["gcd",6,-8]]],"ask":"unique"}),
        j!({"where":["divisors",["exactdiv",5,-2],["exactdiv",0,0],
            ["gcd",["div",1,2],1],["commondivisors",0,3,["div",2,0]]],"ask":"unique"}),
        j!({"where":["divisors",["divides",0,0],["divides",0,2],["coprime",-8,15],["gcd",0,0],["lcm",0,0]],"ask":"all"}),
        j!({"where":["divisors",["commondivisors",-1,3,0],["commonmultiples",-2,5,0],["commondivisors",0,0]],"ask":"all"}),
        j!({"where":["divisors",["commonmultiples",["exactdiv",6,-2],3],["commondivisors",["div",4,2],2]],"ask":"all"}),
        j!({"where":["divisors",["commonmultiples",1,15,["gcd",12,-8],["lcm",2,3]]],"ask":"unique"}),
    ];
    let got = certify(problems.clone())?;
    assert_eq!(
        got[0]["answer"],
        j!([[-3, 1], [-2, 1], [-1, 1], [1, 1], [2, 1], [3, 1]])
    );
    assert_eq!(got[1]["answer"], j!([[-6, 1], [0, 1], [6, 1]]));
    assert_eq!(got[2]["answer"], j!([12, 1]));
    assert_eq!(got[3]["refutation"], j!(["empty"]));
    assert_eq!(got[4]["answer"], j!([[1, 1], [0, 1]]));
    assert_eq!(got[5]["answer"], j!([[-1, 1], [1, 1], [0, 1]]));
    assert_eq!(
        got[6]["answer"],
        j!([[-3, 1], [-2, 1], [-1, 1], [2, 1], [3, 1]])
    );
    assert_eq!(got[7]["answer"], j!([12, 1]));
    let mut altered = got[2].clone();
    altered["answer"] = j!([11, 1]);
    let c = verify::prepare(&problems[2], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&problems[0], got[0].clone(), Judgment::Fidelity, 0)?;
    let wrong = c.code.replacen(".within .divisor", ".within .multiple", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    let family = family::expand(&example("divisors"))?;
    for (i, count) in [0, 1, 3].into_iter().enumerate() {
        assert_eq!(propose(&family[8 * i + 3])?["answer"], j!(count));
    }
    let mut deep = j!(1);
    for _ in 0..7 {
        deep = j!(["gcd", deep, 1]);
    }
    raw(&j!(["divisors", deep]))?;
    for q in [
        j!(["gcd", 1]),
        j!(["lcm", 1, 2, 3]),
        j!(["exactdiv", 2, "x"]),
        j!(["divides", 1, ["coprime", 0]]),
        j!(["gcd", deep, 2]),
        j!(["commonmultiples", 3]),
        j!(["commondivisors", 1, -1, 8]),
        j!(["commonmultiples", 1, 33, 8]),
        j!(["commondivisors", 1, ["add", 2, 2], 8]),
        j!(["commondivisors", 1, param(0), 8]),
        j!(["commondivisors", 1, 0, ["unknown", 1, 2]]),
        j!(["coprime", ["commondivisors", 1, 1, 1], 3]),
    ] {
        assert!(
            propose(&j!({"where":["divisors",q],"ask":"all"})).is_err(),
            "{q}"
        );
    }
    let mut row = j!(["commonmultiples", 0, 32]);
    let e = j!(["divisors", row]);
    raw(&e)?;
    assert_eq!(values(&e)?.len(), 32);
    assert!(raw(&j!(["divisors", row, 1])).is_err());
    row.as_array_mut().unwrap().extend(vec![j!(1); 127]);
    assert!(raw(&j!(["divisors", row])).is_err());
    let mut many = j!(["divisors"]);
    many.as_array_mut()
        .unwrap()
        .extend(vec![j!(["commondivisors", 0, 0]); 33]);
    assert!(raw(&many).is_err());
    Ok(())
}
