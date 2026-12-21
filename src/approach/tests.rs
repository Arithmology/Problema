use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

// Construct polynomials from their factors so the expected answer needs
// neither derivatives nor a coefficient translation.
fn factors(a: i64, power: usize, mut cs: Vec<i64>) -> V {
    for _ in 0..power {
        cs.push(0);
        for i in (1..cs.len()).rev() {
            cs[i] = 2 * cs[i - 1] - a * cs[i];
        }
        cs[0] *= -a;
    }
    let mut p = j!(["values"]);
    p.as_array_mut()
        .unwrap()
        .extend(cs.into_iter().map(V::from));
    p
}

#[test]
fn orders_at_rational_points() -> Result<()> {
    for a in -3..=3 {
        for m in 0..=8 {
            for n in 0..=8 {
                let p = factors(a, m, vec![3, -1]);
                let q = factors(a, n, vec![5, 2]);
                let f = j!(["over", p, q]);
                let x = j!(["div", a, 2]);
                let expected = match m.cmp(&n) {
                    std::cmp::Ordering::Less => None,
                    std::cmp::Ordering::Equal => Fraction::new((6 - a).into(), (10 + 2 * a).into()),
                    std::cmp::Ordering::Greater => Fraction::new(0.into(), 1.into()),
                };
                let e = j!([
                    "approach",
                    ["limit", x, f],
                    ["leftlimit", x, f, ["values"]],
                    ["rightlimit", x, ["values"], f],
                    ["limit", x, f, f]
                ]);
                raw(&e)?;
                assert_eq!(values(&e)?, vec![expected; 4], "{e}");
            }
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let a = j!(["div", 1, 2]);
    let hole = j!(["over", factors(1, 2, vec![1, 1]), factors(1, 2, vec![3])]);
    let pole = j!(["over", ["values", 1], ["values", -1, 2]]);
    let bad = j!(["values", ["div", 1, 0]]);
    let other = j!(["values", -3, 1]);
    let problems = vec![
        j!({"where":["approach",["limit",a,hole,["values",0,1]]],"ask":"unique"}),
        j!({"where":["approach",["limit",a,hole,other],["limit",a,pole],
            ["limit",a,["over",["values"],["values",0,0]]]],"ask":"one"}),
        j!({"where":["approach",["rightlimit",a,bad,hole],["leftlimit",a,other,pole],
            ["limit",a,["over",["values"],["values",-1,2]]],
            ["rightlimit",a,hole,bad],["limit",["div",1,0],other]],"ask":"all"}),
        j!({"where":["approach",["limit",a,["over",["values",0],["values"]]],
            ["leftlimit",a,pole,hole]],"ask":"count"}),
        j!({"where":["approach",["limit",0,["values"]]],"ask":"unique"}),
    ];
    let bs = certify(problems.clone())?;
    assert_eq!(bs[0]["answer"], j!([1, 2]));
    assert_eq!(bs[1]["refutation"], j!(["empty"]));
    assert_eq!(bs[2]["answer"], j!([[1, 2], [-5, 2], [0, 1]]));
    assert_eq!(bs[3]["answer"], j!(0));
    assert_eq!(bs[4]["answer"], j!([0, 1]));
    let mut altered = bs[0].clone();
    altered["answer"] = j!([1, 3]);
    let c = verify::prepare(&problems[0], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&problems[2], bs[2].clone(), Judgment::Fidelity, 0)?;
    let wrong = c.code.replacen("⟨.right,", "⟨.left,", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn syntax_and_limits() -> Result<()> {
    let family = family::expand(&example("approach"))?;
    for (i, count) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&family[8 * i + 3])?["answer"], j!(count));
    }
    let p = j!(["values", 1, 1]);
    let large = factors(1, 16, vec![1]);
    for q in [
        j!(["side", 1, p]),
        j!(["limit"]),
        j!(["limit", 1]),
        j!(["leftlimit", 1, p, p, p]),
        j!(["limit", "x", p]),
        j!(["limit", 1, ["over", p]]),
        j!(["limit", 1, ["over", p, 0]]),
        j!(["rightlimit", 1, ["over", p, p, p]]),
        j!(["limit", 1, ["terms", 1]]),
        j!(["leftlimit", 1, p, ["values", "not a scalar"]]),
        j!(["limit", 1, factors(1, 17, vec![1])]),
        j!(["limit", 1, ["over", large, large], ["over", large, large]]),
        j!(["limit", ["div", 1, ["add", 1, 1]], large]),
    ] {
        assert!(
            propose(&j!({"where":["approach",q],"ask":"all"})).is_err(),
            "{q}"
        );
    }
    let mut e = j!(["approach"]);
    assert!(values(&e)?.is_empty());
    for _ in 0..32 {
        e.as_array_mut().unwrap().push(j!(["limit", 1, p]));
    }
    raw(&e)?;
    e.as_array_mut().unwrap().push(j!(["limit", 1, p]));
    assert!(raw(&e).is_err());
    let e = j!(["approach", ["limit", ["div", 1, 2], ["over", large, large]]]);
    raw(&e)?;
    assert_eq!(values(&e)?, vec![Fraction::new(1.into(), 1.into())]);
    Ok(())
}
