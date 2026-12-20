use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

// For this grid, each nontrivial interval outside the unit ball contains
// at least four distinct exterior samples. A nonzero quadratic cannot
// vanish at all of them. Decay is detected from two successive increments.
// A jump in the limit breaks the zero third differences of the baseline.
#[test]
fn direct_samples() -> Result<()> {
    for lo in -3..=3 {
        for hi in lo..=3 {
            for c in -2..=2 {
                for d in -1..=1 {
                    for e in -1..=1 {
                        let limits: Option<Vec<i32>> = (4 * lo..=4 * hi)
                            .map(|i| {
                                let p = 64 * c + 8 * d * i + e * i * i;
                                let q = 192 - i * i;
                                let f0 = 64 * (q + p);
                                let f1 = 64 * q + 8 * p * i;
                                let f2 = 64 * q + p * i * i;
                                if f1 == f0 {
                                    Some(q + p)
                                } else if (f2 - f1).abs() < (f1 - f0).abs() {
                                    Some(q)
                                } else {
                                    None
                                }
                            })
                            .collect();
                        let pointwise = limits.is_some();
                        let uniform = limits.as_ref().is_some_and(|ys| {
                            ys.windows(4)
                                .all(|s| s[3] - 3 * s[2] + 3 * s[1] - s[0] == 0)
                        });
                        let a = j!(["div", lo, 2]);
                        let b = j!(["div", hi, 2]);
                        let p = j!(["values", c, d, e]);
                        let q = j!(["values", 3, 0, -1]);
                        let problem = j!([
                            "continuity",
                            ["pointwise", a, b, p],
                            ["uniformly", a, b, p, q],
                            ["pointvalue", a, b, p, q, b],
                            ["uniformvalue", a, b, p, q, a]
                        ]);
                        let answer = |i: i32| Fraction::new(i.into(), 64.into());
                        let end = limits.as_ref().and_then(|v| answer(*v.last().unwrap()));
                        let start = limits.filter(|_| uniform).and_then(|v| answer(v[0]));
                        assert_eq!(
                            values(&problem)?,
                            vec![indicator(pointwise), indicator(uniform), end, start],
                            "{problem}"
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let bad = j!(["div", 1, 0]);
    let hole = j!(["over", ["values", -1, 0, 1], ["values", -1, 1]]);
    let pole = j!(["over", ["values", 1], ["values", -1, 1]]);
    let f = j!(["values", 1, 1]);
    let p = j!(["values", 1, 0, -1]);
    let q = j!(["values", 0, 3]);
    let t = j!(["div", 1, 2]);
    let problems = vec![
        j!({"where":["continuity",["uniformly",0,1,["values",1]]],"ask":"unique"}),
        j!({"where":["continuity",["extendat",1,hole,f],["continuousat",1,2,hole,f],
            ["continuousat",1,3,hole],["extendat",1,pole]],"ask":"all"}),
        j!({"where":["continuity",["pointvalue",0,1,f,q,1],["uniformvalue",0,1,f,q,0],
            ["uniformvalue",-1,1,p,q,t]],"ask":"all"}),
        j!({"where":["continuity",["continuousat",1,2,["values",bad]],
            ["pointwise",0,1,f,["values",bad]],["extendat",bad,hole],
            ["uniformvalue",0,1,p,q,bad],["continuousat",0,bad,p],
            ["uniformly",1,0,p],["pointvalue",-1,1,p,q,2]],"ask":"one"}),
        j!({"where":["continuity",["pointwise",-2,0,p],["pointwise",-1,0,["values",2]],
            ["uniformly",0,2,["values",0,-2,1]],["continuousat",1,2,pole],
            ["continuousat",1,2,["over",["values"],["values"]]]],"ask":"unique"}),
        j!({"where":["continuity",["uniformly",1,1,f],["uniformly",-3,4,["values"]],
            ["pointwise",2,2,["values",-2,1]],["uniformly",-1,1,p]],"ask":"unique"}),
    ];
    let bs = certify(problems.clone())?;
    assert_eq!(bs[0]["answer"], j!([0, 1]));
    assert_eq!(bs[1]["answer"], j!([[2, 1], [1, 1], [0, 1]]));
    assert_eq!(bs[2]["answer"], j!([[5, 1], [3, 2]]));
    assert_eq!(bs[3]["refutation"], j!(["empty"]));
    assert_eq!(bs[4]["answer"], j!([0, 1]));
    assert_eq!(bs[5]["answer"], j!([1, 1]));
    let mut altered = bs[0].clone();
    altered["answer"] = j!([1, 1]);
    let c = verify::prepare(&problems[0], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&problems[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    let wrong = c
        .code
        .replacen("Continuous.sequence true", "Continuous.sequence false", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn syntax_and_limits() -> Result<()> {
    for (i, p) in family::expand(&example("continuity"))?.iter().enumerate() {
        assert_eq!(language::parse(&language::render(p)?)?, *p);
        if i % 8 == 3 {
            assert_eq!(propose(p)?["answer"], j!(i / 8));
        }
    }
    let f = j!(["values", 1]);
    for q in [
        j!(["extendat", 0]),
        j!(["extendat", 0, f, f, f]),
        j!(["extendat", 0, ["over", f]]),
        j!(["continuousat", 0, 0]),
        j!(["continuousat", 0, f, f]),
        j!(["uniformly", 0, 1, ["over", f, f]]),
        j!(["uniformly", 0, 1, ["values", "bogus"]]),
        j!(["uniformly", 0, 1, f, f, f]),
        j!(["pointwise", 0, 1]),
        j!(["pointvalue", 0, 1, f, f]),
        j!(["uniformvalue", 0, 1, f, f, 0, 1]),
        j!(["pointwise", 0, 1, ["values", ["neg", 1, 2]]]),
        j!(["unknown", 0, 1, f]),
    ] {
        assert!(
            propose(&j!({"where":["continuity",q],"ask":"one"})).is_err(),
            "{q}"
        );
    }
    let mut e = j!(["continuity"]);
    for _ in 0..32 {
        e.as_array_mut().unwrap().push(j!(["uniformly", 0, 1, f]));
    }
    raw(&e)?;
    e.as_array_mut().unwrap().push(j!(["uniformly", 0, 1, f]));
    assert!(raw(&e).is_err());
    let mut poly = j!(["values"]);
    poly.as_array_mut().unwrap().extend(vec![j!(1); 17]);
    raw(&j!(["continuity", ["extendat", ["div", 1, 2], poly]]))?;
    assert!(
        raw(&j!([
            "continuity",
            ["extendat", ["div", 1, ["neg", 2]], poly]
        ]))
        .is_err()
    );
    let ratio = j!(["over", poly, poly]);
    assert!(raw(&j!(["continuity", ["extendat", 0, ratio, ratio]])).is_err());
    poly.as_array_mut().unwrap().push(j!(1));
    assert!(raw(&j!(["continuity", ["pointwise", 0, 1, poly]])).is_err());
    Ok(())
}
