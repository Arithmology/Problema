use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

// Scale the grid by four. For k > 6, |b/k| < 1 on this grid, so no
// further integer endpoint can be crossed and no new grid value attained.
#[test]
fn direct_grid() -> Result<()> {
    let quarter = |x: i64| Fraction::new(x.into(), 4.into()).unwrap();
    for a in -2..=2i64 {
        for b in -6..=6i64 {
            let t = (quarter(a), quarter(b));
            for x in -8..=8 {
                assert_eq!(
                    contains(&t, &quarter(x)),
                    (1..=7).any(|k| a * k + b == x * k)
                );
            }
            for c in -4..=4 {
                for r in -1..=4 {
                    for s in 0..=3 {
                        let balls = [(quarter(c), quarter(r)), (quarter(-c), quarter(s))];
                        let misses = (1..=7).find(|&k| {
                            ((a - c) * k + b).abs() >= r * k && ((a + c) * k + b).abs() >= s * k
                        });
                        let expected =
                            misses.and_then(|k| Fraction::new((a * k + b).into(), (4 * k).into()));
                        assert_eq!(first_gap(&t, &balls)?, expected, "{t:?} {balls:?}");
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
    let ps = vec![
        j!({"where":["compactness",["tails",["tail",0,2],["tail",1,-3]],["iscompact"],["missinglimits"]],"ask":"unique"}),
        j!({"where":["compactness",["tails",["tail",["div",1,2],-1],["point",0]],["iscompact"],["missinglimits"]],"ask":"all"}),
        j!({"where":["compactness",["tails",["tail",0,1]],["gaps",["ball",["div",1,4],["div",1,4]],["ball",1,["div",1,4]]]],"ask":"unique"}),
        j!({"where":["compactness",["tails",["tail",1,-2],["point",1]],["covers",["ball",-1,["div",1,4]],["ball",["div",1,2],["div",3,4]]]],"ask":"unique"}),
        j!({"where":["compactness",["tails",["tail",0,-6]],["gaps",["ball",-5,2],["ball",-2,1],["ball",0,1]]],"ask":"unique"}),
        j!({"where":["compactness",["tails",["point",7]],["covers",["ball",7,bad]],["gaps",["ball",7,0],["ball",7,-2]]],"ask":"unique"}),
        j!({"where":["compactness",["tails",["tail",bad,0]],["iscompact"],["gaps"],["covers"]],"ask":"one"}),
        j!({"where":["compactness",["tails"],["iscompact"],["covers"],["gaps"]],"ask":"unique"}),
        j!({"where":["compactness",["tails",["tail",0,1],["point",0]],["covers",["ball",1,1]],["gaps",["ball",1,1]]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([1, 1]));
    assert_eq!(bs[1]["answer"], j!([[0, 1], [1, 2]]));
    assert_eq!(bs[2]["answer"], j!([1, 2]));
    assert_eq!(bs[3]["answer"], j!([1, 1]));
    assert_eq!(bs[4]["answer"], j!([-3, 1]));
    assert_eq!(bs[5]["answer"], j!([7, 1]));
    assert_eq!(bs[6]["refutation"], j!(["empty"]));
    assert_eq!(bs[7]["answer"], j!([1, 1]));
    assert_eq!(bs[8]["answer"], j!([0, 1]));
    let mut altered = bs[2].clone();
    altered["answer"] = j!([1, 3]);
    let c = verify::prepare(&ps[2], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[3], bs[3].clone(), Judgment::Fidelity, 0)?;
    let wrong = c
        .code
        .replacen("Compact.Query.covers", "Compact.Query.gaps", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    for (i, p) in family::expand(&example("compactness"))?.iter().enumerate() {
        assert_eq!(language::parse(&language::render(p)?)?, *p);
        if i % 8 == 3 {
            assert_eq!(propose(p)?["answer"], j!(i / 8));
        }
    }
    for e in [
        j!(["compactness"]),
        j!(["compactness", ["tail", 0, 1], ["iscompact"]]),
        j!(["compactness", ["tails", ["point", 1, 0]], ["iscompact"]]),
        j!(["compactness", ["tails", ["tail", 1]], ["iscompact"]]),
        j!([
            "compactness",
            ["tails", ["tail", 0, "unknown"]],
            ["iscompact"]
        ]),
        j!([
            "compactness",
            ["tails", ["point", ["div", 1]]],
            ["missinglimits"]
        ]),
        j!(["compactness", ["tails"], ["missinglimits", 0]]),
        j!(["compactness", ["tails"], ["iscompact", 1]]),
        j!(["compactness", ["tails"], ["covers", ["point", 1]]]),
        j!(["compactness", ["tails"], ["gaps", ["ball", 1]]]),
        j!(["compactness", ["tails"], ["gaps", ["ball", 1, 1, 1]]]),
        j!(["compactness", ["tails"], ["unknown"]]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err(), "{e}");
    }
    let repeat = |name, n, v| {
        V::Array(
            std::iter::once(j!(name))
                .chain(std::iter::repeat_n(v, n))
                .collect(),
        )
    };
    let tails = |n| repeat("tails", n, j!(["tail", 1, 2]));
    let balls = |n| repeat("covers", n, j!(["ball", 1, 2]));
    raw(&j!(["compactness", tails(12), ["iscompact"]]))?;
    assert!(raw(&j!(["compactness", tails(13), ["iscompact"]])).is_err());
    raw(&j!(["compactness", tails(3), balls(8)]))?;
    assert!(raw(&j!(["compactness", tails(4), balls(8)])).is_err());
    assert!(raw(&j!(["compactness", tails(1), balls(9)])).is_err());
    raw(&j!(["compactness", tails(4), balls(7)]))?;
    let mut budget = j!(["compactness", tails(8)]);
    budget
        .as_array_mut()
        .unwrap()
        .extend((0..8).map(|_| j!(["gaps"])));
    raw(&budget)?;
    budget.as_array_mut().unwrap().push(j!(["gaps"]));
    assert!(raw(&budget).is_err());
    let rich = repeat(
        "tails",
        8,
        j!(["tail", ["add", 1, 2], ["sub", 3, ["mul", 4, 5]]]),
    );
    raw(&j!(["compactness", rich, ["missinglimits"]]))?;
    assert!(raw(&j!(["compactness", rich, balls(1)])).is_err());
    let mut p = j!(["compactness", tails(1)]);
    p.as_array_mut()
        .unwrap()
        .extend((0..12).map(|_| j!(["iscompact"])));
    raw(&p)?;
    p.as_array_mut().unwrap().push(j!(["iscompact"]));
    assert!(raw(&p).is_err());
    Ok(())
}
