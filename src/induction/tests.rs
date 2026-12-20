use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn scalar(i: usize) -> Option<Fraction> {
    Some(Fraction(Z::from(i), Z::one()))
}

fn list(tag: &str, xs: impl IntoIterator<Item = usize>) -> V {
    let mut v = j!([tag]);
    v.as_array_mut()
        .unwrap()
        .extend(xs.into_iter().map(|i| j!(i)));
    v
}

// Intersect all models of each two-atom theory independently of iteration.
#[test]
fn all_two_atom_theories() -> Result<()> {
    let sets = [
        Set::new(),
        Set::from([0]),
        Set::from([1]),
        Set::from([0, 1]),
    ];
    for code in 0..256 {
        let mut clauses = vec![];
        let mut rs = j!(["rules", 2]);
        for head in 0..2 {
            for (i, p) in sets.iter().enumerate() {
                if code & (1 << (4 * head + i)) != 0 {
                    clauses.push((head, p));
                    rs.as_array_mut().unwrap().push(j!([
                        "rule",
                        head,
                        list("premises", p.iter().copied())
                    ]));
                }
            }
        }
        let closed = |p: &Set<usize>| {
            clauses
                .iter()
                .all(|(x, b)| !b.is_subset(p) || p.contains(x))
        };
        let models = sets.iter().filter(|p| closed(p)).collect::<Vec<_>>();
        let least = (0..2)
            .filter(|x| models.iter().all(|p| p.contains(x)))
            .collect::<Set<_>>();
        assert_eq!(
            values(&j!(["induction", rs, ["members"]]))?,
            least.iter().copied().map(scalar).collect::<Vec<_>>()
        );
        for p in &sets {
            let atoms = list("atoms", p.iter().copied());
            let fixed = closed(p)
                && p.iter()
                    .all(|x| clauses.iter().any(|(y, b)| x == y && b.is_subset(p)));
            assert_eq!(
                values(&j!([
                    "induction",
                    rs,
                    ["closed", atoms],
                    ["fixed", atoms],
                    ["invariant", atoms]
                ]))?,
                [closed(p), fixed, least.is_subset(p)].map(|b| scalar(b as usize))
            );
        }
        for word in 1..16usize {
            let seq = (0..word.ilog2())
                .map(|i| (word >> i) & 1)
                .collect::<Vec<_>>();
            let valid = seq.iter().enumerate().all(|(i, x)| {
                clauses
                    .iter()
                    .any(|(y, b)| x == y && b.iter().all(|z| seq[..i].contains(z)))
            });
            let steps = list("steps", seq.iter().copied());
            assert_eq!(
                values(&j!([
                    "induction",
                    rs,
                    ["proof", 0, steps],
                    ["proof", 1, steps]
                ]))?,
                [0, 1].map(|x| scalar((valid && seq.contains(&x)) as usize))
            );
        }
    }
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let rs = j!([
        "rules",
        5,
        ["rule", 1, ["premises", 0, 0], ["div", -1, -2]],
        ["rule", 0, ["premises"]],
        ["rule", 2, ["premises", 3]],
        ["rule", 3, ["premises", 2]],
        ["rule", 4, ["premises"], ["div", 1, 0]]
    ]);
    let p = j!(["positive", ["values", 2, 1, 1, 0, ["div", 1, 0]]]);
    let q = |x: V| j!({"where":["induction",rs,x],"ask":"unique"});
    let problems = vec![
        q(j!(["size"])),
        q(j!(["derivable", 2])),
        q(j!(["derivable", 4])),
        q(j!(["invariant", p])),
        q(j!(["closed", p])),
        q(j!(["fixed", p])),
        q(j!(["fixed", ["atoms", 0, 1, 2, 3]])),
        q(j!(["closed", ["atoms", 0, 1, 4]])),
        q(j!(["fixed", ["atoms", 0, 1, 4]])),
        q(j!(["proof", 1, ["steps", 0, 0, 1]])),
        q(j!(["proof", 1, ["steps", 1, 0]])),
        q(j!(["proof", 1, ["steps", 0, 1, 2]])),
        q(j!(["proof", 1, ["steps", 0]])),
        q(j!([
            "project",
            ["values", ["div", 3, -2], ["div", 1, 0], 3, 4, 5]
        ])),
        j!({"where":["induction",["rules",0],["members"],["fixed",["atoms"]]],"ask":"unique"}),
        j!({"where":["induction",["rules",64,["rule",63,["premises"]]],["members"]],"ask":"one"}),
    ];
    let bs = certify(problems.clone())?;
    for (i, v) in [2, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0]
        .into_iter()
        .enumerate()
    {
        assert_eq!(bs[i]["answer"], j!([v, 1]));
    }
    assert_eq!(bs[13]["answer"], j!([-3, 2]));
    assert_eq!(bs[14]["answer"], j!([1, 1]));
    assert_eq!(bs[15]["answer"], j!([63, 1]));
    let mut bad = bs[0].clone();
    bad["answer"] = j!([3, 1]);
    let c = verify::prepare(&problems[0], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&problems[3], bs[3].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen(".invariant", ".closed", 1), &c.targets);
    Ok(())
}

#[test]
fn limits_and_grid() -> Result<()> {
    let ps = family::expand(&example("induction"))?;
    assert_eq!(ps.len(), 24);
    for (i, count) in [0, 1, 4].into_iter().enumerate() {
        assert_eq!(propose(&ps[i * 8 + 3])?["answer"], j!(count));
    }
    let rules = j!(["rules", 1]);
    let oversized = list("steps", [0; 65]);
    let mut heavy = j!(["rules", 64]);
    heavy
        .as_array_mut()
        .unwrap()
        .extend((0..64).map(|i| j!(["rule", i, ["premises", 0, 1]])));
    let mut many = j!(["rules", 1]);
    many.as_array_mut()
        .unwrap()
        .extend(vec![j!(["rule", 0, ["premises"]]); 65]);
    let mut qs = j!(["induction", rules]);
    qs.as_array_mut().unwrap().extend(vec![j!(["size"]); 17]);
    for e in [
        j!(["induction"]),
        j!(["induction", ["rules", -1]]),
        j!(["induction", ["rules", 65]]),
        j!(["induction", ["rules", ["add", 1, 1]]]),
        j!(["induction", ["rules", 0, ["rule", 0, ["premises"]]]]),
        j!(["induction", ["rules", 1, ["rule", 0, ["premises", 1]]]]),
        j!(["induction", ["rules", 1, ["rule", 0, ["steps"]]]]),
        j!(["induction", ["rules", 1, ["rule", 0, ["premises"], 1, 2]]]),
        j!([
            "induction",
            ["rules", 1, ["rule", 0, ["premises"], ["var", "x"]]]
        ]),
        j!(["induction", rules, ["proof", 1, ["steps"]]]),
        j!(["induction", rules, ["proof", 0, ["steps", -1]]]),
        j!(["induction", rules, ["proof", 0, oversized]]),
        j!(["induction", rules, ["project", ["values"]]]),
        j!([
            "induction",
            rules,
            ["invariant", ["positive", ["values", 1, 2]]]
        ]),
        j!(["induction", rules, ["closed", ["atoms", 1]]]),
        j!(["induction", rules, ["derivable", ["add", 0, 0]]]),
        j!(["induction", rules, ["members", 0]]),
        j!([
            "induction",
            ["rules", 64],
            ["members"],
            ["members"],
            ["members"]
        ]),
        j!(["induction", heavy, ["size"]]),
        j!(["induction", many, ["size"]]),
        qs,
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err(), "{e}");
    }
    Ok(())
}
