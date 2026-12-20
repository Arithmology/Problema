use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

// Intersect all models, then test minimality against all strict subsets.
// Search for shallow proof trees backwards from each goal, independently
// of the forward derivation queue and the semantic oracle.
#[test]
fn all_models_and_proof_trees() -> Result<()> {
    type Rules = Vec<(usize, usize)>;
    fn proof(rs: &Rules, h: usize, g: usize, k: usize) -> bool {
        h >> g & 1 == 1
            || k > 0
                && rs.iter().any(|&(head, body)| {
                    head == g && (0..3).all(|a| body >> a & 1 == 0 || proof(rs, h, a, k - 1))
                })
    }
    let rules = [(0, 0), (1, 0), (2, 3), (0, 4), (1, 4), (2, 2), (1, 1)];
    for selection in 0..1usize << rules.len() {
        let mut theory = j!(["theory"]);
        let mut active = vec![];
        for (i, &(head, body)) in rules.iter().enumerate() {
            if selection >> i & 1 == 1 {
                let mut clause = j!(["horn", 1, head]);
                for a in 0..3 {
                    if body >> a & 1 == 1 {
                        clause.as_array_mut().unwrap().push(j!(a));
                    }
                }
                theory.as_array_mut().unwrap().push(clause);
                active.push((head, body));
            }
        }
        let least = |h: usize| {
            (0..8usize)
                .filter(|&v| {
                    h & v == h && active.iter().all(|&(a, b)| b & v != b || v >> a & 1 == 1)
                })
                .fold(7, |acc, v| acc & v)
        };
        for g in 0..3 {
            let succeeds = |h: usize| least(h) >> g & 1 == 1;
            let minimal = (0..8usize)
                .filter(|&h| succeeds(h) && !(0..h).any(|s| s & h == s && succeeds(s)))
                .map(scalar)
                .collect::<Vec<_>>();
            let e = j!(["conjectures", 3, theory, ["explain", ["given", 2, 1, 0], g]]);
            assert_eq!(values(&e)?, minimal, "{e}");
            for h in 0..8usize {
                let mut given = j!(["given"]);
                for i in 0..3 {
                    if h >> i & 1 == 1 {
                        given.as_array_mut().unwrap().push(j!(i));
                    }
                }
                let e = j!([
                    "conjectures",
                    3,
                    theory,
                    ["follows", given, g],
                    ["height", given, g],
                    ["refute", given, g],
                    ["theorems", given]
                ]);
                let mut expected = vec![
                    scalar(usize::from(succeeds(h))),
                    (0..=3).find(|&k| proof(&active, h, g, k)).and_then(scalar),
                    if succeeds(h) { None } else { scalar(least(h)) },
                ];
                expected.extend((0..3).filter(|i| least(h) >> i & 1 == 1).map(scalar));
                assert_eq!(values(&e)?, expected, "{e}");
            }
        }
    }
    Ok(())
}

#[test]
fn validation_and_boundaries() -> Result<()> {
    let ps = family::expand(&example("conjectures"))?;
    assert_eq!(ps.len(), 24);
    for (i, p) in ps.iter().enumerate() {
        assert_eq!(language::parse(&language::render(p)?)?, *p);
        if i % 8 == 3 {
            assert_eq!(propose(p)?["answer"], j!(i / 8));
        }
    }
    let mut deep = j!(1);
    for _ in 0..12 {
        deep = j!(["neg", deep]);
    }
    let mut huge = j!(["theory"]);
    huge.as_array_mut()
        .unwrap()
        .extend(vec![j!(["horn", 1, 1, 0]); 40]);
    for e in [
        j!(["conjectures"]),
        j!(["conjectures", 0]),
        j!(["conjectures", 65, ["theory"]]),
        j!(["conjectures", ["add", 1, 1], ["theory"]]),
        j!(["conjectures", 0, ["rules"]]),
        j!(["conjectures", 0, ["theory", ["horn", 0, 0]]]),
        j!(["conjectures", 1, ["theory", ["horn", 1]]]),
        j!(["conjectures", 1, ["theory", ["horn", 1, 0, 1]]]),
        j!(["conjectures", 1, ["theory", ["horn", deep, 0]]]),
        j!(["conjectures", 1, ["theory", ["horn", ["div", 0], 0]]]),
        j!(["conjectures", 1, ["theory", ["horn", 1, "0"]]]),
        j!(["conjectures", 1, ["theory"], ["height", ["given"], -1]]),
        j!(["conjectures", 1, ["theory"], ["explain", ["given", 1], 0]]),
        j!(["conjectures", 1, ["theory"], ["refute", ["given"]]]),
        j!(["conjectures", 1, ["theory"], ["theorems", ["given"], 0]]),
        j!(["conjectures", 1, ["theory"], ["follows", ["bad"], 0]]),
        j!(["conjectures", 1, ["theory"], ["other", ["given"], 0]]),
        j!([
            "conjectures",
            8,
            ["theory"],
            ["explain", ["given", 0, 1, 2, 3, 4, 5, 6, 7], 0]
        ]),
        j!([
            "conjectures",
            64,
            huge,
            ["explain", ["given", 0, 1, 2, 3, 4, 5, 6], 12]
        ]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err(), "{e}");
    }
    let mut symbolic = example("conjectures");
    symbolic["where"][3][2] = j!("$n");
    assert!(family::prove(&symbolic, None, None).is_err());
    let e = j!(["conjectures", 64, ["theory"], ["refute", ["given", 63], 0]]);
    assert_eq!(values(&e)?, [scalar(1u64 << 63)]);
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let t = j!([
        "theory",
        ["horn", 1, 3, 0, 1, 1],
        ["horn", ["div", -1, -2], 4, 3],
        ["horn", 1, 4, 2],
        ["horn", ["div", 1, 0], 5, 4]
    ]);
    let problem = |q: V, ask: &str| j!({"where":["conjectures",6,t,q],"ask":ask});
    let ps = vec![
        problem(j!(["height", ["given", 0, 1], 4]), "unique"),
        problem(j!(["refute", ["given", 0, 1], 5]), "unique"),
        problem(j!(["follows", ["given", 0], 4]), "unique"),
        problem(j!(["theorems", ["given", 2]]), "all"),
        problem(j!(["explain", ["given", 0, 1, 2], 4]), "all"),
        problem(j!(["explain", ["given", 1, 1, 0], 3]), "unique"),
        problem(j!(["height", ["given", 4], 4]), "unique"),
        problem(j!(["height", ["given"], 5]), "one"),
        problem(j!(["refute", ["given", 2], 4]), "one"),
        j!({"where":["conjectures",0,["theory"],["theorems",["given"]]],"ask":"count"}),
        j!({"where":["conjectures",1,["theory",["horn",1,0]],["explain",["given",0],0]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    for (i, answer) in [
        j!([2, 1]),
        j!([27, 1]),
        j!([0, 1]),
        j!([[2, 1], [4, 1]]),
        j!([[4, 1], [3, 1]]),
        j!([3, 1]),
        j!([0, 1]),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(bs[i]["answer"], answer, "{i}");
    }
    assert_eq!(bs[7]["refutation"], j!(["empty"]));
    assert_eq!(bs[8]["refutation"], j!(["empty"]));
    assert_eq!(bs[9]["answer"], j!(0));
    assert_eq!(bs[10]["answer"], j!([0, 1]));
    let mut bad = bs[0].clone();
    bad["answer"] = j!([1, 1]);
    let c = verify::prepare(&ps[0], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    let altered = c.code.replacen(".height", ".follows", 1);
    assert_ne!(c.code, altered);
    reject_lean(&altered, &c.targets);
    Ok(())
}
