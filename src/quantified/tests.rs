use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn scalar(i: usize) -> Option<Fraction> {
    Some(Fraction(Z::from(i), Z::one()))
}

// Every partially specified binary relation on two points. The oracle
// starts with all complete matrices and keeps the compatible serial ones.
#[test]
fn all_partial_binary_relations() -> Result<()> {
    let a = j!(["bound", 0]);
    let b = j!(["bound", 1]);
    let serial = j!(["forall", ["exists", ["atom", 0, b, a]]]);
    let sink = j!(["forall", ["atom", 0, a, b]]);
    let shared = j!(["exists", sink]);
    for k in 0..81 {
        let digits = (0..4).map(|i| (k / 3usize.pow(i)) % 3).collect::<Vec<_>>();
        let mut r = j!(["relation", 2]);
        for &d in &digits {
            r.as_array_mut()
                .unwrap()
                .push(if d == 2 { j!(["hole"]) } else { j!(d) });
        }
        let e = j!([
            "quantified",
            2,
            ["tables", r],
            ["theory", serial],
            ["models", ["not", shared]],
            ["number", shared],
            ["possible", shared],
            ["entails", shared],
            ["witnesses", sink],
            ["forced", sink]
        ]);
        let mut matches = vec![];
        for bits in 0..16 {
            let matrix = (0..4)
                .map(|i| (bits >> (3 - i)) & 1usize)
                .collect::<Vec<_>>();
            if digits.iter().zip(&matrix).any(|(&d, &x)| d != 2 && d != x)
                || matrix.chunks_exact(2).any(|row| row == [0, 0])
            {
                continue;
            }
            let code = digits
                .iter()
                .zip(&matrix)
                .filter(|(d, _)| **d == 2)
                .fold(0, |acc, (_, x)| 2 * acc + x);
            let columns = [matrix[0] + matrix[2] == 2, matrix[1] + matrix[3] == 2];
            matches.push((code, columns));
        }
        let mut expected = matches
            .iter()
            .filter(|(_, cols)| !cols.contains(&true))
            .map(|(i, _)| scalar(*i))
            .collect::<Vec<_>>();
        let count = matches.len() - expected.len();
        expected.extend([
            scalar(count),
            scalar(usize::from(count > 0)),
            scalar(usize::from(count == matches.len())),
        ]);
        expected.extend(
            (0..2)
                .filter(|&i| matches.iter().any(|(_, cols)| cols[i]))
                .map(scalar),
        );
        expected.extend(
            (0..2)
                .filter(|&i| matches.iter().all(|(_, cols)| cols[i]))
                .map(scalar),
        );
        assert_eq!(values(&e)?, expected, "{e}");
    }
    Ok(())
}

#[test]
fn scope_partiality_and_bounds() -> Result<()> {
    let ps = crate::family::expand(&example("quantified"))?;
    assert_eq!(ps.len(), 24);
    for (i, n) in [0, 1, 3].into_iter().enumerate() {
        assert_eq!(propose(&ps[8 * i + 3])?["answer"], j!(n));
    }
    let test = |p: V| {
        j!([
            "quantified",
            2,
            ["tables", ["relation", 1, 1, 0]],
            ["theory"],
            ["possible", p]
        ])
    };
    let mut deep = j!(true);
    for _ in 0..12 {
        deep = j!(["not", deep]);
    }
    let mut wide = j!(["relation", 1]);
    wide.as_array_mut().unwrap().extend(vec![j!(["hole"]); 9]);
    for e in [
        j!(["quantified"]),
        j!(["quantified", 0, ["tables"]]),
        j!(["quantified", 65, ["tables"], ["theory"]]),
        j!(["quantified", ["add", 1, 1], ["tables"], ["theory"]]),
        j!(["quantified", 1, ["tables", ["relation", 5, 0]], ["theory"]]),
        j!([
            "quantified",
            2,
            ["tables", ["relation", 2, 0, 1]],
            ["theory"]
        ]),
        j!([
            "quantified",
            2,
            ["tables", ["relation", 0, 1, 1]],
            ["theory"]
        ]),
        j!([
            "quantified",
            1,
            ["tables", ["relation", 1, ["hole", 0]]],
            ["theory"]
        ]),
        j!([
            "quantified",
            1,
            ["tables", ["relation", 1, ["var", "x"]]],
            ["theory"]
        ]),
        j!(["quantified", 9, ["tables", wide], ["theory"]]),
        j!([
            "quantified",
            0,
            ["tables"],
            ["theory"],
            ["models", ["eq", 0, 0]]
        ]),
        j!([
            "quantified",
            2,
            ["tables"],
            ["theory"],
            ["forced", ["eq", 0, ["bound", 1]]]
        ]),
        j!([
            "quantified",
            2,
            ["tables"],
            ["theory"],
            ["number", true, true]
        ]),
        j!([
            "quantified",
            64,
            ["tables"],
            ["theory"],
            ["number", ["forall", ["exists", ["forall", true]]]]
        ]),
        j!([
            "quantified",
            64,
            ["tables"],
            ["theory"],
            ["forced", true],
            ["forced", true],
            ["forced", true]
        ]),
        test(j!(["atom", 1, 0])),
        test(j!(["atom", 0, 0, 0])),
        test(j!(["atom", 0, -1])),
        test(j!(["atom", 0, ["bound", 0]])),
        test(j!(["forall", ["eq", 1, ["bound", 1]]])),
        test(j!(["and", true])),
        test(j!(["exists", 0, true])),
        test(j!(["or", true, ["atom", 0, 2]])),
        test(deep),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err(), "{e}");
    }
    let max = j!([
        "quantified",
        64,
        ["tables"],
        ["theory"],
        ["forced", ["eq", 63, ["bound", 0]]]
    ]);
    assert_eq!(values(&max)?, [scalar(63)]);
    let partial = j!([
        "quantified",
        0,
        ["tables", ["relation", 0, ["div", 0, 0]]],
        ["theory"],
        ["entails", true]
    ]);
    assert!(values(&partial)?.is_empty());
    let mut symbolic = example("quantified");
    symbolic["where"][1] = j!("$n");
    assert!(crate::family::prove(&symbolic, None, None).is_err());
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let a = j!(["bound", 0]);
    let b = j!(["bound", 1]);
    let table = j!(["relation", 2, 1, ["hole"], ["hole"], 1]);
    let tables = j!([
        "tables",
        table,
        ["relation", 1, ["div", -1, -2], ["sub", 1, 1]]
    ]);
    let theory = j!([
        "theory",
        ["forall", ["implies", ["atom", 1, a], ["atom", 0, a, 1]]]
    ]);
    let query = |q: V, ask: &str| j!({"where":["quantified",2,tables,theory,q],"ask":ask});
    let shared = j!(["forall", ["atom", 0, a, b]]);
    let symmetric = j!([
        "forall",
        ["forall", ["iff", ["atom", 0, a, b], ["atom", 0, b, a]]]
    ]);
    let ps = vec![
        query(j!(["models", ["not", symmetric]]), "unique"),
        query(j!(["number", true]), "unique"),
        query(j!(["entails", symmetric]), "unique"),
        query(j!(["possible", symmetric]), "unique"),
        query(j!(["witnesses", shared]), "all"),
        query(j!(["forced", shared]), "unique"),
        query(j!(["entails", ["exists", shared]]), "unique"),
        query(
            j!([
                "number",
                [
                    "forall",
                    ["exists", ["and", ["not", ["eq", a, b]], ["atom", 0, b, a]]]
                ]
            ]),
            "unique",
        ),
        query(
            j!(["witnesses", ["or", ["atom", 1, a], ["eq", a, 0]]]),
            "unique",
        ),
        j!({"where":["quantified",0,["tables",["relation",0,1]],["theory",["atom",0]],["entails",["forall",false]]],"ask":"unique"}),
        j!({"where":["quantified",1,["tables"],["theory",false],["forced",false]],"ask":"unique"}),
        j!({"where":["quantified",0,["tables"],["theory"],["possible",["exists",true]]],"ask":"unique"}),
        j!({"where":["quantified",1,["tables",["relation",0,["div",1,0]]],["theory"],["number",true]],"ask":"one"}),
    ];
    let bs = certify(ps.clone())?;
    for (i, x) in [2, 2, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0].into_iter().enumerate() {
        if i == 4 {
            assert_eq!(bs[i]["answer"], j!([[0, 1], [1, 1]]));
        } else {
            assert_eq!(bs[i]["answer"], j!([x, 1]), "{i}");
        }
    }
    assert_eq!(bs[12]["refutation"], j!(["empty"]));
    let mut bad = bs[0].clone();
    bad["answer"] = j!([3, 1]);
    let c = verify::prepare(&ps[0], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[2], bs[2].clone(), Judgment::Fidelity, 0)?;
    let altered = c.code.replacen(".entails", ".possible", 1);
    assert_ne!(c.code, altered);
    reject_lean(&altered, &c.targets);
    Ok(())
}
