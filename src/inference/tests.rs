use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn q(n: i64, d: i64) -> Option<Fraction> {
    Fraction::new(n.into(), d.into())
}

// Count individual equally likely tickets directly. In particular evaluate
// alternative observations against the null score and its reference law.
#[test]
fn exhaustive_tails_and_inversion() -> Result<()> {
    for w in 1..27 {
        let weights = [w % 3, (w / 3) % 3, w / 9];
        let mut null = Vec::new();
        for (x, n) in [-2, 0, 2].into_iter().zip(weights) {
            null.extend(std::iter::repeat_n(x, n));
        }
        let alt = [-1, 0, 2, 2];
        let grid = j!([
            "models",
            [
                "law",
                -1,
                [
                    "sample",
                    ["weights", weights[0], weights[1], weights[2]],
                    ["values", -2, 0, 2]
                ]
            ],
            [
                "law",
                1,
                ["sample", ["weights", 1, 1, 2], ["values", -1, 0, 2]]
            ]
        ]);
        for t in ["upper", "lower", "twosided"] {
            let tail = |xs: &[i64], theta: i64, z: i64| {
                xs.iter()
                    .filter(|&&x| match t {
                        "upper" => x >= z,
                        "lower" => x <= z,
                        _ => (x - theta).abs() >= (z - theta).abs(),
                    })
                    .count() as i64
            };
            for a in 0..=4 {
                let n = null.len() as i64;
                let reject = |z| 4 * tail(&null, -1, z) <= a * n;
                let size = null.iter().filter(|&&x| reject(x)).count() as i64;
                let power = alt.iter().filter(|&&x| reject(x)).count() as i64;
                assert!(4 * size <= a * n);
                for z in -3..=3 {
                    let e = j!([
                        "inference",
                        [t],
                        ["div", a, 4],
                        grid,
                        ["pvalue", 0, z],
                        ["reject", 0, z],
                        ["size", 0],
                        ["power", 0, 1],
                        ["beta", 0, 1],
                        ["confidence", z],
                        ["interval", z]
                    ]);
                    let mut expected = vec![
                        q(tail(&null, -1, z), n),
                        q(i64::from(reject(z)), 1),
                        q(size, n),
                        q(power, 4),
                        q(4 - power, 4),
                    ];
                    let mut kept = vec![];
                    if !reject(z) {
                        kept.push(-1);
                    }
                    if tail(&alt, 1, z) > a {
                        kept.push(1);
                    }
                    expected.extend(kept.iter().map(|&x| q(x, 1)));
                    expected.push(kept.first().and_then(|&x| q(x, 1)));
                    expected.push(kept.last().and_then(|&x| q(x, 1)));
                    assert_eq!(values(&e)?, expected, "{e}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let ms = j!([
        "models",
        [
            "law",
            0,
            ["sample", ["weights", 1, 2, 1], ["values", -2, 0, 2]]
        ],
        [
            "law",
            ["div", 1, 2],
            [
                "sample",
                ["weights", ["div", 1, 3], 0, 1],
                ["values", 2, ["div", 1, 0], 0]
            ]
        ]
    ]);
    let test =
        |query: V| j!({"where":["inference",["twosided"],["div",1,2],ms,query],"ask":"unique"});
    let ps = vec![
        test(j!(["pvalue", 0, 2])),
        test(j!(["reject", 0, -2])),
        test(j!(["size", 0])),
        test(j!(["power", 0, 1])),
        test(j!(["beta", 0, 1])),
        test(j!(["interval", 2])),
        test(j!(["confidence", 1])),
        test(j!(["reject", 1, ["div", 1, 0]])),
        j!({"where":["inference",["lower"],0,ms,["pvalue",0,-1]],"ask":"unique"}),
        j!({"where":["inference",["upper"],1,ms,["size",1]],"ask":"unique"}),
        j!({"where":["inference",["upper"],0,ms,["interval",1]],"ask":"all"}),
        j!({"where":["inference",["upper"],["div",1,2],["models",
            ["law",0,["average",3,["sample",["weights",1,1],["values",0,1]]]]],
            ["pvalue",0,["div",2,3]]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    for (i, expected) in [
        (0, [1, 2]),
        (1, [1, 1]),
        (2, [1, 2]),
        (3, [1, 4]),
        (4, [3, 4]),
        (6, [1, 2]),
        (8, [1, 4]),
        (9, [1, 1]),
        (11, [1, 2]),
    ] {
        assert_eq!(bs[i]["answer"], j!(expected));
    }
    for i in [5, 7] {
        assert_eq!(bs[i]["refutation"], j!(["empty"]));
    }
    assert_eq!(bs[10]["answer"], j!([[0, 1], [1, 2]]));
    assert_eq!(compare(&ps[0], &ps[1], None)?["field"], "rule");
    let mut bad = bs[0].clone();
    bad["answer"] = j!([1, 4]);
    let c = verify::prepare(&ps[0], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen(".pvalue", ".reject", 1), &c.targets);
    Ok(())
}

#[test]
fn label_union_and_partial_inputs() -> Result<()> {
    let grid = j!([
        "models",
        ["law", 1, ["sample", ["weights", 1], ["values", 0]]],
        ["law", 1, ["sample", ["weights", 1], ["values", 1]]],
        ["law", 1, ["sample", ["weights", 1], ["values", 2]]]
    ]);
    let e = j!([
        "inference",
        ["upper"],
        0,
        grid,
        ["confidence", 1],
        ["interval", 1]
    ]);
    assert_eq!(fractions::values(&e)?, vec![q(1, 1).unwrap()]);
    for level in [j!(-1), j!(2), j!(["div", 1, 0])] {
        assert!(values(&j!(["inference", ["upper"], level, grid, ["size", 0]]))?.is_empty());
    }
    for model in [
        j!(["law", 0, ["sample", ["weights", -1], ["values", 1]]]),
        j!(["law", 0, ["sample", ["weights", 0], ["values", 1]]]),
        j!([
            "law",
            0,
            ["sample", ["weights", 1], ["values", ["div", 1, 0]]]
        ]),
        j!([
            "law",
            ["div", 1, 0],
            ["sample", ["weights", 1], ["values", 1]]
        ]),
    ] {
        assert!(
            values(&j!([
                "inference",
                ["lower"],
                1,
                ["models", grid[1], model],
                ["size", 0]
            ]))?
            .is_empty()
        );
    }
    for p in family::expand(&example("inference"))? {
        assert_eq!(language::parse(&language::render(&p)?)?, p);
    }
    Ok(())
}

#[test]
fn input_limits() {
    let sample = j!(["sample", ["weights", 1, 1], ["values", 0, 1]]);
    let p =
        |d: V, q: V| j!({"where":["inference",["upper"],0,["models",["law",0,d]],q],"ask":"one"});
    for d in [
        j!(["sample", ["weights", 1], ["values", 1, 2]]),
        j!(["sample", ["values", 1], ["weights", 1]]),
        j!(["sum", 33, sample]),
        j!(["sum", 0, sample]),
        j!(["sum", 1, ["sum", 1, sample]]),
        j!(["sum", ["add", 1, 1], sample]),
        j!([
            "average",
            2,
            ["sample", ["weights", 1, 1, 1], ["values", 0, 1, 2]]
        ]),
        j!(["average", -1, sample]),
    ] {
        assert!(propose(&p(d, j!(["size", 0]))).is_err());
    }
    for q in [
        j!(["size", 1]),
        j!(["power", 0, 1]),
        j!(["beta", -1, 0]),
        j!(["size", ["add", 0, 0]]),
        j!(["pvalue", 0]),
        j!(["reject", 0, "$x"]),
        j!(["confidence"]),
        j!(["interval", 0, 0]),
        j!(["unknown"]),
    ] {
        assert!(propose(&p(sample.clone(), q)).is_err());
    }
    let mut big = p(j!(["sum", 32, sample]), j!(["size", 0]));
    big["where"]
        .as_array_mut()
        .unwrap()
        .extend([j!(["size", 0]), j!(["size", 0])]);
    assert!(propose(&big).is_err());
    let mut f = example("inference");
    f["where"][3][1][2][1] = j!("$n");
    assert!(family::prove(&f, None, None).is_err());
}
