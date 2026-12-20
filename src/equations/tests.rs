use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

#[test]
fn affine_quotients() -> Result<()> {
    // All four affine polynomials over {-1,0,1}. The residual has degree at
    // most two and coefficient magnitudes at most four, so this fixed grid
    // contains every isolated root. Three distinct matches imply an identity.
    for code in 0..3_i32.pow(8) {
        let cs: [i32; 8] = std::array::from_fn(|i| (code / 3_i32.pow(i as u32)) % 3 - 1);
        let side = |i: usize| {
            j!([
                "over",
                ["values", cs[i], cs[i + 1]],
                ["values", cs[i + 2], cs[i + 3]]
            ])
        };
        let mut q = j!(["equations", ["rational", side(0), side(4)]]);
        let mut hits = Set::new();
        for n in -4i32..=4 {
            for d in 1..=4 {
                if n.gcd(&d) != 1 {
                    continue;
                }
                let [a, b, c, e] = [0, 2, 4, 6].map(|i| cs[i] * d + cs[i + 1] * n);
                if b != 0 && e != 0 && a * e == b * c {
                    hits.insert(Fraction::new(n.into(), d.into()).unwrap());
                }
            }
        }
        let infinite = hits.len() > 2;
        if infinite {
            hits.clear()
        }
        for kind in ["rational", "integral"] {
            q[1][0] = j!(kind);
            if kind == "integral" {
                hits.retain(|x| x.1.is_one());
            }
            let xs = values(&q)?;
            assert_eq!(xs.len(), hits.len(), "{q}");
            assert_eq!(xs.into_iter().flatten().collect::<Set<_>>(), hits, "{q}");
        }
        q[1][0] = j!("infinite");
        assert_eq!(
            values(&q)?,
            vec![Some(Fraction(Z::from(infinite), Z::one()))],
            "{q}"
        );
    }
    Ok(())
}

#[test]
fn partial_quotient_certificates() -> Result<()> {
    let removable = j!(["over", ["values", -1, 0, 1], ["values", -1, 1]]);
    let half = j!(["over", ["values", ["div", 3, 2]], ["values", 1]]);
    let reduced = j!(["over", ["values", 1, 1], ["values", 1]]);
    let nowhere = j!(["over", ["values"], ["values", 0, 0]]);
    let missing = j!(["over", ["values", ["div", 1, 0]], ["values", 1]]);
    let ps = vec![
        j!({"where":["equations",["rational",removable,half]],"ask":"all"}),
        j!({"where":["equations",["integral",half,removable]],"ask":"count"}),
        j!({"where":["equations",["infinite",reduced,removable],["infinite",missing,removable]],"ask":"unique"}),
        j!({"where":["equations",["infinite",nowhere,nowhere]],"ask":"unique"}),
        j!({"where":["equations",["rational",nowhere,nowhere],["integral",removable,reduced]],"ask":"all"}),
        j!({"where":["equations",["rational",half,removable],["rational",removable,half],["rational",missing,reduced]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([[1, 2]]));
    assert_eq!(bs[1]["answer"], 0);
    assert_eq!(bs[2]["answer"], j!([1, 1]));
    assert_eq!(bs[3]["answer"], j!([0, 1]));
    assert_eq!(bs[4]["answer"], j!([]));
    assert_eq!(bs[5]["answer"], j!([1, 2]));
    // Reinsert the canceled point as an extra root.
    let mut altered = bs[0].clone();
    altered["answer"] = j!([[1, 2], [1, 1]]);
    let c = verify::prepare(&ps[0], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[1], bs[1].clone(), Judgment::Fidelity, 0)?;
    let altered = c.code.replacen(".integral", ".rational", 1);
    assert_ne!(altered, c.code);
    reject_lean(&altered, &c.targets);
    Ok(())
}

#[test]
fn limits_and_grammar() -> Result<()> {
    let ps = family::expand(&example("equations"))?;
    for (i, count) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&ps[8 * i + 3])?["answer"], count);
    }
    let one = j!(["over", ["values", 1], ["values", 1]]);
    let zero = j!(["over", ["values"], ["values", 1]]);
    for invalid in [
        j!(["rational", one]),
        j!(["integral", one, one, one]),
        j!(["real", one, one]),
        j!(["infinite", one, ["over", ["values", 1]]]),
        j!(["rational", ["ratio", ["values"], ["values"]], one]),
        j!([
            "integral",
            one,
            ["over", ["values", ["sub", 1]], ["values", 1]]
        ]),
        j!(["infinite", ["over", ["values", "$x"], ["values", 1]], one]),
        j!([
            "integral",
            ["over", ["values", -66049, 1], ["values", 1]],
            zero
        ]),
        j!([
            "rational",
            ["over", ["values", 360, 0, 0, -360], ["values", 1]],
            zero
        ]),
        j!([
            "rational",
            [
                "over",
                ["values", 1, ["div", 1, 10_i128.pow(30)]],
                ["values", 1]
            ],
            zero
        ]),
    ] {
        assert!(
            propose(&j!({"where":["equations",invalid],"ask":"one"})).is_err(),
            "{invalid}"
        );
    }
    // Clearing the common scale must not inflate the divisor search.
    let m = 10_i128.pow(30);
    let scaled = j!([
        "equations",
        [
            "rational",
            [
                "over",
                ["values", ["div", -1, m], ["div", 1, m]],
                ["values", 1]
            ],
            ["over", ["values"], ["values", m]]
        ]
    ]);
    assert_eq!(values(&scaled)?, vec![Some(Fraction(Z::one(), Z::one()))]);
    // Balance the tree to stay within the scalar depth limit.
    let product = (0..7).fold(j!(1), |x, _| j!(["mul", x, m]));
    let huge = j!(["mul", product, ["mul", product, product]]);
    let oversized = j!([
        "equations",
        [
            "infinite",
            ["over", ["values", ["div", 1, huge]], ["values", 1]],
            one
        ]
    ]);
    raw(&oversized)?;
    assert!(check_size(&oversized).is_err());
    let endpoint = j!([
        "equations",
        [
            "integral",
            ["over", ["values", -65536, 1], ["values", 1]],
            zero
        ]
    ]);
    assert_eq!(
        values(&endpoint)?,
        vec![Some(Fraction(65536.into(), 1.into()))]
    );
    let mut long = vec![j!("values"), j!(-1)];
    long.extend(vec![j!(0); 15]);
    long.push(j!(1));
    let full = j!(["over", long, long]);
    let query = j!(["rational", full, full]);
    raw(&j!(["equations", query]))?;
    assert!(
        raw(&j!([
            "equations",
            query,
            ["rational", full, one],
            ["rational", full, one]
        ]))
        .is_err()
    );
    long.push(j!(0));
    assert!(raw(&j!(["equations", ["rational", ["over", long, long], one]])).is_err());
    let mut qs = vec![j!("equations")];
    qs.extend(vec![j!(["infinite", one, one]); 8]);
    raw(&V::Array(qs.clone()))?;
    qs.push(j!(["infinite", one, one]));
    assert!(raw(&V::Array(qs)).is_err());
    Ok(())
}
