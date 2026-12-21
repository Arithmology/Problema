use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn two() -> V {
    j!(["field", 2, ["plus", 0, 1, 1, 0], ["times", 0, 0, 0, 1]])
}

fn four() -> V {
    j!([
        "field",
        4,
        ["plus", 0, 1, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 3, 2, 1, 0],
        ["times", 0, 0, 0, 0, 0, 1, 2, 3, 0, 2, 3, 1, 0, 3, 1, 2]
    ])
}

fn scalar(x: usize) -> Option<Fraction> {
    Some(Fraction(Z::from(x), Z::one()))
}

#[test]
fn all_tables_on_two_elements() -> Result<()> {
    for bits in 0..256 {
        let mut table = two();
        for k in 0..8 {
            table[2 + k / 4][1 + k % 4] = j!((bits >> k) & 1);
        }
        let input = j!(["extensions", table, ["isfield"], ["value", 1]]);
        let valid = table == two();
        assert_eq!(
            values(&input)?,
            [scalar(valid.into()), if valid { scalar(1) } else { None }]
        );
    }
    Ok(())
}

// The label a+2b represents a+bt with t²=t+1. Both nontrivial
// elements have inverse equal to their conjugate.
#[test]
fn quadratic_extension_oracle() -> Result<()> {
    let product = |x: usize, y: usize| {
        let (a, b, c, d) = (x % 2, x / 2, y % 2, y / 2);
        ((a * c + b * d) % 2) + 2 * ((a * d + b * c + b * d) % 2)
    };
    let f = Table::parse(&four())?;
    for a in 0..4 {
        for b in 0..4 {
            let input = j!([
                "extensions",
                four(),
                ["value", ["fadd", a, b]],
                ["value", ["fsub", a, b]],
                ["value", ["fmul", a, b]],
                ["value", ["fdiv", a, b]]
            ]);
            let quotient = if b == 0 {
                None
            } else {
                scalar(product(a, product(b, b)))
            };
            assert_eq!(
                values(&input)?,
                [
                    scalar(a ^ b),
                    scalar(a ^ b),
                    scalar(product(a, b)),
                    quotient
                ]
            );
        }
    }
    for bits in 0..16 {
        let s = (0..4).filter(|i| bits & (1 << i) != 0).collect::<Vec<_>>();
        assert_eq!(f.subfield(&s), bits == 3 || bits == 15);
    }
    for i in 0..256 {
        let u = [i % 4, i / 4 % 4, i / 16 % 4, i / 64];
        assert_eq!(f.embedding(&f, &u), u == [0, 1, 2, 3] || u == [0, 1, 3, 2]);
    }
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let f = four();
    let g = two();
    let u = j!(["map", 0, 1]);
    let invalid = j!(["map", 0, 2]);
    let involution = j!(["map", 0, 1, 3, 2]);
    let q = |a: V| j!({"where":["extensions",f,a],"ask":"unique"});
    let mut broken = f.clone();
    broken[3][16] = j!(0);
    let ps = vec![
        q(j!(["value", ["fdiv", 1, 2]])),
        q(j!([
            "value",
            ["fsub", ["lift", f, involution, 2], ["lift", g, u, 1]]
        ])),
        q(j!(["subfield", ["points", 0, 1, 0]])),
        q(j!(["subfield", ["points", 0, 1, 3]])),
        q(j!(["embedding", g, u])),
        q(j!(["embedding", g, invalid])),
        q(j!(["embedding", broken, ["map", 0, 1, 2, 3]])),
        j!({"where":["extensions",broken,["isfield"],["value",2]],"ask":"unique"}),
        q(j!(["value", ["lift", g, invalid, 1]])),
        q(j!(["value", ["fdiv", 0, 0]])),
        q(j!(["value", ["div", 1, 2]])),
        q(j!(["value", ["div", 1, 0]])),
        q(j!(["value", ["lift", g, u, 2]])),
    ];
    let bs = certify(ps.clone())?;
    for (i, x) in [3, 2, 1, 0, 1, 0, 0, 0].into_iter().enumerate() {
        assert_eq!(bs[i]["answer"], j!([x, 1]));
    }
    for b in &bs[8..] {
        assert_eq!(b["refutation"], j!(["empty"]));
    }
    let mut bad = bs[0].clone();
    bad["answer"] = j!([2, 1]);
    let c = verify::prepare(&ps[0], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(
        &c.code.replacen(".apply .div", ".apply .mul", 1),
        &c.targets,
    );
    Ok(())
}

#[test]
fn boundaries_and_template() -> Result<()> {
    let ps = crate::family::expand(&example("extensions"))?;
    assert_eq!(ps.len(), 24);
    for i in 0..3 {
        assert_eq!(propose(&ps[i * 8 + 3])?["answer"], j!(i));
    }
    let f = two();
    let query = |q: V| j!(["extensions", f, q]);
    let field = |t: V| j!(["extensions", t, ["isfield"]]);
    let mut deep = j!(1);
    for _ in 0..11 {
        deep = j!(["fadd", deep, 1]);
    }
    assert!(raw(&query(j!(["value", deep]))).is_ok());
    let mut many = j!(["extensions", f]);
    many.as_array_mut()
        .unwrap()
        .extend(vec![j!(["isfield"]); 16]);
    assert!(raw(&many).is_ok());
    many.as_array_mut().unwrap().push(j!(["value", 1]));
    let mut huge = j!(["extensions", four()]);
    huge.as_array_mut()
        .unwrap()
        .extend(vec![j!(["embedding", four(), ["map", 0, 1, 2, 3]]); 9]);
    assert!(raw(&huge).is_ok());
    huge.as_array_mut()
        .unwrap()
        .push(j!(["embedding", f, ["map", 0, 1]]));
    for e in [
        j!(["extensions"]),
        field(j!(["field", 1, ["plus", 0], ["times", 0]])),
        field(j!(["field", 9, f[2], f[3]])),
        field(j!(["field", ["add", 1, 1], f[2], f[3]])),
        field(j!(["field", 2, ["plus", 0, 1, 1], f[3]])),
        field(j!(["field", 2, ["plus", 0, 1, 1, 2], f[3]])),
        field(j!(["field", 2, f[2], ["times", 0, -1, 0, 1]])),
        field(j!(["field", 2, f[2], ["times", 0, 0, 0, 1, 0]])),
        query(j!(["value", ["fadd", deep, 1]])),
        query(j!(["value", ["fdiv", 1]])),
        query(j!(["value", ["lift", f, ["map", 1], 1]])),
        query(j!(["value", ["var", "x"]])),
        query(j!(["subfield", ["points", 2]])),
        query(j!(["embedding", f, ["map", 1, 2]])),
        query(j!(["embedding", f, ["map", 0, 1, 1]])),
        many,
        huge,
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err(), "{e}");
    }
    Ok(())
}
