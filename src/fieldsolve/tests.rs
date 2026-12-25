use super::*;
use crate::tests::{certify, example, reject_lean};

fn queries(n: usize) -> Vec<V> {
    let mut qs = vec![
        j!(["rank"]),
        j!(["nullity"]),
        j!(["consistent"]),
        j!(["determined"]),
    ];
    for i in 0..n {
        qs.push(j!(["isfree", i]));
        qs.push(j!(["solution", i]));
        qs.push(j!(["particular", i]));
        for k in 0..n {
            qs.push(j!(["kernel", k, i]));
        }
    }
    qs
}

// Brute force over a finite field given by its addition and multiplication
// on codes 0..q: every observation is read from the solution sets.
fn oracle(
    q: usize,
    add: impl Fn(usize, usize) -> usize,
    mul: impl Fn(usize, usize) -> usize,
    a: &[[usize; 2]; 2],
    b: [usize; 2],
    specified: [usize; 2],
) -> Vec<Option<usize>> {
    let points: Vec<[usize; 2]> = (0..q * q).map(|c| [c % q, c / q]).collect();
    let fits = |x: &[usize; 2], rhs: [usize; 2]| {
        (0..2).all(|r| add(mul(a[r][0], x[0]), mul(a[r][1], x[1])) == rhs[r])
    };
    let s: Vec<_> = points.iter().filter(|x| fits(x, b)).collect();
    let s0: Vec<_> = points.iter().filter(|x| fits(x, [0, 0])).collect();
    let nullity = [1, q, q * q].iter().position(|&k| k == s0.len()).unwrap();
    let free: Vec<bool> = (0..2)
        .map(|i| {
            s0.iter()
                .any(|x| x[i] == 1 && (i + 1..2).all(|j| x[j] == 0))
        })
        .collect();
    let pick = |set: &[&[usize; 2]], want: &dyn Fn(&[usize; 2]) -> bool| -> Option<[usize; 2]> {
        let hits: Vec<[usize; 2]> = set.iter().filter(|x| want(x)).map(|x| **x).collect();
        assert!(hits.len() <= 1);
        hits.first().copied()
    };
    let particular = pick(&s, &|x: &[usize; 2]| (0..2).all(|j| !free[j] || x[j] == 0));
    let chosen = pick(&s, &|x: &[usize; 2]| {
        (0..2).all(|j| !free[j] || x[j] == specified[j])
    });
    let mut out = vec![
        Some(2 - nullity),
        Some(nullity),
        Some(usize::from(!s.is_empty())),
        Some(usize::from(s.len() == 1)),
    ];
    for i in 0..2 {
        out.push(Some(usize::from(free[i])));
        out.push(if s.len() == 1 { Some(s[0][i]) } else { None });
        out.push(particular.map(|x| x[i]));
        for k in 0..2 {
            let v = free[k].then(|| {
                pick(&s0, &|x: &[usize; 2]| {
                    (0..2).all(|j| !free[j] || x[j] == usize::from(j == k))
                })
                .unwrap()[i]
            });
            out.push(v);
        }
    }
    out.push(chosen.map(|x| x[0]));
    out.push(chosen.map(|x| x[1]));
    out
}

fn counts(n: usize) -> Vec<bool> {
    let mut out = vec![true; 4];
    for _ in 0..n {
        out.extend([true, false, false]);
        out.extend(vec![false; n]);
    }
    out.extend(vec![false; n]);
    out
}

#[test]
fn all_two_by_two_systems_over_three_and_four_elements() -> Result<()> {
    let gf3 = (
        3,
        |x: usize, y: usize| (x + y) % 3,
        |x: usize, y: usize| x * y % 3,
    );
    // GF(4) with ω² = ω + 1: codes c0 + 2 c1 for c0 + c1 ω.
    let table = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]];
    let gf4 = (
        4,
        |x: usize, y: usize| x ^ y,
        move |x: usize, y: usize| table[x][y],
    );
    let is_count = counts(2);
    let mut seen = 0;
    for code in 0..729 {
        let c: Vec<usize> = (0..6).map(|k| code / 3usize.pow(k) % 3).collect();
        let (a, b) = ([[c[0], c[1]], [c[2], c[3]]], [c[4], c[5]]);
        // Residues may be written negative.
        let s = |x: usize| j!(if x == 2 { -1 } else { x as i64 });
        let mut e = vec![
            j!("fieldsolve"),
            j!(["modulo", 3]),
            j!(["part", 0]),
            j!(2),
            j!([
                "equations",
                ["equation", s(b[0]), s(a[0][0]), s(a[0][1])],
                ["equation", s(b[1]), s(a[1][0]), s(a[1][1])]
            ]),
        ];
        e.extend(queries(2));
        e.push(j!(["specified", 0, ["values", 2, 1]]));
        e.push(j!(["specified", 1, ["values", 2, 1]]));
        let want = oracle(gf3.0, gf3.1, gf3.2, &a, b, [2, 1]);
        let got = values(&V::Array(e))?;
        let want: Vec<_> = want
            .iter()
            .map(|v| v.map(|x| Fraction(x.into(), Z::one())))
            .collect();
        assert_eq!(got, want, "{code}");
        seen += 1;
    }
    let elem = |x: usize| match x {
        0 | 1 => j!(x),
        2 => j!(["root"]),
        _ => j!(["add", 1, ["root"]]),
    };
    for code in 0..4096 {
        let c: Vec<usize> = (0..6).map(|k| code >> (2 * k) & 3).collect();
        let (a, b) = ([[c[0], c[1]], [c[2], c[3]]], [c[4], c[5]]);
        let want = oracle(gf4.0, gf4.1, gf4.2, &a, b, [3, 2]);
        for part in 0..2 {
            let mut e = vec![
                j!("fieldsolve"),
                j!(["adjoin", ["modulo", 2], 1, 1]),
                j!(["part", part]),
                j!(2),
                j!([
                    "equations",
                    ["equation", elem(b[0]), elem(a[0][0]), elem(a[0][1])],
                    ["equation", elem(b[1]), elem(a[1][0]), elem(a[1][1])]
                ]),
            ];
            e.extend(queries(2));
            e.push(j!(["specified", 0, ["values", elem(3), elem(2)]]));
            e.push(j!(["specified", 1, ["values", elem(3), elem(2)]]));
            let got = values(&V::Array(e))?;
            let want: Vec<_> = want
                .iter()
                .zip(&is_count)
                .map(|(v, &count)| {
                    v.map(|x| {
                        let x = if count { x } else { x >> part & 1 };
                        Fraction(x.into(), Z::one())
                    })
                })
                .collect();
            assert_eq!(got, want, "{code} {part}");
        }
        seen += 1;
    }
    assert_eq!(seen, 729 + 4096);
    Ok(())
}

#[test]
fn quadratic_field_systems_match_cramer() -> Result<()> {
    // Independent arithmetic in Q(√2): pairs (p, q) for p + q√2.
    type P = (Fraction, Fraction);
    let f = |a: i64| Fraction(a.into(), Z::one());
    let add =
        |x: &Fraction, y: &Fraction| Fraction::new(&x.0 * &y.1 + &y.0 * &x.1, &x.1 * &y.1).unwrap();
    let mul = |x: &Fraction, y: &Fraction| Fraction::new(&x.0 * &y.0, &x.1 * &y.1).unwrap();
    let neg = |x: &Fraction| Fraction(-&x.0, x.1.clone());
    let times = |x: &P, y: &P| {
        (
            add(&mul(&x.0, &y.0), &mul(&f(2), &mul(&x.1, &y.1))),
            add(&mul(&x.0, &y.1), &mul(&x.1, &y.0)),
        )
    };
    let minus = |x: &P, y: &P| (add(&x.0, &neg(&y.0)), add(&x.1, &neg(&y.1)));
    let divide = |x: &P, y: &P| {
        let norm = add(&mul(&y.0, &y.0), &neg(&mul(&f(2), &mul(&y.1, &y.1))));
        let inv = Fraction::new(norm.1.clone(), norm.0.clone()).unwrap();
        let conj = (mul(&y.0, &inv), neg(&mul(&y.1, &inv)));
        times(x, &conj)
    };
    let mut checked = 0;
    for code in 0..2000u64 {
        let c: Vec<i64> = (0..12)
            .map(|k| ((code * 7919 + k * 104729) % (5 + k)) as i64 - 2)
            .collect();
        let pair = |k: usize| (f(c[2 * k]), f(c[2 * k + 1]));
        let (a, b, cc, d, u, v) = (pair(0), pair(1), pair(2), pair(3), pair(4), pair(5));
        let json = |x: &P| {
            j!([
                "add",
                x.0.0.to_string().parse::<i64>().unwrap(),
                ["mul", x.1.0.to_string().parse::<i64>().unwrap(), ["root"]]
            ])
        };
        let det = minus(&times(&a, &d), &times(&b, &cc));
        let zero = det.0.0.is_zero() && det.1.0.is_zero();
        for part in 0..2 {
            let e = j!([
                "fieldsolve",
                ["adjoin", ["rationals"], -2, 0],
                ["part", part],
                2,
                [
                    "equations",
                    ["equation", json(&u), json(&a), json(&b)],
                    ["equation", json(&v), json(&cc), json(&d)]
                ],
                ["determined"],
                ["solution", 0],
                ["solution", 1]
            ]);
            let got = values(&e)?;
            if zero {
                assert_eq!(got[0], Some(f(0)));
                assert_eq!(got[1..], [None, None]);
                continue;
            }
            let x = divide(&minus(&times(&u, &d), &times(&b, &v)), &det);
            let y = divide(&minus(&times(&a, &v), &times(&cc, &u)), &det);
            let at = |p: &P| Some(if part == 0 { p.0.clone() } else { p.1.clone() });
            assert_eq!(got, [Some(f(1)), at(&x), at(&y)], "{e}");
            checked += 1;
        }
    }
    assert!(checked > 3000);
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let grid = family::expand(&example("fieldsolve"))?;
    let sqrt2 = j!(["adjoin", ["rationals"], -2, 0]);
    let gf4 = j!(["adjoin", ["modulo", 2], 1, 1]);
    let zeta8 = j!(["adjoin", ["rationals"], 1, 0, 0, 0]);
    let bad = j!(["div", 1, ["sub", ["root"], ["root"]]]);
    let ps = vec![
        grid[0].clone(),
        grid[10].clone(),
        j!({"where":["fieldsolve",gf4,["part",1],2,
            ["equations",["equation",1,1,["root"]],["equation",0,["root"],1]],
            ["solution",0],["solution",1],["rank"]],"ask":"all"}),
        j!({"where":["fieldsolve",["modulo",7],["part",0],3,
            ["equations",["equation",3,1,2,3],["equation",-1,2,4,6]],
            ["consistent"],["particular",0],["kernel",1,0],["specified",0,["values",0,5,-2]]],"ask":"all"}),
        j!({"where":["fieldsolve",zeta8,["part",2],1,
            ["equations",["equation",1,["sub",1,["root"]]]],["solution",0]],"ask":"one"}),
        j!({"where":["fieldsolve",sqrt2,["part",0],1,
            ["equations",["equation",1,bad]],["rank"]],"ask":"count"}),
        j!({"where":["fieldsolve",["rationals"],["part",0],2,["equations"],["nullity"],["kernel",0,1]],"ask":"all"}),
    ];
    let bs = certify(ps.clone())?;
    // x + √2 y = 1 and √2 x + (n-1) y = 0: y = √2/3 at n = 0, √2/2 at n = 1.
    assert_eq!(bs[0]["answer"], j!([0, 1]));
    assert_eq!(bs[1]["answer"], j!([[0, 1], [1, 2]]));
    // x + ω y = 1 and ω x + y = 0 give x = 1 + ω and y = 1, with rank 2.
    assert_eq!(bs[2]["answer"], j!([[1, 1], [0, 1], [2, 1]]));
    assert_eq!(bs[3]["answer"], j!([[1, 1], [3, 1], [5, 1], [6, 1]]));
    // 1/(1-ζ) = (1+ζ+ζ²+ζ³)/2.
    assert_eq!(bs[4]["answer"], j!([1, 2]));
    assert_eq!(bs[5]["answer"], 0);
    assert_eq!(bs[6]["answer"], j!([[2, 1], [0, 1]]));
    let mut forged = bs[2].clone();
    forged["answer"] = j!([[0, 1], [1, 1], [2, 1], [3, 1]]);
    let c = verify::prepare(&ps[2], forged, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[2], bs[2].clone(), Judgment::Fidelity, 0)?;
    for (from, to) in [
        (".solution 0", ".solution 1"),
        ("FieldSystem.solve K 1", "FieldSystem.solve K 0"),
    ] {
        let wrong = c.code.replacen(from, to, 1);
        assert_ne!(wrong, c.code);
        reject_lean(&wrong, &c.targets);
    }
    // A reducible modulus with forged evidence fails in the kernel.
    let c = verify::prepare(&ps[4], bs[4].clone(), Judgment::Fidelity, 0)?;
    let wrong = c.code.replace("[1, 0, 0, 0]", "[4, 0, 0, 0]");
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn invalid_inputs_and_resource_limits() -> Result<()> {
    let q = j!(["rationals"]);
    for bad in [
        j!(["fieldsolve", q, ["part", 1], 1, ["equations"]]),
        j!(["fieldsolve", q, ["part", -1], 1, ["equations"]]),
        j!(["fieldsolve", q, ["coordinate", 0], 1, ["equations"]]),
        j!(["fieldsolve", ["modulo", 4], ["part", 0], 1, ["equations"]]),
        j!([
            "fieldsolve",
            ["adjoin", ["rationals"], -1, 0],
            ["part", 0],
            1,
            ["equations"]
        ]),
        j!(["fieldsolve", q, ["part", 0], 13, ["equations"]]),
        j!([
            "fieldsolve",
            ["adjoin", ["rationals"], 1, 0, 0, 0, 0, 0, 0, 0],
            ["part", 0],
            7,
            ["equations"]
        ]),
        j!([
            "fieldsolve",
            q,
            ["part", 0],
            1,
            ["equations", ["equation", 0]]
        ]),
        j!([
            "fieldsolve",
            q,
            ["part", 0],
            1,
            ["equations", ["equation", 0, ["root", 1]]]
        ]),
        j!([
            "fieldsolve",
            q,
            ["part", 0],
            1,
            ["equations", ["equation", 0, "x"]]
        ]),
        j!(["fieldsolve", q, ["part", 0], 1, ["equations"], ["rank", 0]]),
        j!([
            "fieldsolve",
            q,
            ["part", 0],
            1,
            ["equations"],
            ["solution", 1]
        ]),
        j!([
            "fieldsolve",
            q,
            ["part", 0],
            1,
            ["equations"],
            ["specified", 0, ["values", 1, 2]]
        ]),
        j!([
            "fieldsolve",
            q,
            ["part", 0],
            1,
            ["equations"],
            ["specified", 0, ["equation", 1]]
        ]),
        j!([
            "fieldsolve",
            q,
            ["part", 0],
            1,
            ["equations"],
            ["kernel", 0, 1]
        ]),
        j!(["fieldsolve", q, ["part", 0], 1]),
    ] {
        assert!(raw(&bad).is_err() || check_size(&bad).is_err(), "{bad}");
    }
    // The largest systems: 16 rows, 64 queries and 48 base coordinates.
    let f = j!(["adjoin", ["rationals"], 1, 0, 0, 0]);
    let mut e = j!(["fieldsolve", f, ["part", 3], 12, ["equations"]]);
    let row = j!(["equation", 1, ["root"], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
    e[4].as_array_mut().unwrap().extend(vec![row.clone(); 16]);
    e.as_array_mut().unwrap().extend(vec![j!(["rank"]); 64]);
    raw(&e)?;
    check_size(&e)?;
    e[4].as_array_mut().unwrap().push(row);
    assert!(raw(&e).is_err());
    e[4].as_array_mut().unwrap().pop();
    e.as_array_mut().unwrap().push(j!(["rank"]));
    assert!(raw(&e).is_err());
    Ok(())
}

#[test]
fn manifests_expand_over_the_base_field_without_answers() -> Result<()> {
    // x + √2 y = 1 and √2 x - y = 0 have x = 1/3 and y = √2/3.
    let p = j!({"where":["fieldsolve",["adjoin",["rationals"],-2,0],["part",1],2,
        ["equations",["equation",1,1,["root"]],["equation",0,["root"],-1]],
        ["solution",0],["solution",1],["rank"]],"ask":"all"});
    let d = crate::manifest(&p)?;
    assert_eq!(
        d["unknowns"],
        j!({"x":"rational","a":"rational","b":"rational","c":"rational","d":"rational"})
    );
    let text = d["constraints"][0].as_str().unwrap();
    assert!(!text.contains("1/3") && !text.contains("/2)"), "{text}");
    // Over GF(4) each coordinate is confined to the residues 0 and 1.
    let p = j!({"where":["fieldsolve",["adjoin",["modulo",2],1,1],["part",0],1,
        ["equations",["equation",1,["root"]]],["solution",0]],"ask":"all"});
    let constraints = crate::manifest(&p)?["constraints"].clone();
    assert!(
        ["((a-0)*(a-1))=0", "((b-0)*(b-1))=0"]
            .iter()
            .all(|c| constraints.as_array().unwrap().contains(&j!(c))),
        "{constraints}"
    );
    // A manifest names at most 24 base coordinates.
    let wide = j!({"where":["fieldsolve",["adjoin",["rationals"],1,0,0,0],["part",0],7,
        ["equations"],["rank"]],"ask":"all"});
    assert!(crate::manifest(&wide).is_err());
    Ok(())
}
