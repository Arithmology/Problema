use super::*;
use crate::tests::{certify, example, reject_lean};

fn root(r: &Ring) -> Option<Elem> {
    r.roots().into_iter().next()
}

fn rings() -> Vec<V> {
    vec![
        j!(["integers"]),
        j!(["residues", 6]),
        j!(["residues", 4]),
        j!(["rationals"]),
        j!(["modulo", 7]),
        j!(["adjoin", ["modulo", 2], 1, 1]),
        j!(["adjoin", ["rationals"], -2, 0]),
        // The Gaussian integers, Z/4[i], the dual numbers and Z[i][√2].
        j!(["extend", ["integers"], 1, 0]),
        j!(["extend", ["residues", 4], 1, 0]),
        j!(["extend", ["rationals"], 0, 0]),
        j!(["extend", ["extend", ["integers"], 1, 0], -2, 0]),
        // GF(4) extended by y^3 + y + 1, and Z/3 by y^3 - 1, which factors.
        j!(["extend", ["adjoin", ["modulo", 2], 1, 1], 1, 1, 0]),
        j!(["extend", ["residues", 3], -1, 0, 0]),
    ]
}

// A small deterministic generator.
struct Seed(u64);
impl Seed {
    fn next(&mut self, k: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % k
    }
    fn element(&mut self, r: &Ring) -> Elem {
        let mut x = r.zero();
        for a in 0..r.size() {
            let mut e = r.zero();
            e[a] = Fraction(Z::one(), Z::one());
            let c = r.int(&Z::from(self.next(7) as i64 - 3));
            x = r.add(&x, &r.mul(&c, &e));
        }
        x
    }
}

#[test]
fn ring_laws_and_known_values() -> Result<()> {
    let mut s = Seed(0x9e3779b97f4a7c15);
    for v in rings() {
        let r = ring(&v)?;
        let one = r.int(&Z::one());
        for _ in 0..40 {
            let (a, b, c) = (s.element(&r), s.element(&r), s.element(&r));
            assert_eq!(r.mul(&a, &b), r.mul(&b, &a), "{v}");
            assert_eq!(r.mul(&r.mul(&a, &b), &c), r.mul(&a, &r.mul(&b, &c)), "{v}");
            assert_eq!(
                r.mul(&a, &r.add(&b, &c)),
                r.add(&r.mul(&a, &b), &r.mul(&a, &c)),
                "{v}"
            );
            assert_eq!(r.mul(&a, &one), a, "{v}");
            assert!(r.is_zero(&r.add(&a, &r.neg(&a))), "{v}");
        }
        // The root satisfies its polynomial and spans the coordinates.
        if let Ring::Extend(b, m) = &r {
            let x = root(&r).unwrap();
            let mut total = r.pow(&x, m.len() as u32);
            for (i, c) in m.iter().enumerate() {
                total = r.add(&total, &r.mul(&r.int(c), &r.pow(&x, i as u32)));
            }
            assert!(r.is_zero(&total), "{v}");
            for i in 0..m.len() {
                let p = r.pow(&x, i as u32);
                for (j, chunk) in p.chunks(b.size()).enumerate() {
                    let unit = if i == j { b.int(&Z::one()) } else { b.zero() };
                    assert_eq!(chunk.to_vec(), unit, "{v}");
                }
            }
        }
        if let Some(es) = r.elements() {
            assert_eq!(Z::from(es.len()), r.order().unwrap(), "{v}");
            assert_eq!(es.iter().collect::<Set<_>>().len(), es.len(), "{v}");
        }
    }
    let f = |n: i64| Fraction(Z::from(n), Z::one());
    // i^2 = -1 in Z[i], (1+i)^2 = 2i in Z/4[i] and its fourth power is 0,
    // ε^2 = 0 for the dual numbers.
    let zi = ring(&j!(["extend", ["integers"], 1, 0]))?;
    let i = root(&zi).unwrap();
    assert_eq!(zi.mul(&i, &i), vec![f(-1), f(0)]);
    let z4i = ring(&j!(["extend", ["residues", 4], 1, 0]))?;
    let u = z4i.add(&z4i.int(&Z::one()), &root(&z4i).unwrap());
    assert_eq!(z4i.pow(&u, 2), vec![f(0), f(2)]);
    assert!(z4i.is_zero(&z4i.pow(&u, 4)));
    let dual = ring(&j!(["extend", ["rationals"], 0, 0]))?;
    let e = root(&dual).unwrap();
    assert!(dual.is_zero(&dual.mul(&e, &e)));
    // A root of x + 3 over the residues modulo 5 is 2; √2 i squares to -2.
    assert_eq!(
        root(&ring(&j!(["extend", ["residues", 5], 3]))?),
        Some(vec![f(2)])
    );
    // In Z[i][√2] the roots are √2 then i, and (√2 i)^2 = -2.
    let nested = ring(&j!(["extend", ["extend", ["integers"], 1, 0], -2, 0]))?;
    let rs = nested.roots();
    assert_eq!(
        rs,
        [vec![f(0), f(0), f(1), f(0)], vec![f(0), f(1), f(0), f(0)]]
    );
    let w = nested.mul(&rs[0], &rs[1]);
    assert_eq!(nested.mul(&w, &w), vec![f(-2), f(0), f(0), f(0)]);
    Ok(())
}

// Evaluate the expression directly, without collecting coefficients.
fn direct(r: &Ring, e: &V, x: &[Elem]) -> Result<Option<Elem>> {
    Ok(match op(e) {
        Ok(("monomial", ks)) => {
            let mut v = r.int(&Z::one());
            for (k, p) in ks.iter().zip(x) {
                v = r.mul(&v, &r.pow(p, k.as_u64().unwrap() as u32));
            }
            Some(v)
        }
        Ok(("neg", [a])) => direct(r, a, x)?.map(|v| r.neg(&v)),
        Ok((name @ ("add" | "sub" | "mul"), [a, b])) => {
            let (Some(u), Some(v)) = (direct(r, a, x)?, direct(r, b, x)?) else {
                return Ok(None);
            };
            Some(match name {
                "add" => r.add(&u, &v),
                "sub" => r.sub(&u, &v),
                _ => r.mul(&u, &v),
            })
        }
        Ok(("pow", [a, k])) => direct(r, a, x)?.map(|v| r.pow(&v, k.as_u64().unwrap() as u32)),
        _ => eval(r, e)?,
    })
}

fn random(s: &mut Seed, depth: usize, n: usize) -> V {
    if depth == 0 || s.next(4) == 0 {
        return match s.next(3) {
            0 => j!(s.next(9) as i64 - 4),
            1 => {
                if s.next(2) == 0 {
                    j!(["root"])
                } else {
                    j!(["root", 1])
                }
            }
            _ => {
                let mut m = vec![j!("monomial")];
                m.extend((0..n).map(|_| j!(s.next(3))));
                V::Array(m)
            }
        };
    }
    match s.next(5) {
        0 => j!(["neg", random(s, depth - 1, n)]),
        1 => j!(["add", random(s, depth - 1, n), random(s, depth - 1, n)]),
        2 => j!(["sub", random(s, depth - 1, n), random(s, depth - 1, n)]),
        3 => j!(["mul", random(s, depth - 1, n), random(s, depth - 1, n)]),
        _ => j!(["pow", random(s, depth - 1, n), s.next(4)]),
    }
}

#[test]
fn expansion_agrees_with_direct_evaluation() -> Result<()> {
    let mut s = Seed(0x2545f4914f6cdd1d);
    let mut checked = 0;
    for v in rings() {
        let r = ring(&v)?;
        for n in 0..3 {
            for _ in 0..30 {
                let e = random(&mut s, 4, n);
                let Some(table) = expand(&r, &e, n)? else {
                    assert!(direct(&r, &e, &vec![r.zero(); n])?.is_none());
                    continue;
                };
                for _ in 0..4 {
                    let x: Vec<Elem> = (0..n).map(|_| s.element(&r)).collect();
                    assert_eq!(at(&r, &table, &x)?, direct(&r, &e, &x)?.unwrap(), "{v} {e}");
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 1000, "{checked}");
    // Over the residues modulo 7, compare coefficients with a dense product.
    let r = ring(&j!(["residues", 7]))?;
    for _ in 0..200 {
        let a: Vec<i64> = (0..4).map(|_| s.next(7) as i64).collect();
        let b: Vec<i64> = (0..3).map(|_| s.next(7) as i64).collect();
        let poly = |cs: &[i64]| {
            let terms: Vec<V> = cs
                .iter()
                .enumerate()
                .map(|(i, c)| j!(["mul", c, ["monomial", i]]))
                .collect();
            terms.into_iter().reduce(|x, y| j!(["add", x, y])).unwrap()
        };
        let table = expand(&r, &j!(["mul", poly(&a), poly(&b)]), 1)?.unwrap();
        for k in 0..6 {
            let dense: i64 = (0..=k)
                .filter(|&i| i < 4 && k - i < 3)
                .map(|i| a[i] * b[k - i])
                .sum::<i64>()
                % 7;
            let found = table.get(&vec![k]).map_or(0, |c| c[0].0.to_i64().unwrap());
            assert_eq!(found, dense);
        }
    }
    Ok(())
}

fn question(r: V, part: usize, n: usize, e: V, queries: Vec<V>) -> V {
    let mut w = vec![j!("ringpoly"), r, j!(["part", part]), j!(n), e];
    w.extend(queries);
    V::Array(w)
}

fn answers(e: &V) -> Result<Vec<Option<i64>>> {
    Ok(values(e)?
        .into_iter()
        .map(|v| v.map(|f| f.0.to_i64().unwrap()))
        .collect())
}

#[test]
fn identities_as_functions_and_as_polynomials() -> Result<()> {
    let x = || j!(["monomial", 1]);
    let pair = |r: V, k: u64, rhs: V| -> Result<Vec<Option<i64>>> {
        answers(&question(
            r,
            0,
            1,
            j!(["pow", x(), k]),
            vec![j!(["identity", rhs.clone()]), j!(["functional", rhs])],
        ))
    };
    // Fermat: x^p agrees with x at every point of GF(p), not formally.
    for p in [2, 3, 5, 7, 11] {
        assert_eq!(pair(j!(["modulo", p]), p, x())?, [Some(0), Some(1)]);
    }
    for p in [3, 5, 7, 11] {
        assert_eq!(pair(j!(["modulo", p]), p - 1, x())?, [Some(0), Some(0)]);
    }
    assert_eq!(
        pair(j!(["adjoin", ["modulo", 2], 1, 1]), 4, x())?,
        [Some(0), Some(1)]
    );
    assert_eq!(
        pair(j!(["adjoin", ["modulo", 3], 1, 0]), 9, x())?,
        [Some(0), Some(1)]
    );
    assert_eq!(
        pair(j!(["adjoin", ["modulo", 2], 1, 1]), 2, x())?,
        [Some(0), Some(0)]
    );
    // x^3 = x on Z/6, and 2x^2 = 2x on Z/4, but x^2 differs from x on Z/6.
    assert_eq!(pair(j!(["residues", 6]), 3, x())?, [Some(0), Some(1)]);
    assert_eq!(pair(j!(["residues", 6]), 2, x())?, [Some(0), Some(0)]);
    let z4 = answers(&question(
        j!(["residues", 4]),
        0,
        1,
        j!(["mul", 2, ["pow", x(), 2]]),
        vec![
            j!(["identity", ["mul", 2, x()]]),
            j!(["functional", ["mul", 2, x()]]),
        ],
    ))?;
    assert_eq!(z4, [Some(0), Some(1)]);
    // In two variables over GF(2), xy + xy^2 vanishes everywhere.
    let e = j!(["add", ["monomial", 1, 1], ["monomial", 1, 2]]);
    let q = question(
        j!(["modulo", 2]),
        0,
        2,
        e,
        vec![
            j!(["identity", 0]),
            j!(["functional", 0]),
            j!(["coefficients"]),
        ],
    );
    assert_eq!(answers(&q)?, [Some(0), Some(1), Some(1)]);
    // (1+i)^8 = 16 in the Gaussian integers; binomials over the integers.
    let gauss = question(
        j!(["extend", ["integers"], 1, 0]),
        0,
        0,
        j!(["pow", ["add", 1, ["root"]], 8]),
        vec![j!(["evaluate"]), j!(["coefficients"])],
    );
    assert_eq!(answers(&gauss)?, [Some(16), Some(16)]);
    let binomial = question(
        j!(["integers"]),
        0,
        2,
        j!(["pow", ["add", ["monomial", 1, 0], ["monomial", 0, 1]], 6]),
        vec![j!(["coefficients"]), j!(["coefficient", 3, 3])],
    );
    assert_eq!(
        answers(&binomial)?,
        [Some(1), Some(6), Some(15), Some(20), Some(20)]
    );
    // (1+ε)^5 = 1 + 5ε for the dual numbers, and 1/(1+√2) = √2 - 1.
    let dual = question(
        j!(["extend", ["rationals"], 0, 0]),
        1,
        0,
        j!(["pow", ["add", 1, ["root"]], 5]),
        vec![j!(["evaluate"])],
    );
    assert_eq!(answers(&dual)?, [Some(5)]);
    let sqrt2 = question(
        j!(["adjoin", ["rationals"], -2, 0]),
        1,
        1,
        j!(["mul", ["div", 1, ["add", 1, ["root"]]], ["monomial", 1]]),
        vec![j!(["coefficient", 1]), j!(["evaluate", 1])],
    );
    assert_eq!(answers(&sqrt2)?, [Some(1), Some(1)]);
    // Undefined scalars: division by zero, and a root the ring lacks.
    let none = question(
        j!(["rationals"]),
        0,
        1,
        j!(["div", 1, 0]),
        vec![j!(["coefficients"])],
    );
    assert!(values(&none)?.is_empty());
    let rootless = question(
        j!(["residues", 6]),
        0,
        1,
        x(),
        vec![j!(["identity", ["root"]]), j!(["evaluate", ["root"]])],
    );
    assert_eq!(values(&rootless)?, [None, None]);
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let grid = family::expand(&example("ringpoly"))?;
    let gf4 = j!(["adjoin", ["modulo", 2], 1, 1]);
    let x = || j!(["monomial", 1]);
    let ps = vec![
        grid[2].clone(),
        grid[10].clone(),
        grid[18].clone(),
        j!({"where":["ringpoly",gf4,["part",1],1,["pow",["add",x(),["root"]],4],
            ["functional",["add",["pow",x(),4],["pow",["root"],4]]],["identity",["add",x(),["root"]]],
            ["coefficients"],["evaluate",["root"]]],"ask":"all"}),
        j!({"where":["ringpoly",["extend",["extend",["integers"],1,0],-2,0],["part",3],0,
            ["pow",["add",1,["mul",["root"],["root",1]]],3],["evaluate"]],"ask":"one"}),
        j!({"where":["ringpoly",["adjoin",["rationals"],-2,0],["part",1],1,
            ["mul",["div",1,["add",1,["root"]]],x()],["coefficient",1],["evaluate",["root"]]],"ask":"all"}),
        j!({"where":["ringpoly",["extend",["residues",4],1,0],["part",1],1,
            ["pow",["add",x(),["root"]],2],["coefficients"],["functional",["add",["pow",x(),2],["mul",2,["mul",["root"],x()]]]]],"ask":"all"}),
        j!({"where":["ringpoly",["integers"],["part",0],2,
            ["pow",["sub",["monomial",1,0],["monomial",0,1]],4],["coefficient",2,2],["identity",
            ["sub",["pow",["monomial",1,0],4],["mul",4,["monomial",3,1]]]]],"ask":"all"}),
    ];
    let bs = certify(ps.clone())?;
    let set = |v: &V| -> Vec<(i64, i64)> {
        let mut xs: Vec<(i64, i64)> = v
            .as_array()
            .unwrap()
            .iter()
            .map(|p| (p[0].as_i64().unwrap(), p[1].as_i64().unwrap()))
            .collect();
        xs.sort();
        xs
    };
    let whole = |xs: &[i64]| xs.iter().map(|&x| (x, 1)).collect::<Vec<_>>();
    // (x+a)^3 over Z/6 at a = 0, 1, 2: identity with x^3 + a^3 fails only
    // at a = 1, but the two agree as functions every time.
    assert_eq!(set(&bs[0]["answer"]), whole(&[0, 1, 5]));
    assert_eq!(set(&bs[1]["answer"]), whole(&[0, 1, 3]));
    assert_eq!(set(&bs[2]["answer"]), whole(&[0, 1, 2]));
    // Over GF(4), (x+ω)^4 = x^4 + ω^4 = x^4 + ω, which agrees with x + ω
    // as a function, and its coefficients are 1 and ω.
    assert_eq!(set(&bs[3]["answer"]), whole(&[0, 1]));
    // (1+√2 i)^3 = -5 + √2 i: the coordinate of √2 i is 1.
    assert_eq!(bs[4]["answer"], j!([1, 1]));
    // (√2-1)x has √2-coordinate 1, and its value 2-√2 at √2 has -1.
    assert_eq!(set(&bs[5]["answer"]), whole(&[-1, 1]));
    // (x+i)^2 = x^2 + 2ix + 3 over Z/4[i]: i-parts 0 and 2, and it differs
    // from x^2 + 2ix at every point.
    assert_eq!(set(&bs[6]["answer"]), whole(&[0, 2]));
    // (x-y)^4 has 6 x^2y^2 and is not x^4 - 4x^3y.
    assert_eq!(set(&bs[7]["answer"]), whole(&[0, 6]));
    let mut forged = bs[1].clone();
    forged["answer"] = j!([[1, 1], [3, 1]]);
    let c = verify::prepare(&ps[1], forged, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[1], bs[1].clone(), Judgment::Fidelity, 0)?;
    for (from, to) in [
        ("(.functional", "(.identity"),
        ("(Number.residues 6)", "(Number.residues 3)"),
        ("RingPolynomial.solve R 0", "RingPolynomial.solve R 1"),
    ] {
        let wrong = c.code.replacen(from, to, 1);
        assert_ne!(wrong, c.code, "{from}");
        reject_lean(&wrong, &c.targets);
    }
    Ok(())
}

#[test]
fn invalid_inputs_and_resource_limits() -> Result<()> {
    let x = || j!(["monomial", 1]);
    let bad = [
        question(j!(["residues", 1]), 0, 1, x(), vec![]),
        question(j!(["residues", 0]), 0, 1, x(), vec![]),
        question(j!(["modulo", 6]), 0, 1, x(), vec![]),
        question(j!(["integers"]), 1, 1, x(), vec![]),
        question(j!(["integers"]), 0, 9, j!(1), vec![]),
        question(j!(["integers"]), 0, 1, j!(["div", 1, 2]), vec![]),
        question(j!(["residues", 7]), 0, 1, j!(["div", 1, 2]), vec![]),
        question(j!(["integers"]), 0, 1, x(), vec![j!(["functional", x()])]),
        question(j!(["rationals"]), 0, 1, x(), vec![j!(["functional", x()])]),
        question(j!(["extend", ["integers"]]), 0, 1, x(), vec![]),
        question(
            j!(["extend", ["integers"], 1, 0, 0, 0, 0, 0, 0, 0, 0]),
            0,
            1,
            x(),
            vec![],
        ),
        question(j!(["extend", ["integers"], 1_000_001]), 0, 1, x(), vec![]),
        question(
            j!([
                "extend",
                ["extend", ["extend", ["extend", ["integers"], 1], 1], 1],
                1
            ]),
            0,
            1,
            x(),
            vec![],
        ),
        question(
            j!([
                "extend",
                ["adjoin", ["rationals"], 1, 0, 0, 0],
                1,
                0,
                0,
                0,
                0
            ]),
            0,
            1,
            x(),
            vec![],
        ),
        question(
            j!(["adjoin", ["extend", ["integers"], 1, 0], 1, 0]),
            0,
            1,
            x(),
            vec![],
        ),
        question(j!(["integers"]), 0, 1, x(), vec![j!(["coefficient", 1, 2])]),
        question(j!(["integers"]), 0, 1, x(), vec![j!(["evaluate"])]),
        question(j!(["integers"]), 0, 1, x(), vec![j!(["rank"])]),
        question(j!(["integers"]), 0, 1, j!(["pow", x(), 65]), vec![]),
        // 7^5 points, and 2^16 products.
        question(j!(["modulo", 7]), 0, 5, j!(1), vec![j!(["functional", 1])]),
        question(
            j!(["extend", ["integers"], 1, 0, 0, 0, 0, 0, 0, 0]),
            0,
            1,
            j!(["pow", ["add", x(), ["root"]], 40]),
            vec![],
        ),
        // Grouping 64 monomials costs more than their 2,088 products.
        question(
            j!(["integers"]),
            0,
            1,
            j!([
                "pow",
                (1..8).fold(j!(1), |a, k| j!(["add", a, ["monomial", k]])),
                9
            ]),
            vec![],
        ),
        // A sweep of 4096 points at degree 21.
        question(
            j!(["residues", 16]),
            0,
            3,
            j!(["monomial", 7, 7, 7]),
            vec![j!(["functional", ["monomial", 7, 7, 7]])],
        ),
        // Coefficients beyond 4096 bits.
        question(
            j!(["integers"]),
            0,
            1,
            j!([
                "pow",
                ["add", x(), 1_000_000_000_000_000_000_000_000_000i128],
                64
            ]),
            vec![],
        ),
    ];
    for e in bad {
        assert!(raw(&e).is_err() || check_size(&e).is_err(), "{e}");
    }
    // Within the limits: GF(4) in three variables has 64 points.
    let e = question(
        j!(["adjoin", ["modulo", 2], 1, 1]),
        0,
        3,
        j!(["pow", ["monomial", 1, 1, 1], 4]),
        vec![j!(["functional", ["monomial", 1, 1, 1]])],
    );
    raw(&e)?;
    assert_eq!(answers(&e)?, [Some(1)]);
    Ok(())
}

#[test]
fn manifests_reduce_in_the_declaration() -> Result<()> {
    for p in family::expand(&example("ringpoly"))? {
        crate::manifest(&p)?;
    }
    // Over Z/6 the last product and the reduction stay in the declaration.
    let p = j!({"where":["ringpoly",["residues",6],["part",0],1,
        ["mul",["add",["monomial",1],1],["add",["monomial",1],5]],["coefficient",1]],"ask":"one"});
    let text = crate::manifest(&p)?.to_string();
    assert!(text.contains("mod("), "{text}");
    let p = j!({"where":["ringpoly",["adjoin",["modulo",2],1,1],["part",0],1,
        ["pow",["monomial",1],2],["functional",["monomial",1]],["evaluate",["root"]]],"ask":"all"});
    crate::manifest(&p)?;
    Ok(())
}
