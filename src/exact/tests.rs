use super::*;

fn q(a: i64, b: i64) -> Fraction {
    Fraction::new(a.into(), b.into()).unwrap()
}

fn element(f: &Field, cs: &[i64]) -> Elem {
    f.pad(cs.iter().map(|&c| f.base.int(&Z::from(c))).collect())
}

// A small deterministic generator, so failures reproduce.
struct Seed(u64);
impl Seed {
    fn next(&mut self, n: u64) -> i64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n) as i64
    }
}

#[test]
fn field_laws_and_known_values() -> Result<()> {
    let fields = [
        j!(["rationals"]),
        j!(["modulo", 7]),
        j!(["adjoin", ["rationals"], -2, 0]),
        j!(["adjoin", ["rationals"], -2, 0, 0]),
        j!(["adjoin", ["rationals"], 1, 0, 0, 0]),
        j!(["adjoin", ["rationals"], 1, 0, -10, 0]),
        j!(["adjoin", ["modulo", 2], 1, 1]),
        j!(["adjoin", ["modulo", 3], 1, 0]),
        j!(["adjoin", ["modulo", 2], 1, 1, 0, 1, 1, 0, 0, 0]),
        j!(["adjoin", ["modulo", 5], 3]),
    ];
    let mut seed = Seed(0x9e37_79b9_7f4a_7c15);
    for v in &fields {
        let f = field(v)?;
        let one = f.int(&Z::one());
        let d = f.degree();
        let random = |seed: &mut Seed| {
            let cs: Vec<i64> = (0..d).map(|_| seed.next(7) - 3).collect();
            element(&f, &cs)
        };
        // The root satisfies its polynomial.
        if let Some(m) = &f.modulus {
            let r = f.root().unwrap();
            let mut value = f.pow(&r, d as u32);
            for (k, c) in m.iter().enumerate() {
                value = f.add(&value, &f.mul(&f.int(c), &f.pow(&r, k as u32)));
            }
            assert!(f.is_zero(&value), "{v}");
        }
        for _ in 0..40 {
            let (a, b, c) = (random(&mut seed), random(&mut seed), random(&mut seed));
            assert_eq!(f.mul(&a, &b), f.mul(&b, &a));
            assert_eq!(f.mul(&f.mul(&a, &b), &c), f.mul(&a, &f.mul(&b, &c)));
            assert_eq!(
                f.mul(&a, &f.add(&b, &c)),
                f.add(&f.mul(&a, &b), &f.mul(&a, &c))
            );
            assert!(f.is_zero(&f.sub(&a, &a)));
            match f.inv(&a) {
                Some(i) => assert_eq!(f.mul(&a, &i), one, "{v} {a:?}"),
                None => assert!(f.is_zero(&a)),
            }
        }
    }
    // (1+√2)(√2-1) = 1, 1/∛2 = ∛2²/2, ω² = ω+1 in GF(4), and 1+i
    // generates the units of GF(9).
    let f = field(&j!(["adjoin", ["rationals"], -2, 0]))?;
    assert_eq!(f.inv(&element(&f, &[1, 1])), Some(element(&f, &[-1, 1])));
    let f = field(&j!(["adjoin", ["rationals"], -2, 0, 0]))?;
    let r = f.root().unwrap();
    assert_eq!(f.inv(&r), Some(vec![q(0, 1), q(0, 1), q(1, 2)]));
    let f = field(&j!(["adjoin", ["modulo", 2], 1, 1]))?;
    let w = f.root().unwrap();
    assert_eq!(f.mul(&w, &w), element(&f, &[1, 1]));
    let f = field(&j!(["adjoin", ["modulo", 3], 1, 0]))?;
    let g = element(&f, &[1, 1]);
    let orders: Vec<bool> = (1..=8).map(|k| f.pow(&g, k) == f.int(&Z::one())).collect();
    assert_eq!(
        orders,
        [false, false, false, false, false, false, false, true]
    );
    // Degree one: the root of x + 3 over GF(5) is 2.
    let f = field(&j!(["adjoin", ["modulo", 5], 3]))?;
    assert_eq!(f.root(), Some(vec![q(2, 1)]));
    Ok(())
}

#[test]
fn irreducibility_evidence_and_limits() -> Result<()> {
    // x⁴+1 and x⁸+1 factor modulo every prime and need Kronecker's search.
    for (cs, modular) in [
        (vec![-2, 0], true),
        (vec![1, 0, 0, 0], false),
        (vec![1, 0, -10, 0], false),
        (vec![1, 0, 0, 1, 0, 0], true),
        (vec![1, 0, 0, 0, 0, 0, 0, 0], false),
        (vec![-2, 0, 0], true),
        (vec![1, 1, 1, 1, 1, 1], true),
    ] {
        let mut v = vec![j!("adjoin"), j!(["rationals"])];
        v.extend(cs.iter().map(|c| j!(c)));
        let f = field(&V::Array(v))?;
        assert_eq!(f.evidence.len(), cs.len() / 2);
        let all = f.evidence.iter().all(|e| matches!(e, Evidence::Modulo(_)));
        assert_eq!(all, modular, "{cs:?}");
    }
    for bad in [
        // (x²-2)(x²+2), (x²+2x+2)(x²-2x+2), (x²+x+1)(x²-x+1) and x²-1.
        j!(["adjoin", ["rationals"], -4, 0, 0, 0]),
        j!(["adjoin", ["rationals"], 4, 0, 0, 0]),
        j!(["adjoin", ["rationals"], 1, 0, 1, 0]),
        j!(["adjoin", ["rationals"], -1, 0]),
        // x²+1 = (x+2)(x+3) mod 5 and x⁴+x²+1 = (x²+x+1)² mod 2.
        j!(["adjoin", ["modulo", 5], 1, 0]),
        j!(["adjoin", ["modulo", 2], 1, 0, 1, 0]),
        // Composite moduli, nested extensions and oversized inputs.
        j!(["modulo", 1]),
        j!(["modulo", 91]),
        j!(["modulo", 2147483659u64]),
        j!(["adjoin", ["adjoin", ["rationals"], -2, 0], -3, 0]),
        j!(["adjoin", ["rationals"]]),
        j!(["adjoin", ["rationals"], 1, 0, 0, 0, 0, 0, 0, 0, 0]),
        j!(["adjoin", ["rationals"], 1_000_001, 0]),
        j!(["adjoin", ["modulo", 1019], 1, 0]),
        j!(["polynomial", 1]),
    ] {
        assert!(field(&bad).is_err(), "{bad}");
    }
    // The largest prime and the largest finite search still pass.
    field(&j!(["modulo", 2147483647u64]))?;
    field(&j!(["adjoin", ["modulo", 991], 1, 0]))?;
    // Thirteen small points of x⁸+3 have too many divisor choices.
    let f = field(&j!(["adjoin", ["rationals"], 1, 0, 0, 0, 0, 0, 0, 0]))?;
    let Evidence::Values(ts) = &f.evidence[3] else {
        panic!("expected Kronecker's search")
    };
    let tuples: usize = ts
        .iter()
        .map(|&t| {
            divisors(&value(
                &[
                    Z::one(),
                    Z::zero(),
                    Z::zero(),
                    Z::zero(),
                    Z::zero(),
                    Z::zero(),
                    Z::zero(),
                    Z::zero(),
                ],
                t,
            ))
            .unwrap()
            .len()
        })
        .product();
    assert!(tuples <= TUPLE_LIMIT);
    Ok(())
}

#[test]
fn scalars_and_printers() -> Result<()> {
    let f = field(&j!(["adjoin", ["rationals"], -2, 0]))?;
    let s = j!(["div", 1, ["add", 1, ["root"]]]);
    assert_eq!(eval(&f, &s)?, Some(vec![q(-1, 1), q(1, 1)]));
    assert_eq!(
        eval(&f, &j!(["div", 1, ["sub", ["root"], ["root"]]]))?,
        None
    );
    assert_eq!(
        eval(&f, &j!(["pow", ["root"], 2]))?,
        Some(vec![q(2, 1), q(0, 1)])
    );
    assert!(eval(&f, &j!(["pow", ["root"], 65])).is_err());
    assert!(eval(&f, &j!(["sqrt", 2])).is_err());
    // No root in a prime field.
    assert_eq!(eval(&field(&j!(["modulo", 7]))?, &j!(["root"]))?, None);
    let mut nodes = 0;
    assert_eq!(
        term(&s, &mut nodes)?,
        "(Number.Term.div (Number.Term.int (1 : Int)) (Number.Term.add (Number.Term.int (1 : Int)) Number.Term.root))"
    );
    assert_eq!(nodes, 5);
    assert_eq!(
        meaning(&j!(["sub", ["root"], -1]))?,
        "(K.root.bind fun x => (some ((Lean.Grind.Ring.intCast.intCast (-1 : Int) : K.carrier))).map fun y => x - y)"
    );
    let mut nodes = NODE_LIMIT;
    assert!(term(&j!(1), &mut nodes).is_err());
    Ok(())
}
