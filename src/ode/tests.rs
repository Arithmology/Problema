use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

// Manufacture IVPs and two-point problems from (t + r)^6 - 2t + 3.
// Test every ordered decomposition of each order into ones and twos.
#[test]
fn recover_polynomial() -> Result<()> {
    for r in -2..=2i64 {
        let d = |k: u32, t: i64| {
            if k > 6 {
                return 0;
            }
            let factor = (7 - k..=6).product::<u32>() as i64;
            let affine = match k {
                0 => 3 - 2 * t,
                1 => -2,
                _ => 0,
            };
            factor * (t + r).pow(6 - k) + affine
        };
        let integral = |t: i64| (t + r).pow(7) + 7 * (3 * t - t * t);
        for n in 1..=6u32 {
            let mut forcing = vec![j!("values")];
            for i in 0..=6 - n {
                forcing.push(j!(d(n + i, 0) / (1..=i as i64).product::<i64>()));
            }
            for mask in 0..1u32 << n {
                // A set bit begins a two-point block.
                if mask >> (n - 1) != 0 || mask & (mask << 1) != 0 {
                    continue;
                }
                let mut ks = vec![j!("conditions")];
                let mut k = 0;
                while k < n {
                    let x = k as i64 - 2;
                    if mask & (1 << k) == 0 {
                        ks.push(j!(["pin", x, d(k, x)]));
                        k += 1;
                    } else {
                        ks.push(j!(["ends", x, d(k, x), x - 3, d(k, x - 3)]));
                        k += 2;
                    }
                }
                let mut e = vec![j!("ode"), j!(forcing), j!(ks)];
                let mut expected = vec![];
                for k in 0..=7 {
                    e.push(j!(["differentiate", k, -1]));
                    expected.push(Fraction::new(d(k, -1).into(), 1.into()));
                }
                e.push(j!(["integral", 2, -1]));
                expected.push(Fraction::new((integral(-1) - integral(2)).into(), 7.into()));
                assert_eq!(values(&j!(e))?, expected, "{e:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let bad = j!(["div", 1, 0]);
    let e = j!(["ends", 1, 1, -1, 1]);
    let b = j!(["ends", 0, 0, 2, 48]);
    let ps = vec![
        j!({"where":["ode",["values",24],["conditions",e,b],["differentiate",0,2],["differentiate",1,1],["integral",1,0]],"ask":"all"}),
        j!({"where":["ode",["values",["div",1,2]],["conditions",["pin",1,["div",1,3]]],["differentiate",0,0],["integral",0,bad]],"ask":"unique"}),
        j!({"where":["ode",["values"],["conditions",["ends",1,3,["div",2,2],3]],["differentiate",0,1]],"ask":"one"}),
        j!({"where":["ode",["values",bad],["conditions",e],["differentiate",0,1]],"ask":"one"}),
        j!({"where":["ode",["values",0],["conditions",["pin",0,bad]],["differentiate",1,0]],"ask":"one"}),
        j!({"where":["ode",["values",6],["conditions",["pin",0,0],["ends",0,0,1,3]],["differentiate",32,1],["integral",1,1]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([[16, 1], [4, 1], [-1, 5]]));
    assert_eq!(bs[1]["answer"], j!([-1, 6]));
    for b in &bs[2..5] {
        assert_eq!(b["refutation"], j!(["empty"]));
    }
    assert_eq!(bs[5]["answer"], j!([0, 1]));
    let mut altered = bs[1].clone();
    altered["answer"] = j!([1, 6]);
    let c = verify::prepare(&ps[1], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    let wrong = c.code.replacen("(.jet 1 ", "(.jet 0 ", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn shapes_and_limits() -> Result<()> {
    let family = family::expand(&example("ode"))?;
    for (i, n) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&family[8 * i + 3])?["answer"], j!(n));
    }
    let mut cs = vec![j!("values")];
    cs.extend(vec![j!(0); 16]);
    cs.push(j!(1));
    let mut ks = vec![j!("conditions")];
    ks.extend(vec![j!(["pin", 0, 0]); 12]);
    let q = j!(["differentiate", 32, 1]);
    let mut full = vec![j!("ode"), j!(cs), j!(ks)];
    full.extend(vec![q.clone(); 16]);
    raw(&j!(full))?;
    assert_eq!(
        values(&j!(full))?,
        vec![Fraction::new(0.into(), 1.into()); 16]
    );
    full.push(q.clone());
    assert!(raw(&j!(full)).is_err());

    let big = 10i128.pow(30);
    let large = j!(["mul", big, ["mul", big, big]]);
    let overflow = j!(["ode", cs, ks, ["differentiate", 0, large]]);
    raw(&overflow)?;
    assert!(check_size(&overflow).is_err());
    let mut long = cs.clone();
    long.push(j!(1));
    let mut high = ks.clone();
    high[1] = j!(["ends", 0, 0, 1, 1]);
    raw(&j!(["ode", cs, ks]))?;
    for e in [
        j!(["ode", cs, ks, ["integral", 1]]),
        j!(["ode", cs, ks, ["differentiate", 33, 0]]),
        j!(["ode", cs, ks, ["differentiate", -1, 0]]),
        j!(["ode", cs, ks, ["differentiate", ["add", 1, 1], 0]]),
        j!(["ode", cs, ks, ["differentiate", 0, ["mul", large, big]]]),
        j!(["ode", cs, ["conditions"]]),
        j!(["ode", cs, ["conditions", ["pin", 0]]]),
        j!(["ode", cs, ["conditions", ["ends", 0, 0, 1]]]),
        j!(["ode", cs, ["conditions", ["other", 0, 0]]]),
        j!(["ode", ["values", "bad"], ks, q]),
        j!(["ode", ["wrong", 1], ks, q]),
        j!(["ode", cs, high, q]),
        j!(["ode", long, ks, q]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err(), "{e}");
    }
    Ok(())
}
