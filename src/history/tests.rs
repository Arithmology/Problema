use super::*;
use crate::tests::example;

#[test]
fn all_short_routes_match_execution() -> Result<()> {
    for d in 1..=8 {
        for start in 0..1u64 << d {
            let mut n = start;
            let mut w = String::new();
            for _ in 0..d {
                if n % 2 == 1 {
                    w.push('O');
                    n = 3 * n + 1;
                } else {
                    w.push('E');
                }
                n /= 2;
            }
            let a = design(&j!({"stages":[["collatz",w]]}))?.answer;
            assert_eq!(a["residue"], start.to_string());
            assert_eq!(a["period"], (1u64 << d).to_string());
        }
    }
    Ok(())
}

#[test]
fn composed_inverses_match_forward_values() -> Result<()> {
    for i in 0..256u32 {
        let n = BigUint::from(9u32).pow(2 + 3 * i);
        let x = (((n - 1u32) >> 3usize) * 7u32 + 5u32).to_u32_digits()[0];
        let bits: String = (0..8)
            .map(|k| if x & (1 << k) == 0 { '0' } else { '1' })
            .collect();
        let a = design(&j!({"stages":[["tower",2,3],["affine",7,5],["bits",bits]]}))?.answer;
        assert_eq!(a["residue"], i.to_string());
    }
    Ok(())
}

#[test]
fn small_completions_agree_with_direct_orbits() -> Result<()> {
    for w in ["O", "EOE", "OO", "OEE"] {
        for b in 0..3 {
            for target in 1u64..=12 {
                let p = j!({"word":w,"power":1,"residue":b,"target":target});
                let a = design(&p)?.answer;
                let parse = |k: &str| a[k].as_str().unwrap().parse::<u64>().unwrap();
                let mut z = target;
                for _ in 0..a["target_steps"].as_u64().unwrap() {
                    z = if z % 2 == 0 {
                        z / 2
                    } else {
                        (3 * z).div_ceil(2)
                    };
                }
                assert_eq!(parse("join"), z);
                let r = a["gain_power"].as_u64().unwrap();
                let mut last = 0;
                for t in 0..2 {
                    let e = parse("exponent") + parse("period") * t;
                    let delta = (z << e) - parse("endpoint");
                    let mut n = parse("base") + ((3 * (delta / 3u64.pow(r as u32))) << w.len());
                    assert!(n > last);
                    last = n;
                    assert_eq!(n % 3, b);
                    for c in w.bytes() {
                        assert_eq!(n % 2 == 1, c == b'O');
                        n = if c == b'O' {
                            (3 * n).div_ceil(2)
                        } else {
                            n / 2
                        };
                    }
                    assert_eq!(n, z << e);
                }
            }
        }
    }
    Ok(())
}

#[test]
fn recursive_requests_and_nonunit_targets() -> Result<()> {
    let a = certify(&example("history/mixed"), None, None)?;
    assert_eq!(a["answer"]["observations"], 24);
    let b = certify(&example("history/transfer"), None, None)?;
    assert_eq!(b["answer"]["join"], "41");
    assert_eq!(b["answer"]["target_steps"], 2);
    assert!(
        b["provenance"]["axioms"]
            .get("Designed.converges")
            .is_none()
    );
    Ok(())
}

#[test]
fn reject_invalid_histories() {
    for stages in [
        j!([]),
        j!([["tower", 2, 1]]),
        j!([["affine", 0, 1], ["bits", "1"]]),
        j!([["tower", 2, 2], ["bits", "0"]]),
        j!([["bits", "10O"]]),
        j!([["collatz", "OOE1"]]),
        j!([["bits", ""]]),
        j!([["bits", "1", 2]]),
        j!([["repeat", 0, [["bits", "0"]]]]),
        j!([["repeat", u64::MAX, [["bits", "0"]]]]),
        j!([
            ["repeat", 64, [["repeat", 64, [["bits", "0"]]]]],
            ["bits", "0"]
        ]),
    ] {
        assert!(design(&j!({"stages":stages})).is_err());
    }
    for (field, val) in [
        ("word", j!("EEE")),
        ("power", j!(41)),
        ("residue", j!(19683)),
        ("target", j!(0)),
        ("extra", j!(1)),
    ] {
        let mut p = example("history/complete");
        p[field] = val;
        assert!(design(&p).is_err());
    }
}
