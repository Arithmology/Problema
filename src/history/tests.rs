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

fn run(mut n: u64, k: u64, m: u64, c: u64) -> u64 {
    for _ in 0..k {
        n = if n.is_multiple_of(2) {
            n / 2
        } else {
            (m * n + c) / 2
        };
    }
    n
}

#[test]
fn every_subwindow_agrees_with_individual_starts() -> Result<()> {
    for (m, c) in [(3, 1), (5, 3), (7, 1), (9, 5)] {
        for base in 16..24 {
            let input = j!({"map":[m,c],"line":[base,8],"window":[3,5]});
            let a = design(&input)?.answer;
            for t in 0..18 {
                let n = base + 8 * t;
                let mut costs = vec![];
                for rule in array(&a["rules"])? {
                    let val =
                        |k: &str, i: usize| rule[k][i].as_str().unwrap().parse::<u64>().unwrap();
                    let (r, s) = (val("index", 0), val("index", 1));
                    if t % s != r {
                        continue;
                    }
                    let w = val("smaller", 0) + val("smaller", 1) * (t / s);
                    let (i, j) = (nat(&rule["steps"][0])?, nat(&rule["steps"][1])?);
                    assert!(0 < w && w < n);
                    assert_eq!(run(n, i, m, c), run(w, j, m, c));
                    costs.push((i, j));
                }
                for a in 0..=3 {
                    for b in 0..=5 {
                        let brute = (0..=a).any(|i| {
                            (1..n).any(|w| (0..=b).any(|j| run(n, i, m, c) == run(w, j, m, c)))
                        });
                        assert_eq!(
                            costs.iter().any(|&(i, j)| i <= a && j <= b),
                            brute,
                            "{input} t={t} a={a} b={b}"
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn window_rejects_bad_designs() {
    for bad in [
        j!({"map":[3,1],"line":[3,2],"window":[2,1]}),
        j!({"map":[3,1],"line":[3,0],"window":[0,1]}),
        j!({"map":[4,1],"line":[3,8],"window":[1,1]}),
        j!({"map":[3,3],"line":[3,8],"window":[1,1]}),
        j!({"powers":[9,1],"window":[1,1]}),
        j!({"powers":[8,1],"window":[9,1]}),
        j!({"powers":[8,u64::MAX],"window":[2,1]}),
        j!({"powers":[8,1],"window":[2,u64::MAX]}),
        j!({"powers":[8,1],"window":[1,1],"line":[3,4]}),
        j!({"powers":[8,1],"window":[1]}),
    ] {
        assert!(design(&bad).is_err(), "{bad}");
    }
}

#[test]
fn empty_and_recursive_windows() -> Result<()> {
    let empty = certify(&j!({"map":[5,1],"line":[3,4],"window":[1,0]}), None, None)?;
    assert_eq!(empty["answer"]["rules"], j!([]));
    let input = j!({"map":[3,1],"line":[2,2],"window":[1,0]});
    let mut report = certify(&input, None, None)?;
    assert_eq!(report["answer"]["rules"][0]["smaller"], j!(["1", "1"]));
    assert!(report["provenance"]["axioms"]["Designed.recursive"].is_array());
    report["answer"]["rules"][0]["steps"] = j!([0, 0]);
    assert!(certify(&input, Some(&report), None).is_err());
    Ok(())
}

#[test]
fn tower_window_and_parameter_addresses() -> Result<()> {
    let p = example("history/powers");
    let mut report = certify(&p, None, None)?;
    let rules = array(&report["answer"]["rules"])?;
    assert_eq!(rules.len(), 11);
    assert_eq!(rules[0]["parameter"], j!(["7393", "19683"]));
    assert_eq!(rules[10]["parameter"], j!(["23661", "59049"]));
    assert_eq!(rules[10]["steps"], j!([2, 32]));
    let mut residues = Set::new();
    for r in rules {
        let start = string(&r["parameter"][0])?.parse::<usize>()?;
        let period = string(&r["parameter"][1])?.parse::<usize>()?;
        for t in (start..59049).step_by(period) {
            assert!(residues.insert(t));
        }
    }
    assert_eq!(residues.len(), 13);
    assert_eq!(report["answer"]["covered"], "13");
    assert_eq!(report["answer"]["period"], "59049");
    assert!(report["provenance"]["axioms"]["Designed.census"].is_array());
    assert!(report["provenance"]["axioms"]["Designed.extended"].is_array());
    report["answer"]["rules"][0]["parameter"][0] = j!("0");
    assert!(certify(&p, Some(&report), None).is_err());
    Ok(())
}

fn pair_u64(p: &V) -> Result<(u64, u64)> {
    Ok((string(&p[0])?.parse()?, string(&p[1])?.parse()?))
}

#[test]
fn generalized_families_match_direct_execution() -> Result<()> {
    for (m, c) in [(3u64, 1), (5, 3), (7, 1), (9, 5)] {
        for a in 0..=3 {
            for base in 16..32 {
                let input = j!({"map":[m,c],"line":[base,8],"window":[a,4],"generalize":true});
                let out = design(&input)?.answer;
                let g = &out["generalization"];
                let precision = &g["precision"];
                let radix = nat(&precision["radix"])?;
                let modulus = string(&precision["modulus"])?.parse::<u64>()?;
                assert_eq!(radix.pow(nat(&precision["digits"])? as u32), modulus);
                let test = |t| {
                    let n = base + 8 * t;
                    (0..=a).any(|i| {
                        (1..n).any(|w| (0..=4).any(|j| run(n, i, m, c) == run(w, j, m, c)))
                    })
                };
                for t in 0..8 {
                    let mut count = 0;
                    for row in array(&precision["classes"])? {
                        let (r, s) = pair_u64(row)?;
                        count += usize::from(t % s == r);
                    }
                    assert_eq!(count, usize::from(test(t)), "{input} t={t}");
                }
                if modulus > 1 {
                    let (u, v) = pair_u64(&precision["twins"])?;
                    assert_eq!(v - u, modulus / radix);
                    assert!(test(u) && !test(v));
                } else {
                    assert!(!has(precision, "twins"));
                }
                let extensions = array(&g["extensions"])?;
                assert_eq!(extensions.len(), array(&out["rules"])?.len());
                for (e, l) in extensions.iter().zip(array(&out["rules"])?) {
                    let (x, s) = pair_u64(&e["source"])?;
                    let (y, t) = pair_u64(&e["smaller"])?;
                    let (r, d) = pair_u64(&e["embed"])?;
                    let (u, p) = pair_u64(&l["index"])?;
                    let (w, h) = pair_u64(&l["smaller"])?;
                    let i = nat(&l["steps"][0])?;
                    let j = nat(&l["steps"][1])?;
                    assert_eq!(
                        (x + s * r, s * d, y + t * r, t * d),
                        (base + 8 * u, 8 * p, w, h)
                    );
                    assert_eq!((s >> i).gcd(&(t >> j)), 1);
                    for k in 0..5 {
                        let n = x + s * k;
                        let z = y + t * k;
                        assert!(0 < z && z < n);
                        assert_eq!(run(n, i, m, c), run(z, j, m, c));
                    }
                    if has(e, "ordinary") {
                        assert_eq!((m, c), (3, 1));
                        let (r, d) = pair_u64(&e["ordinary"])?;
                        for k in 0..8 {
                            let n = r + d * k;
                            if n > 1 {
                                assert!((0..=2).any(|i| (1..n).any(|w| (0..=j).any(|l| run(
                                    n, i, m, c
                                ) == run(
                                    w, l, m, c
                                )))));
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn generated_generalizations_replay_and_reject_edits() -> Result<()> {
    let p = example("history/generalize");
    let report = certify(&p, None, None)?;
    let cert = &report["provenance"]["axioms"];
    for name in [
        "precision",
        "broader",
        "generalized",
        "reindex",
        "transport",
    ] {
        assert!(cert[format!("Designed.{name}")].is_array());
    }
    for key in ["repeat", "ordinary", "source", "embed", "smaller"] {
        let mut bad = report.clone();
        bad["answer"]["generalization"]["extensions"][0][key] = j!(false);
        assert!(certify(&p, Some(&bad), None).is_err());
    }
    let mut bad = report;
    bad["answer"]["generalization"]["precision"]["digits"] = j!(1);
    assert!(certify(&p, Some(&bad), None).is_err());
    for x in [j!(false), j!(null), j!("true"), j!(1)] {
        let mut malformed = p.clone();
        malformed["generalize"] = x;
        assert!(design(&malformed).is_err());
    }
    Ok(())
}

#[test]
fn constant_and_long_generalizations() -> Result<()> {
    let empty = j!({"map":[5,1],"line":[3,4],"window":[1,0],"generalize":true});
    let report = certify(&empty, None, None)?;
    assert_eq!(report["answer"]["generalization"]["precision"]["digits"], 0);
    let p = example("history/threshold");
    let out = design(&p)?.answer;
    let g = &out["generalization"];
    assert_eq!(g["precision"]["digits"], 9);
    assert_eq!(g["precision"]["twins"], j!(["9615", "16176"]));
    assert_eq!(
        g["extensions"][0]["ordinary"],
        j!(["20263680917474073", "50031545098999707"])
    );
    assert_eq!(g["extensions"][0]["repeat"]["right"], "36028797018963968");
    Ok(())
}
