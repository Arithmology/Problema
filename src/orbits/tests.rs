use super::*;

fn num(v: &V) -> u64 {
    v.as_str().unwrap().parse().unwrap()
}

#[test]
fn small_families_match_first_drops() {
    for d in 0..=6 {
        for a in 2u64..(2 + (1 << d)) {
            let open = (0..1 << d).all(|t| {
                let n = a + (t << d);
                let mut x = n;
                (0..d).all(|_| {
                    x = if x % 2 == 0 {
                        x / 2
                    } else {
                        (3 * x).div_ceil(2)
                    };
                    x >= n
                })
            });
            for k in 0..=4 {
                for b in 0..3 {
                    let p = propose(&j!({"base":a,"bits":d,"modulus":3,"residue":b,"odd_steps":k}));
                    assert_eq!(p.is_ok(), open);
                    if !open {
                        continue;
                    }
                    let v = p.unwrap().answer;
                    for t in [0, 1, 7] {
                        let n = num(&v["start"]) + num(&v["stride"]) * t;
                        assert_eq!(n % 3, b);
                        assert_eq!(n % (1 << d), a % (1 << d));
                        let mut x = n;
                        let mut ordinary = 0;
                        let mut jump = 0;
                        while x >= n {
                            if jump >= d && jump < d + k {
                                assert_eq!(x % 2, 1);
                            }
                            if x % 2 == 1 {
                                ordinary += 1;
                                x = 3 * x + 1;
                            }
                            x /= 2;
                            ordinary += 1;
                            jump += 1;
                            assert!(jump <= 2 * (d + k) + 1);
                        }
                        assert_eq!(v["ordinary_first"], ordinary);
                        assert_eq!(v["accelerated_first"], jump);
                        assert_eq!(x, num(&v["endpoint"]) + num(&v["gain"]) * t);
                    }
                }
            }
        }
    }
}

#[test]
fn ranks_predict_exact_copies() {
    for (m, c) in [(1u64, 1u64), (3, 1), (3, 5), (5, 1), (7, 3)] {
        for code in 2u32..64 {
            let w = format!("{code:b}")[1..].replace('0', "E").replace('1', "O");
            for n in 1u64..=24 {
                let v = propose(&j!({"mul":m,"add":c,"word":w,"at":n.to_string()}))
                    .unwrap()
                    .answer;
                let mut x = n;
                let mut count = 0;
                loop {
                    let start = x;
                    let hit = w.bytes().all(|o| {
                        if (x % 2 == 1) != (o == b'O') {
                            return false;
                        }
                        x = if x % 2 == 0 { x / 2 } else { (m * x + c) / 2 };
                        true
                    });
                    if !hit {
                        assert_eq!(v["max_copies"], count);
                        break;
                    }
                    if x == start {
                        assert_eq!(v["max_copies"], "infinite");
                        assert_eq!(v["repeats_forever"], j!([n.to_string()]));
                        break;
                    }
                    count += 1;
                    assert!(count < 32);
                }
            }
        }
    }
}

#[test]
fn every_two_control_graph_agrees_with_simple_cycles_and_price_enumeration() {
    // Each ordered pair is absent or has net change -1, 0 or +1.
    for code in 0..256 {
        let step = |i: usize| (code >> (2 * i)) & 3;
        let mut es = vec![];
        for i in 0..4 {
            if step(i) > 0 {
                es.push([i / 2, i % 2, 1, step(i) - 1]);
            }
        }
        let v = propose(&j!({"states":2,"start":0,"edges":es}))
            .unwrap()
            .answer;
        let second = step(1) > 0;
        let infinite =
            step(0) >= 2 || second && (step(3) >= 2 || (step(2) > 0 && step(2) + step(1) >= 4));
        assert_eq!(v["outcome"] == "infinite", infinite);
        if infinite {
            let mut x = v["reserve"].as_u64().unwrap();
            let mut i = 0;
            for part in ["stem", "loop", "loop"] {
                for e in v[part].as_array().unwrap() {
                    assert_eq!(e[0], i);
                    i = e[1].as_u64().unwrap();
                    x = x.checked_sub(e[2].as_u64().unwrap()).unwrap() + e[3].as_u64().unwrap();
                }
                assert_eq!(v["entry"][0], i);
                assert!(x >= v["entry"][1].as_u64().unwrap());
            }
        } else {
            let w = if second { 2 } else { 1 };
            let mut best = [usize::MAX; 2];
            for a in 0..=6 {
                for b in 0..=6 {
                    let t = [a, b];
                    if es
                        .iter()
                        .all(|&[i, j, c, g]| (i == 1 && !second) || w * g + t[j] < w * c + t[i])
                    {
                        best = [best[0].min(a), best[1].min(b)];
                    }
                }
            }
            assert_eq!(v["offsets"], j!(best));
        }
    }
}

#[test]
fn invalid_requests_are_not_proofs() {
    for q in [
        j!({"states":0,"start":0,"edges":[]}),
        j!({"states":2,"start":0,"edges":[[0,2,1,1]]}),
        j!({"states":2,"start":0,"edges":[[0,1,0,4294967296u64]]}),
        j!({"mul":2,"add":1,"word":"O"}),
        j!({"mul":3,"add":1,"word":""}),
        j!({"mul":3,"add":1,"word":"O\nend"}),
        j!({"mul":3,"add":1,"word":"E","at":"01"}),
        j!({"mul":3,"add":1,"seed":0,"budget":1}),
        j!({"mul":3,"add":1,"seed":1,"budget":129}),
        j!({"bits":64,"base":2,"residue":0,"modulus":1,"odd_steps":1}),
        j!({"bits":3,"base":3,"residue":0,"modulus":2,"odd_steps":1}),
        j!({"bits":0,"base":2,"residue":0,"modulus":1,"odd_steps":4097}),
    ] {
        assert!(propose(&q).is_err(), "{q}");
    }
}
