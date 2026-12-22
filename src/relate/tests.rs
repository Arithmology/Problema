use super::*;
use crate::tests::example;

#[test]
fn all_axis_shapes() {
    for width in 2..=limits::BATCH {
        for tail in 1..=limits::BATCH / width {
            let keys: Vec<_> = (0..limits::BATCH / (width * tail))
                .flat_map(|group| {
                    (0..width).flat_map(move |pos| (0..tail).map(move |end| (group, pos, end)))
                })
                .collect();
            for (i, &(x, y, z)) in keys.iter().enumerate() {
                for (j, &(a, b, c)) in keys.iter().enumerate() {
                    assert_eq!(limits::peers(i, j, width, tail), x == a && y < b && z == c);
                }
            }
        }
    }
}

#[test]
fn controlled_outcomes() -> Result<()> {
    let mut p = example("relate/count");
    p["family"]["parameters"] = j!({"z":[0,1],"n":[4,-1,1]});
    p["family"]["where"] = j!(["and", ["le", 0, "$n"], ["le", "$z", 0]]);
    for (outcome, edges) in [
        ("increase", j!([[1, 2], [4, 5]])),
        ("decrease", j!([[0, 1], [3, 4]])),
        ("same", j!([[0, 2], [3, 5]])),
        ("different", j!([[0, 1], [1, 2], [3, 4], [4, 5]])),
        ("any", j!([[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]])),
    ] {
        p["outcome"] = j!(outcome);
        let a = design(&p)?.answer;
        assert_eq!(a["pairs"], edges);
        assert_eq!(a["transfer"], j!([[0, 2], [3, 5]]));
        assert_eq!(a["boundaries"], j!([[0, 1], [1, 2], [3, 4], [4, 5]]));
    }
    let a = certify(&p, None, None)?;
    assert_eq!(
        a["answer"]["values"],
        j!(["infinite", 0, "infinite", "infinite", 0, "infinite"])
    );
    p["family"] = example("family");
    p["family"]["parameters"]["n"] = j!([-1, 0]);
    p["observe"] = j!("coverage");
    let a = certify(&p, None, None)?;
    let edges: Vec<_> = (0..8).map(|i| (i, i + 8)).collect();
    assert_eq!(a["answer"]["boundaries"], j!(edges));
    Ok(())
}

#[test]
fn invalid_designs() {
    for (path, value) in [
        ("/vary", j!("missing")),
        ("/pairs", j!("all ")),
        ("/observe", j!("answer")),
        ("/outcome", j!("any\n#check True")),
        ("/family/parameters/n", j!([0, 0])),
        ("/family/parameters/n", j!([1])),
        ("/family/questions", j!([])),
        ("/family/parameters/n", j!((0..33).collect::<Vec<_>>())),
        ("/family/questions/0/ask", j!("unique")),
        ("/family/parameters", j!({"n":[1,2],"x":[]})),
        ("/family/parameters", j!({"n":[1,2],"x":[0]})),
    ] {
        let mut p = example("relate/count");
        *p.pointer_mut(path).unwrap() = value;
        assert!(design(&p).is_err(), "{p}");
    }
    for (key, n) in [("gap", -1), ("gap", 4097), ("shared", 4097)] {
        let mut p = example("relate/transfer");
        p[key] = j!(n);
        assert!(design(&p).is_err());
    }
}

fn num(v: &V) -> u128 {
    v.as_str().unwrap().parse().unwrap()
}

#[test]
fn compare_orbits() -> Result<()> {
    for (base, bits) in [(2, 0), (3, 2), (7, 3), (27, 5)] {
        for residue in 0..5 {
            for gap in [0, 1, 7, 16] {
                let p = j!({"collatz":{"base":base,"bits":bits,"modulus":5,"residue":residue},"shared":gap,"gap":gap});
                let a = design(&p)?.answer;
                let b = &a["parent"];
                let depth = b["shared"].as_u64().unwrap();
                assert!(depth >= gap + bits);
                assert!(a["late"]["accelerated_first"].as_u64().unwrap() > depth + 1 + gap);
                for t in [0u128, 1, 7] {
                    let n = num(&b["start"]) + num(&b["stride"]) * t;
                    let w = num(&b["prior"]) + num(&b["prior_stride"]) * t;
                    let mut x = n;
                    assert_eq!(n % 5, residue);
                    assert_eq!(n % (1 << bits), base % (1 << bits));
                    for _ in 0..depth {
                        x = if x.is_multiple_of(2) {
                            x / 2
                        } else {
                            (3 * x).div_ceil(2)
                        };
                        assert!(x >= n);
                    }
                    assert!(0 < w && w < n && 3 * w + 1 == 2 * x);
                    assert_eq!(
                        x.is_multiple_of(2),
                        t % 2 == u128::from(b["drop_next_index_parity"].as_u64().unwrap())
                    );
                    for side in [&a["early"], &a["late"]] {
                        let n = num(&side["start"]) + num(&side["stride"]) * t;
                        let idx = num(&side["index"]) + num(&side["step"]) * t;
                        assert_eq!(n, num(&b["start"]) + num(&b["stride"]) * idx);
                        let mut x = n;
                        let time = side["accelerated_first"].as_u64().unwrap();
                        let mut ordinary = time;
                        for _ in 0..time {
                            assert!(x >= n);
                            if x % 2 == 1 {
                                ordinary += 1;
                                x = 3 * x + 1;
                            }
                            x /= 2;
                        }
                        assert!(x < n);
                        assert_eq!(x, num(&side["endpoint"]) + num(&side["gain"]) * t);
                        assert_eq!(side["ordinary_first"], ordinary);
                    }
                }
            }
        }
    }
    Ok(())
}
