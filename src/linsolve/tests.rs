use super::*;
use crate::tests::{certify, example, reject_lean};

#[test]
fn all_two_by_two_systems() -> Result<()> {
    // Cramer's rule, augmented minors and direct line equations give
    // an independent oracle for all 729 choices, including the zero map.
    let fraction = |a: i32, b: i32| Fraction::new(a.into(), b.into());
    let integer = |a| fraction(a, 1);
    for code in 0..729 {
        let [a, b, c, d, u, v] = [1, 3, 9, 27, 81, 243].map(|p| code / p % 3 - 1);
        let e = j!([
            "linsolve",
            2,
            [
                "equations",
                ["equation", u, ["div", a, 2], ["div", b, 2]],
                ["equation", v, ["div", c, 2], ["div", d, 2]]
            ],
            ["rank"],
            ["nullity"],
            ["consistent"],
            ["determined"],
            ["isfree", 0],
            ["isfree", 1],
            ["solution", 0],
            ["solution", 1],
            ["particular", 0],
            ["particular", 1],
            ["kernel", 0, 0],
            ["kernel", 0, 1],
            ["kernel", 1, 0],
            ["kernel", 1, 1],
            ["specified", 0, ["values", 3, -1]],
            ["specified", 1, ["values", 3, -1]]
        ]);
        let (det, dx, dy) = (a * d - b * c, 2 * (d * u - b * v), 2 * (a * v - c * u));
        let free_x = a == 0 && c == 0;
        let rank = if det != 0 {
            2
        } else if free_x && b == 0 && d == 0 {
            0
        } else {
            1
        };
        let free_y = rank == 0 || (rank == 1 && !free_x);
        let ok = match rank {
            0 => u == 0 && v == 0,
            1 => dx == 0 && dy == 0,
            _ => true,
        };
        let (l, r, s) = if (a, b) != (0, 0) {
            (a, b, 2 * u)
        } else {
            (c, d, 2 * v)
        };
        let solve = |x, y| {
            if !ok {
                (None, None)
            } else if rank == 2 {
                (fraction(dx, det), fraction(dy, det))
            } else if rank == 0 {
                (integer(x), integer(y))
            } else if free_x {
                (integer(x), fraction(s, r))
            } else {
                (fraction(s - r * y, l), integer(y))
            }
        };
        let (x, y) = solve(0, 0);
        let (p, q) = solve(3, -1);
        let k = if rank == 0 {
            integer(0)
        } else {
            fraction(-r, l)
        };
        let expected = vec![
            integer(rank),
            integer(2 - rank),
            integer(ok.into()),
            integer((rank == 2).into()),
            integer(free_x.into()),
            integer(free_y.into()),
            fraction(dx, det),
            fraction(dy, det),
            x,
            y,
            free_x.then(|| scalar(1)),
            free_x.then(|| scalar(0)),
            if free_y { k } else { None },
            free_y.then(|| scalar(1)),
            p,
            q,
        ];
        assert_eq!(values(&e)?, expected, "{e}");
    }
    Ok(())
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let grid = family::expand(&example("linsolve"))?;
    let bad = j!(["div", 1, 0]);
    let e = j!([
        "linsolve",
        3,
        [
            "equations",
            ["equation", 4, 0, 2, 1],
            ["equation", 8, 0, 4, 2]
        ],
        ["rank"],
        ["nullity"],
        ["consistent"],
        ["determined"],
        ["isfree", 0],
        ["solution", 1],
        ["particular", 1],
        ["kernel", 1, 0],
        ["kernel", 2, 1],
        ["specified", 1, ["values", 0, 7, 5]],
        ["specified", 2, ["values", 0, 7, bad]]
    ]);
    let ps = vec![
        grid[0].clone(),
        grid[9].clone(),
        grid[18].clone(),
        grid[23].clone(),
        j!({"where":e,"ask":"all"}),
        j!({"where":["linsolve",2,["equations",["equation",0,bad,0]],["rank"]],"ask":"count"}),
        j!({"where":["linsolve",0,["equations",["equation",0]],["consistent"],["determined"]],"ask":"unique"}),
        j!({"where":["linsolve",2,["equations"],["nullity"],["kernel",0,1]],"ask":"all"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["refutation"], j!(["empty"]));
    assert_eq!(bs[1]["answer"], j!([1, 1]));
    assert_eq!(bs[2]["answer"], j!([[3, 2], [1, 2]]));
    assert_eq!(bs[3]["refutation"], j!(["counterexample", [3, 2]]));
    assert_eq!(bs[4]["answer"], j!([[0, 1], [1, 1], [2, 1], [-1, 2]]));
    assert_eq!(bs[5]["answer"], 0);
    assert_eq!(bs[6]["answer"], j!([1, 1]));
    assert_eq!(bs[7]["answer"], j!([[2, 1], [0, 1]]));
    let mut forged = bs[2].clone();
    forged["answer"] = j!([[1, 1], [1, 2]]);
    let c = verify::prepare(&ps[2], forged, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[2], bs[2].clone(), Judgment::Fidelity, 0)?;
    let wrong = c.code.replacen(".solution 0", ".solution 1", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn invalid_inputs_and_resource_limits() -> Result<()> {
    for bad in [
        j!(["linsolve", -1, ["equations"]]),
        j!(["linsolve", 13, ["equations"]]),
        j!(["linsolve", param(0), ["equations"]]),
        j!([
            "linsolve",
            1,
            ["equations", ["equation", 0, 1], ["equation", 2]]
        ]),
        j!(["linsolve", 1, ["equations", ["equation", 0, "bad"]]]),
        j!(["linsolve", 1, ["equations", ["values", 0, 1]]]),
        j!(["linsolve", 1, ["equations"], ["rank", 0]]),
        j!(["linsolve", 1, ["equations"], ["isfree", param(0)]]),
        j!(["linsolve", 1, ["equations"], ["particular", -1]]),
        j!(["linsolve", 1, ["equations"], ["solution", 1]]),
        j!(["linsolve", 0, ["equations"], ["kernel", 0, 0]]),
        j!(["linsolve", 1, ["equations"], ["kernel", 0, 1]]),
        j!([
            "linsolve",
            1,
            ["equations"],
            ["specified", 0, ["values", 1, 2]]
        ]),
        j!([
            "linsolve",
            1,
            ["equations"],
            ["specified", 0, ["equation", 1]]
        ]),
    ] {
        assert!(raw(&bad).is_err(), "{bad}");
    }
    let mut e = j!(["linsolve", 12, ["equations"]]);
    let row = j!(["equation", 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
    e[2].as_array_mut().unwrap().extend(vec![row.clone(); 16]);
    raw(&e)?;
    e[2].as_array_mut().unwrap().push(row);
    assert!(raw(&e).is_err());
    e[2].as_array_mut().unwrap().pop();
    let spec = j!([
        "specified",
        0,
        ["values", 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    ]);
    e.as_array_mut().unwrap().extend(vec![spec.clone(); 4]);
    raw(&e)?;
    e.as_array_mut().unwrap().push(spec);
    assert!(raw(&e).is_err());
    let mut e = j!(["linsolve", 0, ["equations"]]);
    e.as_array_mut().unwrap().extend(vec![j!(["rank"]); 64]);
    raw(&e)?;
    e.as_array_mut().unwrap().push(j!(["rank"]));
    assert!(raw(&e).is_err());
    let mut large = j!(10i128.pow(30));
    for _ in 0..6 {
        large = j!(["mul", large, large])
    }
    let e = j!([
        "linsolve",
        1,
        ["equations", ["equation", large, ["div", 1, large[1]]]],
        ["solution", 0]
    ]);
    raw(&e)?;
    assert!(check_size(&e).is_err());
    Ok(())
}
