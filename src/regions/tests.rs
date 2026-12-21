use super::*;
use crate::tests::{certify, example, reject_lean};

#[test]
fn signed_boxes_against_lexicographic_enumeration() {
    // All triples of axis widths up to three, including reversed axes.
    let a = [-1, 0, -2].map(Z::from);
    for code in 0..64 {
        let [u, v, w] = [1, 4, 16].map(|k| code / k % 4);
        let b = [u - 2, v - 1, w - 3].map(Z::from);
        for lo in -4..=2 {
            for hi in lo - 1..=3 {
                let (l, h) = (Z::from(lo), Z::from(hi));
                let mut points = vec![];
                for x in -1..=u - 2 {
                    for y in 0..=v - 1 {
                        for z in -2..=w - 3 {
                            if (lo..=hi).contains(&(x + y + z)) {
                                points.push([x, y, z]);
                            }
                        }
                    }
                }
                assert_eq!(count(&a, &b, &l, &h), Z::from(points.len()));
                assert_eq!(unrank(&a, &b, &l, &h, points.len().into(), 0), None);
                for (rank, x) in points.iter().enumerate() {
                    let xs = x.map(Z::from);
                    assert_eq!(position(&a, &b, &l, &h, &xs), Some(rank.into()));
                    for (axis, value) in xs.into_iter().enumerate() {
                        assert_eq!(unrank(&a, &b, &l, &h, rank.into(), axis), Some(value));
                    }
                }
                for mask in 0..8 {
                    let m = [1, 2, 4].map(|k| mask & k != 0);
                    let sums = points
                        .iter()
                        .map(|p| (0..3).filter(|&j| m[j]).map(|j| p[j]).sum::<i32>());
                    assert_eq!(
                        optimum(&a, &b, &l, &h, &m, false),
                        sums.clone().min().map(Z::from)
                    );
                    assert_eq!(optimum(&a, &b, &l, &h, &m, true), sums.max().map(Z::from));
                }
            }
        }
    }
}

#[test]
fn certificates_and_fidelity() -> Result<()> {
    let grid = family::expand(&example("regions"))?;
    let n = 10i128.pow(30);
    let p = vec![
        grid[3].clone(),
        grid[11].clone(),
        grid[19].clone(),
        j!({"where":["regions",["lowers",0,0],["uppers",10,10],0,10,["population"]],"ask":"unique"}),
        j!({"where":["regions",["lowers",0,0],["uppers",10,10],0,10,["unrank",65,0],["unrank",65,1],["position",10,0],["unrank",66,1]],"ask":"all"}),
        j!({"where":["regions",["lowers",-1,0],["uppers",2,3],0,1,["least",1,0],["greatest",0,1],["position",0,2],["position",-1,["div",1,2]],["unrank",-1,1]],"ask":"all"}),
        j!({"where":["regions",["lowers",0,0],["uppers",["div",1,0],2],0,1,["population"]],"ask":"unique"}),
        j!({"where":["regions",["lowers",0,0],["uppers",1,2],0,["div",1,2],["population"]],"ask":"unique"}),
        j!({"where":["regions",["lowers",0,0],["uppers",-1,3],0,3,["population"],["greatest",1,1]],"ask":"unique"}),
        j!({"where":["regions",["lowers",0,0,0,0],["uppers",n,n,n,n],n,["mul",2,n],["population"]],"ask":"unique"}),
        j!({"where":["regions",["lowers",0,0],["uppers",1000000,1000000],1000000,1000000,["unrank",234567,1]],"ask":"unique"}),
    ];
    let r = certify(p.clone())?;
    for (i, c) in [0, 1, 3].iter().enumerate() {
        assert_eq!(r[i]["answer"], j!(c));
    }
    assert_eq!(r[3]["answer"], j!([66, 1]));
    assert_eq!(r[4]["answer"], j!([[10, 1], [0, 1], [65, 1]]));
    assert_eq!(r[5]["answer"], j!([[-1, 1], [2, 1]]));
    for i in [6, 7] {
        assert_eq!(r[i]["refutation"], j!(["empty"]));
    }
    assert_eq!(r[8]["answer"], j!([0, 1]));
    let t = Z::from(n);
    let expected = (1..=4).map(|i| &t * 2 + i).product::<Z>() / 24
        - 5 * (0..4).map(|i| &t + i).product::<Z>() / 24;
    assert_eq!(r[9]["answer"], j!([value(expected), 1]));
    assert_eq!(r[10]["answer"], j!([765433, 1]));
    let mut altered = r[3].clone();
    altered["answer"] = j!([65, 1]);
    let c = verify::prepare(&p[3], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&p[5], r[5].clone(), Judgment::Fidelity, 0)?;
    let wrong = c.code.replacen(
        "IntegerRegion.Query.extremum false",
        "IntegerRegion.Query.extremum true",
        1,
    );
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn invalid_shapes_and_budgets() -> Result<()> {
    for q in [
        j!(["population", 1]),
        j!(["position", 1]),
        j!(["position", 1, 2, 3]),
        j!(["position", "unsafe", 0]),
        j!(["least", 0]),
        j!(["greatest", 1, 2]),
        j!(["least", 1, param(0)]),
        j!(["unrank", 0, 2]),
        j!(["unrank", 1, -1]),
        j!(["unrank", 2, param(0)]),
        j!(["unrank", ["mod", 2, 0], 0]),
        j!(["bad"]),
    ] {
        assert!(
            raw(&j!([
                "regions",
                ["lowers", 0, 0],
                ["uppers", 1, 1],
                0,
                1,
                q
            ]))
            .is_err()
        );
    }
    for e in [
        j!(["regions", ["lowers", 0], ["uppers", 1], 0, 1]),
        j!(["regions", ["lowers", 0, 0], ["uppers", 1], 0, 1]),
        j!([
            "regions",
            ["lowers", 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ["uppers", 1, 1, 1, 1, 1, 1, 1, 1, 1],
            0,
            1
        ]),
        j!(["regions", ["lowers", 0, 0], ["uppers", 2, 3], 0]),
        j!([
            "regions",
            ["lowers", 0, 0],
            ["uppers", 1, 1],
            0,
            10i128.pow(30) + 1
        ]),
        j!([
            "regions",
            ["lowers", 0, 0, 0, 0, 0, 0],
            ["uppers", param(0), 1, 1, 1, 1, 1],
            0,
            1,
            ["unrank", 0, 0]
        ]),
    ] {
        assert!(raw(&e).is_err());
    }
    let mut e = j!(["regions", ["lowers", 0, 0], ["uppers", 1, 1], 0, 1]);
    e.as_array_mut()
        .unwrap()
        .extend(vec![j!(["population"]); 32]);
    raw(&e)?;
    e.as_array_mut().unwrap().push(j!(["population"]));
    assert!(raw(&e).is_err());
    let mut wide = j!([
        "regions",
        ["lowers", 0, 0, 0, 0, 0, 0, 0, 0],
        ["uppers", 1, 1, 1, 1, 1, 1, 1, 1],
        0,
        8
    ]);
    wide.as_array_mut()
        .unwrap()
        .extend(vec![j!(["population"]); 16]);
    raw(&wide)?;
    wide.as_array_mut().unwrap().push(j!(["population"]));
    assert!(raw(&wide).is_err());
    Ok(())
}
