use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

// Compare against explicit 1/2 by 1/3 by 1/5 bricks. Count all six
// neighbors of every brick, including both ends of a run.
#[test]
fn brick_oracle() -> Result<()> {
    let bricks = |x, y, z, w| {
        let mut cells = Set::new();
        for i in x..x + w {
            for j in y..y + 2 {
                for k in z..z + 2 {
                    cells.insert([i, j, k]);
                }
            }
        }
        cells
    };
    let block = |x: i32, y: i32, z: i32, w: i32| {
        j!([
            "box",
            ["div", x, 2],
            ["div", y, 3],
            ["div", z, 5],
            ["div", x + w, 2],
            ["div", y + 2, 3],
            ["div", z + 2, 5]
        ])
    };
    let a: Set<[i32; 3]> = bricks(0, 0, 0, 3);
    for x in -2..=3 {
        for y in -2..=2 {
            for z in -2..=2 {
                let b = bricks(x, y, z, 2);
                for tag in ["union", "intersection", "difference"] {
                    let cells: Set<_> = match tag {
                        "union" => a.union(&b).copied().collect(),
                        "intersection" => a.intersection(&b).copied().collect(),
                        _ => a.difference(&b).copied().collect(),
                    };
                    let mut area = 0;
                    for p in &cells {
                        for (axis, w) in [2, 3, 5].into_iter().enumerate() {
                            for step in [-1, 1] {
                                let mut q = *p;
                                q[axis] += step;
                                if !cells.contains(&q) {
                                    area += w;
                                }
                            }
                        }
                    }
                    let shape = j!([tag, block(0, 0, 0, 3), block(x, y, z, 2)]);
                    let e = j!([
                        "solids",
                        ["volume", shape],
                        ["surface", shape],
                        ["contains", shape, 0, 0, 0]
                    ]);
                    assert_eq!(
                        values(&e)?,
                        vec![
                            Fraction::new(cells.len().into(), 30.into()),
                            Fraction::new(area.into(), 30.into()),
                            Fraction::new(i32::from(cells.contains(&[0, 0, 0])).into(), 1.into())
                        ],
                        "{e}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let a = j!(["box", 0, 0, 0, 2, 2, 2]);
    let b = j!(["box", 2, 0, 0, 3, 1, 1]);
    let join = j!(["union", a, b]);
    let half = j!(["intersection", join, ["box", 0, 0, 0, 3, 1, ["div", 1, 2]]]);
    let cavity = j!(["difference", ["box", -1, -1, -1, 3, 3, 3], a]);
    let invalid = j!(["box", 0, 0, 0, ["div", 1, 0], 1, 1]);
    let ps = vec![
        j!({"where":["solids",["surface",join]],"ask":"unique"}),
        j!({"where":["solids",["volume",half],["surface",half]],"ask":"all"}),
        j!({"where":["solids",["volume",cavity],["surface",cavity]],"ask":"all"}),
        j!({"where":["solids",["contains",join,2,0,0],["contains",join,2,1,0],["surface",invalid]],"ask":"all"}),
        j!({"where":["solids",["volume",["union",a,invalid]],["contains",b,["div",1,0],0,0]],"ask":"unique"}),
        j!({"where":["solids",["surface",["difference",a,a]],["surface",["box",2,1,1,-1,2,2]]],"ask":"unique"}),
        j!({"where":["solids",["surface",["union",a,a]]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([28, 1]));
    assert_eq!(bs[1]["answer"], j!([[3, 2], [10, 1]]));
    assert_eq!(bs[2]["answer"], j!([[56, 1], [120, 1]]));
    assert_eq!(bs[3]["answer"], j!([[1, 1], [0, 1]]));
    assert_eq!(bs[4]["refutation"], j!(["empty"]));
    assert_eq!(bs[5]["answer"], j!([0, 1]));
    assert_eq!(bs[6]["answer"], j!([24, 1]));
    let mut altered = bs[0].clone();
    altered["answer"] = j!([30, 1]);
    let c = verify::prepare(&ps[0], altered, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    let wrong = c
        .code
        .replacen("Solid.combine .union", "Solid.combine .intersection", 1);
    assert_ne!(wrong, c.code);
    reject_lean(&wrong, &c.targets);
    Ok(())
}

#[test]
fn syntax_and_limits() -> Result<()> {
    let rows = family::expand(&example("solids"))?;
    for (i, c) in [0, 1, 2].into_iter().enumerate() {
        assert_eq!(propose(&rows[8 * i + 3])?["answer"], j!(c));
    }
    let b = j!(["box", 0, 0, 0, 1, 1, 1]);
    let repeated = |op: &str, n: usize| (1..n).fold(b.clone(), |s, _| j!([op, s, b]));
    let dense = repeated("union", 4);
    let deep = repeated("intersection", 8);
    raw(&j!([
        "solids",
        ["volume", deep],
        ["volume", repeated("union", 7)]
    ]))?;
    for q in [
        j!(["volume"]),
        j!(["volume", b, b]),
        j!(["contains", b, 0, 0]),
        j!(["surface", ["box", 0, 0, 1, 1]]),
        j!(["surface", ["box", 0, 0, 0, 1, 1, "bad"]]),
        j!(["surface", ["box", 0, 0, 0, 1, 1, ["mod", 5, 2]]]),
        j!(["contains", b, 0, 0, ["bogus"]]),
        j!(["area", b]),
        j!(["volume", ["union", b]]),
        j!(["volume", ["intersection", b, b, b]]),
        j!(["volume", ["other", b, b]]),
        j!(["surface", dense]),
        j!(["volume", ["intersection", deep, b]]),
        j!([
            "volume",
            ["intersection", dense, repeated("intersection", 5)]
        ]),
        j!(["volume", ["box", 0, 0, 0, 1, 1, 10i128.pow(30) + 1]]),
    ] {
        assert!(
            propose(&j!({"where":["solids",q],"ask":"all"})).is_err(),
            "{q}"
        );
    }
    let mut many = j!(["solids"]);
    for _ in 0..16 {
        many.as_array_mut().unwrap().push(j!(["volume", b]));
    }
    raw(&many)?;
    many.as_array_mut().unwrap().push(j!(["volume", b]));
    assert!(raw(&many).is_err());
    let symbolic = j!(["box", 0, 0, 0, param(0), 1, 1]);
    let joined = j!(["union", symbolic, symbolic]);
    let both = j!(["union", joined, joined]);
    assert!(raw(&j!(["solids", ["surface", both]])).is_err());
    assert!(raw(&j!(["solids", ["volume", both]])).is_ok());
    Ok(())
}
