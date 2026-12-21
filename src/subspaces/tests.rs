use super::*;
use crate::tests::{certify, example, reject_lean};

type Triple = [i32; 3];

fn cross([a, b, c]: Triple, [x, y, z]: Triple) -> Triple {
    [b * z - c * y, c * x - a * z, a * y - b * x]
}

fn inner(a: Triple, b: Triple) -> i32 {
    a.into_iter().zip(b).map(|(x, y)| x * y).sum()
}

fn vector([x, y, z]: Triple) -> V {
    j!(["vector", x, y, z])
}

// In three dimensions the cross product gives the normal to a plane.
// On a line the double cross product gives a scaled rejection.
#[test]
fn planes_lines_and_zero() -> Result<()> {
    let triples = || (0..27).map(|k| [k % 3 - 1, k / 3 % 3 - 1, k / 9 - 1]);
    for a in triples() {
        for b in triples() {
            let normal = cross(a, b);
            let u = if a == [0; 3] { b } else { a };
            let rank = if normal != [0; 3] {
                2
            } else {
                usize::from(u != [0; 3])
            };
            for x in [[1, -1, 2], a] {
                let v = vector(x);
                let e = j!([
                    "subspaces",
                    ["span", 3, vector(a), vector(b)],
                    ["dimension"],
                    ["independent"],
                    ["basis", 0, 0],
                    ["basis", 1, 1],
                    ["contains", v],
                    ["perpendicular", v],
                    ["distancesq", v],
                    ["project", v, 0],
                    ["residual", v, 1],
                    ["project", v, 2]
                ]);
                let (r, d) = match rank {
                    2 => (normal.map(|z| z * inner(x, normal)), inner(normal, normal)),
                    1 => (cross(cross(u, x), u), inner(u, u)),
                    _ => (x, 1),
                };
                let frac = |p: i32, q: i32| Fraction::new(p.into(), q.into());
                let expected = vec![
                    Some(scalar(rank)),
                    Some(scalar(usize::from(rank == 2))),
                    frac(u[0], i32::from(rank > 0)),
                    frac(cross(normal, u)[1], if rank == 2 { inner(u, u) } else { 0 }),
                    Some(scalar(usize::from(r == [0; 3]))),
                    Some(scalar(usize::from(inner(x, a) == 0 && inner(x, b) == 0))),
                    frac(inner(r, r), d * d),
                    frac(x[0] * d - r[0], d),
                    frac(r[1], d),
                    frac(x[2] * d - r[2], d),
                ];
                assert_eq!(values(&e)?, expected, "{e}");
            }
        }
    }
    Ok(())
}

#[test]
fn input_limits() -> Result<()> {
    let s = j!(["span", 2, ["vector", 1, 0]]);
    let v = j!(["vector", 0, 0]);
    for e in [
        j!(["subspaces"]),
        j!(["subspaces", ["span", -1]]),
        j!(["subspaces", ["span", 13]]),
        j!(["subspaces", ["span", param(0)]]),
        j!(["subspaces", ["span", 2, ["vector", 1]]]),
        j!(["subspaces", ["span", 2, ["row", 1, 2]]]),
        j!(["subspaces", ["span", 2, ["vector", "bad", 1]]]),
        j!(["subspaces", s, ["independent", v]]),
        j!(["subspaces", s, ["basis", 1, 0]]),
        j!(["subspaces", s, ["basis", 0, 2]]),
        j!(["subspaces", s, ["basis", 0, param(0)]]),
        j!(["subspaces", s, ["residual", v, -1]]),
        j!(["subspaces", s, ["project", v, 2]]),
        j!(["subspaces", s, ["project", v, ["add", 0, 1]]]),
        j!(["subspaces", s, ["contains", ["vector", 0]]]),
        j!(["subspaces", s, ["other", v]]),
    ] {
        assert!(raw(&e).is_err(), "{e}");
    }
    let mut many = vec![j!("span"), j!(0)];
    many.extend(vec![j!(["vector"]); 17]);
    assert!(raw(&j!(["subspaces", many])).is_err());
    let mut qs = vec![j!("subspaces"), s];
    qs.extend(vec![j!(["dimension"]); 32]);
    raw(&j!(qs))?;
    qs.push(j!(["dimension"]));
    assert!(raw(&j!(qs)).is_err());

    let mut big = value(Z::from(10).pow(30));
    for _ in 0..6 {
        big = j!(["mul", big, big]);
    }
    let e = j!(["subspaces", ["span", 1], ["distancesq", ["vector", big]]]);
    raw(&e)?;
    assert!(check_size(&e).is_err());
    assert!(raw(&j!(["subspaces", ["span", 3, ["vector", big, big, big]]])).is_err());
    Ok(())
}

#[test]
fn projection_certificates() -> Result<()> {
    for p in family::expand(&example("subspaces"))? {
        assert_eq!(language::parse(&language::render(&p)?)?, p);
    }
    let s = j!([
        "span",
        3,
        ["vector", 1, 1, 0],
        ["vector", 1, 0, 1],
        ["vector", 2, 1, 1]
    ]);
    let x = j!(["vector", 1, 1, 1]);
    let u = j!(["vector", 1, ["div", 1, 0], 1]);
    let problems = vec![
        j!({"where":["subspaces",s,["project",x,0]],"ask":"unique"}),
        j!({"where":["subspaces",s,["residual",x,0],["distancesq",x],["basis",1,1],["basis",2,0]],"ask":"all"}),
        j!({"where":["subspaces",s,["contains",x],["independent"],["perpendicular",["vector",1,-1,-1]],["dimension"],["distancesq",u]],"ask":"count"}),
        j!({"where":["subspaces",["span",3,u],["dimension"]],"ask":"one"}),
        j!({"where":["subspaces",["span",0],["contains",["vector"]],["independent"]],"ask":"unique"}),
        j!({"where":["subspaces",["span",2,["vector",["div",1,2],["div",-1,3]]],["project",["vector",1,0],1]],"ask":"unique"}),
    ];
    let bs = certify(problems.clone())?;
    assert_eq!(bs[0]["answer"], j!([4, 3]));
    assert_eq!(bs[1]["answer"], j!([[-1, 3], [1, 3], [-1, 2]]));
    assert_eq!(bs[2]["answer"], j!(3));
    assert_eq!(bs[3]["refutation"], j!(["empty"]));
    assert_eq!(bs[4]["answer"], j!([1, 1]));
    assert_eq!(bs[5]["answer"], j!([-6, 13]));
    let mut bad = bs[0].clone();
    bad["answer"] = j!([2, 3]);
    let c = verify::prepare(&problems[0], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&problems[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen("(.project ", "(.residual ", 1), &c.targets);
    Ok(())
}
