use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn points(mask: u32) -> V {
    let mut a = j!(["points"]);
    a.as_array_mut()
        .unwrap()
        .extend((0..3).filter(|i| mask & (1 << i) != 0).map(|i| j!(i)));
    a
}

// Independent oracle: saturate by complements and unions, then search
// every event for the extrema and every fiber for measurability.
fn events(gs: &[u32]) -> Set<u32> {
    let mut s = Set::from([0, 7]);
    s.extend(gs);
    loop {
        let old = s.clone();
        for a in &old {
            s.insert(a ^ 7);
            for b in &old {
                s.insert(a | b);
            }
        }
        if old == s {
            return s;
        }
    }
}

#[test]
fn all_three_point_presentations() -> Result<()> {
    let scalar = |z: i32| Some(Fraction(Z::from(z), Z::one()));
    // Weights 1, 2 and 4 make a set's mass exactly its binary mask.
    let mass = |a: u32| scalar(a as i32);
    for bits in 0..256 {
        let gs = (0..8).filter(|i| bits & (1 << i) != 0).collect::<Vec<_>>();
        let mut s = j!(["space", 3]);
        s.as_array_mut()
            .unwrap()
            .extend(gs.iter().copied().map(points));
        let base = j!(["measure", s, ["weights", 1, 2, 4]]);
        let sigma = events(&gs);
        for a in 0..8 {
            let v = points(a);
            let mut query = base.clone();
            query.as_array_mut().unwrap().extend([
                j!(["event", v]),
                j!(["mass", v]),
                j!(["inner", v]),
                j!(["outer", v]),
            ]);
            let ok = sigma.contains(&a);
            let inner = sigma.iter().copied().filter(|b| b & !a == 0).max().unwrap();
            let outer = sigma.iter().copied().filter(|b| a & !b == 0).min().unwrap();
            assert_eq!(
                values(&query)?,
                [
                    scalar(i32::from(ok)),
                    if ok { mass(a) } else { None },
                    mass(inner),
                    mass(outer)
                ]
            );
        }
        for i in 0..3 {
            let mut query = base.clone();
            query.as_array_mut().unwrap().push(j!(["atom", i]));
            let smallest = sigma
                .iter()
                .copied()
                .filter(|a| a & (1 << i) != 0)
                .min()
                .unwrap();
            assert_eq!(values(&query)?, [mass(smallest)]);
        }
        for k in 0..27 {
            let xs = [k % 3 - 1, (k / 3) % 3 - 1, k / 9 - 1];
            let f = j!(["values", xs[0], xs[1], xs[2]]);
            let mut query = base.clone();
            query
                .as_array_mut()
                .unwrap()
                .extend([j!(["measurable", f]), j!(["integrate", f])]);
            let ok = (-1..=1).all(|z| {
                let level = (0..3)
                    .filter(|&i| xs[i] == z)
                    .fold(0, |mask, i| mask | (1 << i));
                sigma.contains(&level)
            });
            let expected = if ok {
                scalar(xs[0] + 2 * xs[1] + 4 * xs[2])
            } else {
                None
            };
            assert_eq!(values(&query)?, [scalar(i32::from(ok)), expected]);
        }
    }
    Ok(())
}

#[test]
fn certified_masses_and_integrals() -> Result<()> {
    let s = j!(["space", 4, ["points", 0, 1], ["points", 1, 2, 3]]);
    let w = j!(["weights", ["div", 1, 2], 1, 2, 0]);
    let a = j!(["points", 0, 2, 2]);
    let f = j!(["values", -2, ["div", 1, 3], 1, 1]);
    let g = j!(["values", 0, 0, 0, 1]);
    let partial = j!(["values", 0, 0, 0, ["div", 1, 0]]);
    let q = |v: V| j!({"where":["measure",s,w,v],"ask":"unique"});
    let ps = vec![
        q(j!(["inner", a])),
        q(j!(["outer", a])),
        q(j!(["event", a])),
        q(j!(["atom", 3])),
        q(j!(["mass", ["points", 1, 1]])),
        q(j!(["measurable", f])),
        q(j!(["integrate", f])),
        q(j!(["measurable", g])),
        q(j!(["mass", a])),
        q(j!(["integrate", g])),
        q(j!(["integrate", partial])),
        q(j!(["measurable", partial])),
        j!({"where":["measure",["space",0],["weights"],["integrate",["values"]],["event",["points"]]],"ask":"all"}),
        j!({"where":["measure",["space",2],["weights",0,0],["integrate",["values",-4,-4]]],"ask":"unique"}),
        j!({"where":["measure",["space",1],["weights",["div",0,0]],["atom",0]],"ask":"unique"}),
    ];
    let bs = certify(ps.clone())?;
    for (i, pair) in [
        [1, 2],
        [5, 2],
        [0, 1],
        [2, 1],
        [1, 1],
        [1, 1],
        [4, 3],
        [0, 1],
    ]
    .iter()
    .enumerate()
    {
        assert_eq!(bs[i]["answer"], j!(pair));
    }
    for i in [8, 9, 10, 11, 14] {
        assert_eq!(bs[i]["refutation"], j!(["empty"]));
    }
    assert_eq!(bs[12]["answer"], j!([[0, 1], [1, 1]]));
    assert_eq!(bs[13]["answer"], j!([0, 1]));
    let mut bad = bs[6].clone();
    bad["answer"] = j!([5, 3]);
    let c = verify::prepare(&ps[6], bad, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen(".inner", ".outer", 1), &c.targets);
    Ok(())
}

#[test]
fn grid_and_limits() -> Result<()> {
    let ps = family::expand(&example("measure"))?;
    assert_eq!(ps.len(), 24);
    for (i, k) in [0, 1, 2].iter().enumerate() {
        assert_eq!(propose(&ps[i * 8 + 3])?["answer"], j!(k));
    }
    for p in ps {
        assert_eq!(language::parse(&language::render(&p)?)?, p);
    }
    let one = |q: V| j!(["measure", ["space", 1], ["weights", 1], q]);
    let mut many = j!(["measure", ["space", 1], ["weights", 1]]);
    many.as_array_mut()
        .unwrap()
        .extend(vec![j!(["atom", 0]); 17]);
    let mut deep = j!(1);
    for _ in 0..12 {
        deep = j!(["neg", deep]);
    }
    let mut large = j!(["space", 32]);
    let mut full = j!(["points"]);
    full.as_array_mut().unwrap().extend((0..32).map(|i| j!(i)));
    large.as_array_mut().unwrap().extend(vec![full; 32]);
    let mut weights = j!(["weights"]);
    weights.as_array_mut().unwrap().extend(vec![j!(1); 32]);
    for e in [
        j!(["measure"]),
        j!(["measure", ["space", 33], ["weights"]]),
        j!(["measure", ["space", ["add", 1, 2]], ["weights", 1, 2, 3]]),
        j!(["measure", ["space", 1, ["points", 1]], ["weights", 1]]),
        j!(["measure", ["space", 2], ["weights", 1]]),
        j!(["measure", ["space", 0], ["values"]]),
        one(j!(["atom", -1])),
        one(j!(["atom", 1])),
        one(j!(["atom", ["add", 0, 0]])),
        one(j!(["event", ["points", 1]])),
        one(j!(["outer", ["points"], 1])),
        one(j!(["mass", ["values", 1]])),
        one(j!(["integrate", ["values"]])),
        one(j!(["measurable", ["values", ["var", "x"]]])),
        one(j!(["integrate", ["values", deep]])),
        many,
        j!(["measure", large, weights, ["event", ["points"]]]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err(), "{e}");
    }
    Ok(())
}
