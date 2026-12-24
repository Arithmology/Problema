use super::*;
use crate::{
    generate::propose,
    tests::{certify, example, reject_lean},
};

fn equation(u: &str, order: usize, rate: V, initial: &[V]) -> V {
    let mut data = vec![j!("initial")];
    data.extend_from_slice(initial);
    j!(["equation", ["d", u, ["t", order]], rate, data])
}

fn whole_values(e: &V) -> Result<Vec<i64>> {
    let row = values(e)?.into_iter();
    let number = |q: Option<Fraction>| q.filter(|q| q.1.is_one())?.0.to_i64();
    row.map(|q| number(q).context("expected an integer"))
        .collect()
}

// Every value below comes from a closed form, without a recurrence.
#[test]
fn ordinary_closed_forms() -> Result<()> {
    for a in [-2i64, -1, 1, 3] {
        for start in [-1, 2] {
            let system = |q: V| j!(["system", ["start", start], q]);
            // From y(s)=a, y'=y² has the derivatives n! a^(n+1), y'=ky has
            // k^n a, and y''=ky repeats the initial data.
            let square = equation("y", 1, j!(["pow", "y", 2]), &[j!(a)]);
            let growth = equation("y", 1, j!(["mul", 3, "y"]), &[j!(a)]);
            let spring = equation("y", 2, j!(["mul", -3, "y"]), &[j!(a), j!(5)]);
            let (mut e, mut f, mut g) = (vec![], vec![], vec![]);
            let (mut x, mut y, mut z) = (vec![], vec![], vec![]);
            for n in 0..=7u32 {
                let d = j!(["d", "y", ["t", n]]);
                e.push(d.clone());
                x.push((1..=n as i64).product::<i64>() * a.pow(n + 1));
                f.push(d.clone());
                y.push(3i64.pow(n) * a);
                g.push(d);
                z.push((-3i64).pow(n / 2) * if n % 2 == 0 { a } else { 5 });
            }
            for (q, row, expected) in [(square, e, x), (growth, f, y), (spring, g, z)] {
                let mut group = vec![j!("at")];
                group.extend(row);
                let e = j!(["evolution", system(q), group]);
                assert_eq!(whole_values(&e)?, expected, "{e}");
            }
        }
    }
    Ok(())
}

#[test]
fn partial_closed_forms() -> Result<()> {
    let laplace = j!(["add", ["d", "u", "x", "x"], ["d", "u", "y", "y"]]);
    let data = j!(["mul", ["pow", "x", 4], "y"]);
    let still = j!(["mul", "x", ["pow", "y", 3]]);
    for (x, y, t) in [(1i64, -1i64, 2i64), (-2, 3, 1), (0, 2, -1), (3, 1, 0)] {
        let at = j!([
            "at",
            ["t", t],
            ["point", x, y],
            "u",
            ["d", "u", "t"],
            ["d", "u", "x", "y"]
        ]);
        // The heat flow of x⁴y is (x⁴+12x²t+12t²)y.
        let heat = equation("u", 1, laplace.clone(), std::slice::from_ref(&data));
        let e = j!([
            "evolution",
            ["system", ["start", 0], ["space", "x", "y"], heat],
            at
        ]);
        let expected = vec![
            (x.pow(4) + 12 * x * x * t + 12 * t * t) * y,
            (12 * x * x + 24 * t) * y,
            4 * x.pow(3) + 24 * x * t,
        ];
        assert_eq!(whole_values(&e)?, expected, "{e}");
        // The wave from x⁴y with velocity xy³ is (x⁴+6x²t²+t⁴)y+x(y³t+yt³).
        let wave = equation("u", 2, laplace.clone(), &[data.clone(), still.clone()]);
        let e = j!([
            "evolution",
            ["system", ["start", 0], ["space", "x", "y"], wave],
            at
        ]);
        let expected = vec![
            (x.pow(4) + 6 * x * x * t * t + t.pow(4)) * y + x * (y.pow(3) * t + y * t.pow(3)),
            (12 * x * x * t + 4 * t.pow(3)) * y + x * (y.pow(3) + 3 * y * t * t),
            4 * x.pow(3) + 12 * x * t * t + 3 * y * y * t + t.pow(3),
        ];
        assert_eq!(whole_values(&e)?, expected, "{e}");
    }
    // Before a shock, u_t + u u_x = 0 from u=x gives x/(1+t), so the nth
    // time derivative at t=0 is (-1)^n n! x.
    let shock = equation(
        "u",
        1,
        j!(["neg", ["mul", "u", ["d", "u", "x"]]]),
        &[j!("x")],
    );
    let mut at = vec![j!("at"), j!(["point", 5])];
    at.extend((0..=8).map(|n| j!(["d", "u", ["t", n]])));
    let e = j!([
        "evolution",
        ["system", ["start", 0], ["space", "x"], shock],
        at
    ]);
    let expected = (0..=8).map(|n| (-1i64).pow(n) * (1..=n as i64).product::<i64>() * 5);
    assert_eq!(whole_values(&e)?, expected.collect::<Vec<_>>());
    Ok(())
}

// Solve for the potential of an exact pair: v=u_x, so v_t must equal u_tx.
#[test]
fn coupled_unknowns_agree() -> Result<()> {
    let flow = j!(["sub", ["d", "u", "x", "x"], ["pow", "v", 2]]);
    let slope = j!([
        "sub",
        ["d", "v", "x", "x"],
        ["mul", 2, ["mul", "v", ["d", "v", "x"]]]
    ]);
    let system = j!([
        "system",
        ["start", 1],
        ["space", "x"],
        equation("u", 1, flow, &[j!(["pow", "x", 3])]),
        equation("v", 1, slope, &[j!(["mul", 3, ["pow", "x", 2]])])
    ]);
    for n in 0..=5 {
        for x in [-1, 2] {
            let gap = j!(["sub", ["d", "u", "x", ["t", n]], ["d", "v", ["t", n]]]);
            let e = j!([
                "evolution",
                system,
                ["at", ["point", x], gap, ["d", "v", ["t", n]]]
            ]);
            let row = whole_values(&e)?;
            assert_eq!(row[0], 0, "{e}");
            assert_ne!(row[1], 0, "{e}");
        }
    }
    Ok(())
}

#[test]
fn undefined_parts() -> Result<()> {
    let bad = j!(["div", 1, 0]);
    let line = equation("y", 1, j!(2), &[j!(1)]);
    let growth = equation("y", 1, j!("y"), &[j!(1)]);
    let one = |start: &V, q: &V, at: V| j!(["evolution", ["system", ["start", start], q], at]);
    for (e, expected) in [
        // An undefined constant omits its observation, and an undefined
        // time or coordinate its group.
        (
            one(
                &j!(0),
                &line,
                j!(["at", "y", ["mul", "y", bad], ["d", "y", "t"]]),
            ),
            j!([1, null, 2]),
        ),
        (one(&j!(0), &line, j!(["at", ["t", bad], "y"])), j!([])),
        (one(&bad, &line, j!(["at", "y"])), j!([])),
        (
            one(
                &j!(0),
                &equation("y", 1, bad.clone(), &[j!(1)]),
                j!(["at", "y"]),
            ),
            j!([]),
        ),
        (
            one(
                &j!(0),
                &equation("y", 1, j!(0), std::slice::from_ref(&bad)),
                j!(["at", "y"]),
            ),
            j!([]),
        ),
        // Growth has no last coefficient, so only its start has values.
        (one(&j!(0), &growth, j!(["at", ["t", 1], "y"])), j!([])),
        (one(&j!(4), &growth, j!(["at", ["t", 4], "y"])), j!([1])),
    ] {
        let row = values(&e)?.into_iter();
        let row: Vec<_> = row.map(|q| q.map_or(V::Null, |q| value(&q.0))).collect();
        assert_eq!(j!(row), expected, "{e}");
    }
    // A solution of degree 16 is within the 16 steps. Degree 17 is not,
    // even when another group asks for later derivatives.
    for (n, found) in [(15, 1), (16, 0)] {
        let q = equation("y", 1, j!(["pow", "t", n]), &[j!(0)]);
        let high = j!(["at", ["d", "y", ["t", 20]]]);
        let e = j!([
            "evolution",
            ["system", ["start", 0], q],
            high,
            ["at", ["t", 1], "y"]
        ]);
        assert_eq!(values(&e)?.len(), 1 + found, "{e}");
    }
    Ok(())
}

#[test]
fn certificates() -> Result<()> {
    let cases = family::expand(&example("evolution"))?;
    for (i, n) in [0, 1, 3].into_iter().enumerate() {
        assert_eq!(propose(&cases[8 * i + 3])?["answer"], n);
    }
    let half = j!(["div", 1, 2]);
    let sine = equation("y", 2, j!(["neg", "y"]), &[j!(0), j!(1)]);
    let heat = equation("u", 1, j!(["d", "u", "x", "x"]), &[j!(["pow", "x", 4])]);
    let ps = vec![
        cases[2].clone(),
        cases[9].clone(),
        cases[18].clone(),
        // Both sides of the boundary between ending and unending solutions.
        j!({"where":["evolution",["system",["start",half],sine],["at",["d","y",["t",9]]],["at",["t",1],"y"]],"ask":"unique"}),
        j!({"where":["evolution",["system",["start",half],["space","x"],heat],["at",["t",1],["point",half],"u",["d","u","t"]]],"ask":"all"}),
        // By hand at t=1, a″=b+t(a-t²)=4, a‴=2(a-t²)+t(a′-2t)=3 and b‴=a″-2=2.
        j!({"where":["evolution",["system",["start",1],
            ["equation",["d","a","t"],["mul","t","b"],["initial",2]],
            ["equation",["d","b","t"],["sub","a",["pow","t",2]],["initial",3]]],
            ["at",["d","a",["t",3]],["d","b",["t",3]]]],"ask":"all"}),
    ];
    let bs = certify(ps.clone())?;
    for (b, answer) in bs.iter().zip([
        j!([]),
        j!([0, 1]),
        j!([[6, 1], [-12, 1], [48, 1]]),
        j!([1, 1]),
        j!([[73, 16], [15, 1]]),
        j!([[3, 1], [2, 1]]),
    ]) {
        assert_eq!(b["answer"], answer);
    }
    let mut wrong = bs[3].clone();
    wrong["answer"] = j!([-1, 1]);
    let c = verify::prepare(&ps[3], wrong, Judgment::Validity, 0)?;
    reject_lean(&c.code, &c.targets);
    // One changed derivative in the solver's reading breaks fidelity.
    let c = verify::prepare(&ps[4], bs[4].clone(), Judgment::Fidelity, 0)?;
    let altered = c.code.replacen("⟨0, 0, [0, 0]⟩", "⟨0, 0, [0]⟩", 1);
    assert_ne!(altered, c.code);
    reject_lean(&altered, &c.targets);
    Ok(())
}

#[test]
fn bounds() -> Result<()> {
    let q = equation("u", 1, j!(["d", "u", "x"]), &[j!("x")]);
    let system = j!(["system", ["start", 0], ["space", "x"], q]);
    let at = j!(["at", ["point", 1], "u"]);
    raw(&j!(["evolution", system, at]))?;
    let one = |q: V| j!(["evolution", ["system", ["start", 0], ["space", "x"], q], at]);
    let seen = |a: V| j!(["evolution", system, a]);
    for e in [
        j!(["evolution"]),
        j!(["evolution", at, system]),
        j!(["evolution", ["system", ["start", 0]], at]),
        j!(["evolution", ["system", ["space", "x"], q], at]),
        j!([
            "evolution",
            ["system", ["start", 0], ["space", "x", "x"], q],
            at
        ]),
        j!(["evolution", ["system", ["start", 0], ["space", "u"], q], at]),
        j!(["evolution", ["system", ["start", 0], ["space", "t"], q], at]),
        j!([
            "evolution",
            ["system", ["start", 0], ["space", "x"], q, q],
            at
        ]),
        // The order must match the initial data and exceed the right side's.
        one(equation("u", 2, j!(0), &[j!("x")])),
        one(equation("u", 0, j!(0), &[])),
        one(equation("u", 9, j!(0), &vec![j!(0); 9])),
        one(equation("u", 1, j!(["d", "u", "t"]), &[j!("x")])),
        one(j!(["equation", ["d", "u", "x"], 0, ["initial", "x"]])),
        one(j!(["equation", "u", 0, ["initial", "x"]])),
        // Initial data depend on space alone, and names must be declared.
        one(equation("u", 1, j!(0), &[j!("t")])),
        one(equation("u", 1, j!(0), &[j!("u")])),
        one(equation("u", 1, j!("w"), &[j!("x")])),
        one(equation("u", 1, j!(["div", "u", 2]), &[j!("x")])),
        one(equation("u", 1, j!(["pow", "u", 17]), &[j!("x")])),
        one(equation("u", 1, j!(["pow", "u", -1]), &[j!("x")])),
        one(equation(
            "u",
            1,
            j!(["d", ["add", "u", "u"], "x"]),
            &[j!("x")],
        )),
        seen(j!(["at", "u"])),
        seen(j!(["at", ["point", 1, 2], "u"])),
        seen(j!(["at", ["point", 1], "x"])),
        seen(j!(["at", ["point", 1], "t"])),
        seen(j!(["at", ["point", 1], ["d", "u"]])),
        seen(j!(["at", ["point", 1], ["d", "u", "y"]])),
        seen(j!(["at", ["point", 1], ["d", "u", ["t", 33]]])),
        seen(j!(["at", ["t", 1, 2], ["point", 1], "u"])),
        seen(j!(["at", ["point", "x"], "u"])),
    ] {
        assert!(raw(&e).is_err(), "{e}");
    }
    // Short names only, and never the time.
    for name in ["", "t", "1a", "a b", "abcdefghijklmnopq"] {
        assert!(raw(&one(equation(name, 1, j!(0), &[j!("x")]))).is_err());
    }
    let many = |n: usize| {
        let mut row = vec![j!("at"), j!(["point", 1])];
        row.extend(vec![j!("u"); n]);
        seen(j!(row))
    };
    assert_eq!(values(&many(16))?.len(), 16);
    assert!(raw(&many(17)).is_err());
    // The reader accepts these, and the size check refuses them.
    let steep = equation(
        "u",
        1,
        j!(["mul", "u", ["d", "u", "x"]]),
        &[j!(["pow", "x", 3])],
    );
    let heavy = j!([
        "evolution",
        ["system", ["start", 0], ["space", "x"], steep],
        ["at", ["t", 1], ["point", 1], "u"]
    ]);
    raw(&heavy)?;
    assert!(check_size(&heavy).is_err());
    let big = 10i128.pow(30);
    let wide = j!(["at", ["t", ["pow", big, 1]], ["point", 1], "u"]);
    assert!(raw(&seen(wide)).is_err());
    let large = j!(["mul", big, ["mul", big, big]]);
    let far = equation("u", 1, j!(["pow", "t", 15]), &[j!(["pow", "x", 16])]);
    let e = j!([
        "evolution",
        ["system", ["start", 0], ["space", "x"], far],
        ["at", ["t", large], ["point", large], ["pow", "u", 2]]
    ]);
    raw(&e)?;
    assert!(check_size(&e).is_err());
    Ok(())
}
