//! Simultaneous affine recurrences over the rationals. The untrusted
//! evaluator shares homogeneous matrix powers across all observation times.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined observations of the recurrence starting at index zero. Each step updates all coordinates simultaneously. Each affine row lists the constant first. The initial state and every step coefficient must be defined.";
pub(crate) const OPERATORS: &[&str] = &["recurrence", "initial", "step", "affine", "at"];

fn time(t: &V) -> Result<u128> {
    small(t)?
        .try_into()
        .context("expected a nonnegative fixed index")
}

fn bits(n: u128) -> usize {
    (u128::BITS - n.leading_zeros()) as usize
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("recurrence", [start, update, qs @ ..]) = op(e)? else {
        bail!("expected a recurrence")
    };
    let (("initial", xs), ("step", rows)) = (op(start)?, op(update)?) else {
        bail!("expected an initial state and step")
    };
    let d = xs.len();
    ensure!(
        (1..=8).contains(&d) && rows.len() == d,
        "expected one update per coordinate in dimension 1 to 8"
    );
    ensure!(qs.len() <= 64, "at most 64 observations");
    let mut size = 0;
    let mut column = |xs: &[V]| -> Result<String> {
        let terms = collect(xs.iter().map(|x| {
            let mut n = 0;
            let term = fractions::term(x, 1, &mut n)?;
            size += n;
            ensure!(size <= 256, "recurrence expressions too large");
            Ok(term)
        }))?;
        Ok(format!("([{}].map Fraction.Term.eval)", terms.join(", ")))
    };
    let initial = column(xs)?;
    let mut affine = |v| {
        let ("affine", xs) = op(v)? else {
            bail!("expected an affine row")
        };
        ensure!(
            xs.len() == d + 1,
            "expected a constant and one coefficient per coordinate"
        );
        column(xs)
    };
    let steps = collect(rows.iter().map(&mut affine))?;
    let mut work = 0;
    let queries = collect(qs.iter().map(|q| {
        let ("at", [t, r]) = op(q)? else {
            bail!("expected an index and an observation")
        };
        let n = time(t)?;
        work += (d + 1).pow(3) * bits(n);
        ensure!(work <= limits::STATES, "recurrence power budget exceeded");
        Ok(format!("({n}, {})", affine(r)?))
    }))?;
    Ok(format!(
        "(Recurrence.solve {initial} [{}] [{}])",
        steps.join(", "),
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let ("recurrence", [start, update, qs @ ..]) = op(e)? else {
        bail!("missing recurrence")
    };
    let initial = reference::column(start, "initial")?;
    let ("step", rows) = op(update)? else {
        bail!("missing updates")
    };
    let steps = collect(rows.iter().map(|r| reference::column(r, "affine")))?;
    let mut queries = vec![];
    for q in qs {
        let ("at", [t, r]) = op(q)? else {
            bail!("invalid observation")
        };
        queries.push(format!(
            "({}, {})",
            time(t)?,
            reference::column(r, "affine")?
        ));
    }
    Ok(format!(
        "(Recurrence.reading {initial} [{}] [{}])",
        steps.join(", "),
        queries.join(", ")
    ))
}

type Row = Vec<Fraction>;

fn column(v: &V) -> Result<Option<Row>> {
    op(v)?.1.iter().map(fractions::eval).collect()
}

// Accumulate one row-column product as reduced rational partial sums.
pub(crate) fn dot<'a>(r: &Row, xs: impl Iterator<Item = &'a Fraction>) -> Result<Fraction> {
    let mut acc = Fraction(Z::zero(), Z::one());
    for (a, x) in r.iter().zip(xs) {
        let d = &a.1 * &x.1;
        acc = Fraction::new(acc.0 * &d + &a.0 * &x.0 * &acc.1, acc.1 * d)
            .context("invalid recurrence denominator")?;
        ensure!(
            acc.0.bits() <= 8192 && acc.1.bits() <= 8192,
            "recurrence value too large"
        );
    }
    Ok(acc)
}

pub(crate) fn square(rows: &[Row]) -> Result<Vec<Row>> {
    collect(
        rows.iter()
            .map(|r| collect((0..rows.len()).map(|i| dot(r, rows.iter().map(|row| &row[i]))))),
    )
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let [start, update, qs @ ..] = op(e)?.1 else {
        bail!("missing recurrence")
    };
    let Some(mut initial) = column(start)? else {
        return Ok(vec![]);
    };
    let one = Fraction(Z::one(), Z::one());
    initial.insert(0, one.clone());
    let mut unit = vec![Fraction(Z::zero(), Z::one()); initial.len()];
    unit[0] = one;
    let mut rows = vec![unit];
    for r in op(update)?.1 {
        let Some(row) = column(r)? else {
            return Ok(vec![]);
        };
        ensure!(row.len() == initial.len(), "invalid recurrence width");
        rows.push(row);
    }
    ensure!(rows.len() == initial.len(), "invalid update count");
    let mut powers = vec![rows];
    collect(qs.iter().map(|q| {
        let [t, r] = op(q)?.1 else {
            bail!("missing observation")
        };
        let Some(row) = column(r)? else {
            return Ok(None);
        };
        let n = time(t)?;
        let bits = bits(n);
        while powers.len() < bits {
            powers.push(square(&powers[powers.len() - 1])?);
        }
        let mut x = initial.clone();
        for bit in (0..bits).rev() {
            if n & (1 << bit) != 0 {
                x = collect(powers[bit].iter().map(|r| dot(r, x.iter())))?;
            }
        }
        Ok(Some(dot(&row, x.iter())?))
    }))
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::{certify, example, reject_lean};

    #[test]
    fn direct_iteration() -> Result<()> {
        // For each matrix with entries in {-1/2, 0, 1/2}, clear
        // denominators by doubling a common scale at every tick.
        for code in 0..81 {
            let [a, b, c, d] = [1, 3, 9, 27].map(|place| code / place % 3 - 1);
            let mut e = j!([
                "recurrence",
                ["initial", ["div", 1, 2], -1],
                [
                    "step",
                    ["affine", 1, ["div", a, 2], ["div", b, 2]],
                    ["affine", ["div", -1, 2], ["div", c, 2], ["div", d, 2]]
                ]
            ]);
            let (mut u, mut v, mut den) = (1, -2, 2);
            let mut expected = vec![];
            for t in 0..8 {
                e.as_array_mut()
                    .unwrap()
                    .push(j!(["at", t, ["affine", ["div", 1, 2], 1, -1]]));
                expected.push(Fraction::new(Z::from(den / 2 + u - v), Z::from(den)));
                (u, v, den) = (2 * den + a * u + b * v, -den + c * u + d * v, 2 * den);
            }
            raw(&e)?;
            assert_eq!(values(&e)?, expected, "{e}");
        }
        Ok(())
    }

    #[test]
    fn certificates() -> Result<()> {
        let grid = family::expand(&example("recurrence"))?;
        let half = j!(["div", 1, 2]);
        let bad = j!(["div", 1, 0]);
        let e = j!([
            "recurrence",
            ["initial", 0],
            ["step", ["affine", 1, ["neg", half]]],
            ["at", 0, ["affine", 0, 1]],
            ["at", 2, ["affine", 0, 1]],
            ["at", 3, ["affine", 0, 1]],
            ["at", 2, ["affine", 1, ["neg", half]]],
            ["at", 9, ["affine", bad, 1]]
        ]);
        let mut ps = vec![
            grid[1].clone(),
            grid[9].clone(),
            grid[18].clone(),
            grid[23].clone(),
            j!({"where":e,"ask":"all"}),
            j!({"where":e,"ask":"prove-le","bound":bad}),
            j!({"where":["recurrence",["initial",1],["step",["affine",bad,1]],["at",0,["affine",0,1]]],"ask":"count"}),
        ];
        let t = 10i128.pow(30);
        ps.push(j!({"where":["recurrence",["initial",0,0],["step",["affine",1,1,0],["affine",0,1,1]],["at",t,["affine",0,1,1]]],"ask":"unique"}));
        let bs = certify(ps.clone())?;
        assert_eq!(bs[0]["refutation"], j!(["empty"]));
        assert_eq!(bs[1]["answer"], j!([0, 1]));
        assert_eq!(bs[2]["answer"], j!([[21, 1], [34, 1]]));
        assert_eq!(bs[3]["refutation"], j!(["counterexample", [34, 1]]));
        assert_eq!(bs[4]["answer"], j!([[0, 1], [1, 2], [3, 4]]));
        assert!(has(&bs[5], "refutation"));
        assert_eq!(bs[6]["answer"], 0);
        assert_eq!(bs[7]["answer"], j!([value(Z::from(t) * (t + 1) / 2), 1]));
        let mut forged = bs[2].clone();
        forged["answer"] = j!([[21, 1], [33, 1]]);
        let c = verify::prepare(&ps[2], forged, Judgment::Validity, 0)?;
        reject_lean(&c.code, &c.targets);
        let c = verify::prepare(&ps[2], bs[2].clone(), Judgment::Fidelity, 0)?;
        let wrong = c.code.replacen("(8, ", "(7, ", 1);
        assert_ne!(wrong, c.code);
        reject_lean(&wrong, &c.targets);
        Ok(())
    }

    #[test]
    fn invalid_inputs_and_resource_limits() -> Result<()> {
        let mut e = j!(["recurrence", ["initial", 1], ["step", ["affine", 0, 1]]]);
        assert!(values(&e)?.is_empty());
        let q = j!(["at", 0, ["affine", 0, 1]]);
        for bad in [
            j!(["recurrence", ["initial"], ["step"]]),
            j!([
                "recurrence",
                ["initial", 1, 2],
                ["step", ["affine", 1, 0, 0]]
            ]),
            j!(["recurrence", ["initial", 1], ["step", ["affine", 0]]]),
            j!(["recurrence", ["initial", 1], ["step", ["affine", 1, "bad"]]]),
            j!([
                "recurrence",
                ["initial", 1],
                ["step", ["affine", 1, 0]],
                ["at", 1, ["affine", 0]]
            ]),
            j!([
                "recurrence",
                ["initial", 1],
                ["step", ["affine", 1, 0]],
                ["at", -1, ["affine", 0, 1]]
            ]),
            j!([
                "recurrence",
                ["initial", 1],
                ["step", ["affine", 1, 0]],
                ["at", param(0), ["affine", 0, 1]]
            ]),
            j!([
                "recurrence",
                ["initial", 1],
                ["step", ["affine", 1, 0]],
                ["at", 10i128.pow(30) + 1, ["affine", 0, 1]]
            ]),
        ] {
            assert!(raw(&bad).is_err(), "{bad}");
        }
        e.as_array_mut().unwrap().extend(vec![q.clone(); 64]);
        raw(&e)?;
        e.as_array_mut().unwrap().push(q);
        assert!(raw(&e).is_err());
        let mut e = j!([
            "recurrence",
            ["initial", 1],
            ["step", ["affine", 0, 2]],
            ["at", 8191, ["affine", 0, 1]]
        ]);
        check_size(&e)?;
        e[3][1] = j!(8192);
        assert!(model::Model::new(&j!({"ask":"one","where":e}), false).is_err());
        let mut e = j!(["recurrence", ["initial", 1], ["step", ["affine", 0, 1]]]);
        let jump = j!(["at", 10i128.pow(30), ["affine", 0, 1]]);
        e.as_array_mut().unwrap().extend(vec![jump.clone(); 5]);
        raw(&e)?;
        e.as_array_mut().unwrap().push(jump);
        assert!(raw(&e).is_err());
        Ok(())
    }
}
