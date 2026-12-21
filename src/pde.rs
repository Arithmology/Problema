//! Polynomial transport on the rational plane. Candidate generation composes
//! the monomial integrator and differentiator along a characteristic.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined observations of the polynomial solution on the rational plane. transport(v,q) means u_t + v(t) u_x = q(t), and initial(a,p) means u(x,a) = p(x). Coefficients start at degree zero. All equation and initial data must be defined. At (x,t), value gives u, partialx gives u_x and partialt gives u_t.";
pub(crate) const OPERATORS: &[&str] = &[
    "pde",
    "transport",
    "initial",
    "value",
    "partialx",
    "partialt",
];

fn polynomial(p: &V) -> Result<&[V]> {
    let ("values", cs) = op(p)? else {
        bail!("expected ascending polynomial coefficients")
    };
    ensure!(cs.len() <= 17, "transport degree above 16");
    Ok(cs)
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("pde", [equation, trace, qs @ ..]) = op(e)? else {
        bail!("expected a PDE and initial data")
    };
    let (("transport", [v, q]), ("initial", [a, p])) = (op(equation)?, op(trace)?) else {
        bail!("expected transport and initial data")
    };
    ensure!(qs.len() <= 16, "at most 16 transport queries");
    let mut nodes = 0;
    let mut scalar = |x| Ok(format!("{}.eval", fractions::term(x, 1, &mut nodes)?));
    let mut row = |r| -> Result<String> {
        let terms = collect(polynomial(r)?.iter().map(&mut scalar))?;
        Ok(format!("[{}]", terms.join(", ")))
    };
    let (speed, source, profile) = (row(v)?, row(q)?, row(p)?);
    let start = scalar(a)?;
    let queries = collect(qs.iter().map(|query| {
        let (kind @ ("value" | "partialx" | "partialt"), [x, t]) = op(query)? else {
            bail!("expected a transport observation at (x,t)")
        };
        Ok(format!("(.{kind}, {}, {})", scalar(x)?, scalar(t)?))
    }))?;
    Ok(format!(
        "(PDE.solve {speed} {source} {start} {profile} [{}])",
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::{column, fraction};
    let ("pde", [eq, data, observations @ ..]) = op(e)? else {
        bail!("expected a PDE")
    };
    let ("transport", [speed, source]) = op(eq)? else {
        bail!("missing transport polynomials")
    };
    let ("initial", [start, profile]) = op(data)? else {
        bail!("missing trace")
    };
    let mut qs = vec![];
    for query in observations {
        let (tag, [x, t]) = op(query)? else {
            bail!("invalid observation")
        };
        let kind = match tag {
            "value" => ".value",
            "partialx" => ".partialx",
            "partialt" => ".partialt",
            _ => bail!("unknown observation"),
        };
        qs.push(format!("({kind}, {}, {})", fraction(x)?, fraction(t)?));
    }
    Ok(format!(
        "(PDE.reading {} {} {} {} [{}])",
        column(speed, "values")?,
        column(source, "values")?,
        fraction(start)?,
        column(profile, "values")?,
        qs.join(", ")
    ))
}

fn reduced(n: Z, d: Z) -> Result<Fraction> {
    let r = Fraction::new(n, d).context("invalid characteristic denominator")?;
    ensure!(
        r.0.bits() <= 8192 && r.1.bits() <= 8192,
        "transport result too large"
    );
    Ok(r)
}

fn combine(x: Fraction, y: Fraction, subtract: bool) -> Result<Fraction> {
    let n = if subtract { -y.0 } else { y.0 };
    reduced(x.0 * &y.1 + n * &x.1, x.1 * y.1)
}

// The caller has checked that the initial data, coefficients and point exist.
fn at(p: &V, k: usize, x: &V) -> Result<Fraction> {
    let e = j!(["derivatives", p, ["differentiate", k, x]]);
    derivatives::values(&e)?
        .pop()
        .flatten()
        .context("missing polynomial value")
}

fn integral(p: &V, a: &V, t: &V) -> Result<Fraction> {
    let e = j!(["integrals", ["integral", a, t, p]]);
    integrals::values(&e)?
        .pop()
        .flatten()
        .context("missing transport integral")
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("pde", [eq, data, qs @ ..]) = op(e)? else {
        bail!("missing PDE")
    };
    let (("transport", [v, q]), ("initial", [a, p])) = (op(eq)?, op(data)?) else {
        bail!("missing transport data")
    };
    for c in polynomial(v)?
        .iter()
        .chain(polynomial(q)?)
        .chain(polynomial(p)?)
        .chain([a])
    {
        if fractions::eval(c)?.is_none() {
            return Ok(vec![]);
        }
    }
    collect(qs.iter().map(|query| {
        let (kind, [x, t]) = op(query)? else {
            bail!("missing observation point")
        };
        let (Some(x), Some(_)) = (fractions::eval(x)?, fractions::eval(t)?) else {
            return Ok(None);
        };
        let foot = combine(x, integral(v, a, t)?, true)?;
        let z = j!(["div", value(foot.0), value(foot.1)]);
        Ok(Some(match kind {
            "value" => combine(at(p, 0, &z)?, integral(q, a, t)?, false)?,
            "partialx" => at(p, 1, &z)?,
            "partialt" => {
                let s = at(v, 0, t)?;
                let dx = at(p, 1, &z)?;
                combine(at(q, 0, t)?, reduced(s.0 * dx.0, s.1 * dx.1)?, true)?
            }
            _ => bail!("invalid transport observation"),
        }))
    }))
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        generate::propose,
        tests::{certify, example, reject_lean},
    };

    #[test]
    fn expanded_quartic() -> Result<()> {
        // For u_t + 2at u_x = 3bt² with u(x,1)=2x²−3x+5, evaluate
        // A(x)+B(x)t²+bt³+Dt⁴ and both partials directly at t=k/2.
        let ratio = |n: i64, d: i64| Fraction::new(n.into(), d.into());
        for a in [-1, 0, 2] {
            for b in [-1, 0, 1] {
                for x in [-2, 1] {
                    let y = x + a;
                    let c = 2 * y * y - 3 * y + 5 - b;
                    let m = a * (3 - 4 * y);
                    let d = 2 * a * a;
                    for k in -3i64..=3 {
                        let t = j!(["div", k, 2]);
                        let e = j!([
                            "pde",
                            ["transport", ["values", 0, 2 * a], ["values", 0, 0, 3 * b]],
                            ["initial", 1, ["values", 5, -3, 2]],
                            ["value", x, t],
                            ["partialx", x, t],
                            ["partialt", x, t]
                        ]);
                        assert_eq!(
                            values(&e)?,
                            vec![
                                ratio(16 * c + 4 * m * k * k + 2 * b * k.pow(3) + d * k.pow(4), 16),
                                ratio(4 * y - 3 - a * k * k, 1),
                                ratio(4 * m * k + 3 * b * k * k + 2 * d * k.pow(3), 4)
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
        let cases = family::expand(&example("pde"))?;
        for (i, n) in [0, 1, 3].into_iter().enumerate() {
            assert_eq!(propose(&cases[8 * i + 3])?["answer"], n);
        }
        let bad = j!(["div", 1, 0]);
        let half = j!(["div", 1, 2]);
        let e = j!(["transport", ["values", 1], ["values", 0, 2]]);
        let trace = j!(["initial", half, ["values", 0, 0, 1]]);
        let ps = vec![
            cases[2].clone(),
            cases[9].clone(),
            cases[18].clone(),
            j!({"where":["pde",e,trace,["value",1,0],["partialx",bad,0],["partialt",1,0]],"ask":"all"}),
            j!({"where":["pde",e,trace,["value",1,half],["value",1,bad]],"ask":"unique"}),
            j!({"where":["pde",["transport",["values"],["values",bad]],trace,["partialx",0,0]],"ask":"all"}),
            j!({"where":["pde",["transport",["values"],["values"]],["initial",1,["values"]],["partialt",2,-2],["value",1,0]],"ask":"unique"}),
        ];
        let bs = certify(ps.clone())?;
        for (b, answer) in bs.iter().zip([
            j!([]),
            j!([0, 1]),
            j!([[10, 1], [8, 1], [-14, 1]]),
            j!([[2, 1], [-3, 1]]),
            j!([1, 1]),
            j!([]),
            j!([0, 1]),
        ]) {
            assert_eq!(b["answer"], answer);
        }
        let mut wrong = bs[4].clone();
        wrong["answer"] = j!([1, 2]);
        let c = verify::prepare(&ps[4], wrong, Judgment::Validity, 0)?;
        reject_lean(&c.code, &c.targets);
        let c = verify::prepare(&ps[2], bs[2].clone(), Judgment::Fidelity, 0)?;
        let altered = c.code.replacen(".partialt", ".partialx", 1);
        assert_ne!(altered, c.code);
        reject_lean(&altered, &c.targets);
        Ok(())
    }

    #[test]
    fn bounds() -> Result<()> {
        let eq = j!(["transport", ["values", 1], ["values"]]);
        let trace = j!(["initial", 0, ["values", 0, 1]]);
        for e in [
            j!(["pde"]),
            j!(["pde", trace, eq]),
            j!(["pde", ["transport", 1, 2], trace]),
            j!(["pde", eq, ["initial", 0]]),
            j!(["pde", eq, ["initial", 0, ["coefficients"]]]),
            j!(["pde", eq, ["initial", 0, ["values", ["neg"]]]]),
            j!(["pde", eq, trace, ["partialx", 0]]),
            j!(["pde", eq, trace, ["value", 0, 1, 2]]),
            j!(["pde", eq, trace, ["partialy", 0, 0]]),
            j!(["pde", eq, trace, ["partialt", 0, "bad"]]),
        ] {
            assert!(raw(&e).is_err(), "{e}");
        }
        let mut p = vec![j!("values")];
        p.extend(vec![j!(0); 16]);
        p.push(j!(1));
        let test = j!(["pde", eq, ["initial", 0, p], ["partialx", 3, 1]]);
        raw(&test)?;
        assert_eq!(
            values(&test)?,
            vec![Fraction::new((16 * 2i64.pow(15)).into(), 1.into())]
        );
        let huge = j!([
            "pde",
            ["transport", p, ["values"]],
            ["initial", 0, p],
            ["value", 0, 10i128.pow(30)]
        ]);
        assert!(propose(&j!({"where":huge,"ask":"all"})).is_err());
        p.push(j!(0));
        assert!(raw(&j!(["pde", eq, ["initial", 0, p]])).is_err());
        let mut qs = vec![j!("pde"), eq, trace];
        qs.extend(vec![j!(["partialt", 0, 0]); 16]);
        raw(&j!(qs))?;
        qs.push(j!(["value", 1, 1]));
        assert!(raw(&j!(qs)).is_err());
        Ok(())
    }
}
