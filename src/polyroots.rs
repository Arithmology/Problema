//! All rational or integer roots. Check reduced signed divisor pairs by
//! summing monomials with a common denominator. Lean uses Horner evaluation.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined polynomial results. Coefficients start with the constant term. rational and integral list all roots over the rationals and integers respectively. These lists are undefined for the zero polynomial. infinite gives 1 for infinitely many roots in either domain and 0 otherwise. Every query requires all coefficients to be defined.";
pub(crate) const OPERATORS: &[&str] = &["polyroots", "rational", "integral", "infinite"];

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("polyroots", qs) = op(e)? else {
        bail!("expected polynomial roots")
    };
    ensure!(qs.len() <= 16, "at most 16 polynomial queries");
    let mut nodes = 0;
    let queries = collect(qs.iter().map(|q| {
        let (kind @ ("rational" | "integral" | "infinite"), [p]) = op(q)? else {
            bail!("expected a polynomial root query")
        };
        let ("values", cs) = op(p)? else {
            bail!("expected ascending coefficients")
        };
        ensure!(cs.len() <= 33, "degree above 32");
        let ts = collect(cs.iter().map(|c| fractions::term(c, 1, &mut nodes)))?;
        Ok(format!(
            "(.{kind}, [{}].map Fraction.Term.eval)",
            ts.join(", ")
        ))
    }))?;
    Ok(format!("(PolynomialRoot.solve [{}])", queries.join(", ")))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let ("polyroots", queries) = op(e)? else {
        bail!("expected polynomial roots")
    };
    let mut rows = vec![];
    for q in queries {
        let (kind, p) = match op(q)? {
            ("rational", [p]) => (".rational", p),
            ("integral", [p]) => (".integral", p),
            ("infinite", [p]) => (".infinite", p),
            _ => bail!("invalid polynomial query"),
        };
        rows.push(format!("({kind}, {})", reference::column(p, "values")?));
    }
    Ok(format!("(PolynomialRoot.reading [{}])", rows.join(", ")))
}

pub(crate) fn divisors(c: &Z, trials: &mut usize) -> Result<Vec<u32>> {
    let n = c.abs().to_u32().context("root divisor search too large")?;
    let limit = n.isqrt();
    *trials += limit as usize;
    ensure!(*trials <= 256, "root divisor search exceeds 256 trials");
    let mut ds = vec![];
    for d in 1..=limit {
        if n.is_multiple_of(d) {
            ds.push(d);
            if n / d != d {
                ds.push(n / d);
            }
        }
    }
    Ok(ds)
}

// Using the original order of the coefficients, separate even and odd
// terms to test both signs with a single power sum.
fn test(cs: &[Z], a: u32, b: u32, out: &mut Vec<Option<Fraction>>) {
    let mut even = Z::zero();
    let mut odd = Z::zero();
    for (i, c) in cs.iter().enumerate() {
        let power = Z::from(a).pow(i as u32) * Z::from(b).pow((cs.len() - 1 - i) as u32);
        if i.is_multiple_of(2) {
            even += c * power;
        } else {
            odd += c * power;
        }
    }
    if (&even + &odd).is_zero() {
        out.push(Some(Fraction(a.into(), b.into())));
    }
    if even == odd {
        out.push(Some(Fraction(-Z::from(a), b.into())));
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let mut out = vec![];
    let mut trials = 0;
    let mut work = 0;
    for q in op(e)?.1 {
        let (kind, [p]) = op(q)? else {
            bail!("missing polynomial")
        };
        let row: Option<Vec<_>> = op(p)?
            .1
            .iter()
            .map(fractions::eval)
            .collect::<Result<_>>()?;
        let Some(row) = row else { continue };
        let d = row.iter().fold(Z::one(), |d, c| d.lcm(&c.1));
        let cs: Vec<_> = row.iter().map(|c| &c.0 * (&d / &c.1)).collect();
        let low = cs.iter().find(|c| !c.is_zero());
        if kind == "infinite" {
            out.push(Some(Fraction(Z::from(low.is_none()), Z::one())));
            continue;
        }
        let Some(low) = low else { continue };
        let nums = divisors(low, &mut trials)?;
        let dens = if kind == "integral" {
            vec![1]
        } else {
            let high = cs
                .iter()
                .rfind(|c| !c.is_zero())
                .context("zero polynomial")?;
            divisors(high, &mut trials)?
        };
        work += (1 + 2 * nums.len() * dens.len()) * cs.len();
        ensure!(work <= 1024, "root evaluation exceeds 1024 terms");
        if cs[0].is_zero() {
            out.push(Some(Fraction(Z::zero(), Z::one())));
        }
        for a in nums {
            for &b in &dens {
                if a.gcd(&b) == 1 {
                    test(&cs, a, b, &mut out);
                }
            }
        }
    }
    Ok(out)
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
    fn direct_enumeration() -> Result<()> {
        // All polynomials through degree four with coefficients in [-2,2].
        // Test a fixed grid of fractions without generating divisor pairs.
        for code in 0..5_i32.pow(5) {
            let cs = (0..5)
                .map(|i| (code / 5_i32.pow(i)) % 5 - 2)
                .collect::<Vec<_>>();
            let mut row = vec![j!("values")];
            row.extend(cs.iter().map(|c| j!(c)));
            for domain in ["integral", "rational"] {
                let mut expected = Set::new();
                if cs.iter().any(|&c| c != 0) {
                    let limit = if domain == "integral" { 1 } else { 2 };
                    for den in 1_i32..=limit {
                        for num in -2_i32..=2 {
                            let s = cs
                                .iter()
                                .rev()
                                .fold((0, 1), |(v, d), c| (c * d + v * num, d * den));
                            if s.0 == 0 {
                                expected.insert(Fraction::new(num.into(), den.into()).unwrap());
                            }
                        }
                    }
                }
                let e = j!(["polyroots", [domain, row]]);
                let actual = values(&e)?.into_iter().flatten().collect::<Vec<_>>();
                assert_eq!(actual.len(), expected.len(), "{e}");
                assert_eq!(actual.into_iter().collect::<Set<_>>(), expected, "{e}");
            }
        }
        Ok(())
    }

    #[test]
    fn certificates() -> Result<()> {
        // (3x−2)(2x+3)(x²−1) / 5 has four rational roots, two integral.
        let p = j!([
            "values",
            ["div", 6, 5],
            -1,
            ["div", -12, 5],
            1,
            ["div", 6, 5]
        ]);
        let ps = vec![
            j!({"where":["polyroots",["rational",p]],"ask":"all"}),
            j!({"where":["polyroots",["integral",p]],"ask":"count"}),
            j!({"where":["polyroots",["infinite",["values",0,0]],["infinite",["values"]]],"ask":"unique"}),
            j!({"where":["polyroots",["rational",["values",0,0]],["integral",["values"]]],"ask":"all"}),
            j!({"where":["polyroots",["infinite",["values",1,0,1]],["infinite",["values",["div",0,0]]]],"ask":"unique"}),
            j!({"where":["polyroots",["rational",["values",0,0,-1,2,0]],["integral",["values",-1,1]],["rational",["values",["div",1,0]]]],"ask":"all"}),
        ];
        let bs = certify(ps.clone())?;
        assert_eq!(bs[0]["answer"], j!([[1, 1], [-1, 1], [2, 3], [-3, 2]]));
        assert_eq!(bs[1]["answer"], 2);
        assert_eq!(bs[2]["answer"], j!([1, 1]));
        assert_eq!(bs[3]["answer"], j!([]));
        assert_eq!(bs[4]["answer"], j!([0, 1]));
        assert_eq!(bs[5]["answer"], j!([[0, 1], [1, 2], [1, 1]]));
        let mut wrong = bs[1].clone();
        wrong["answer"] = j!(4);
        let c = verify::prepare(&ps[1], wrong, Judgment::Validity, 0)?;
        reject_lean(&c.code, &c.targets);
        let c = verify::prepare(&ps[1], bs[1].clone(), Judgment::Fidelity, 0)?;
        let altered = c.code.replacen(".integral", ".rational", 1);
        assert_ne!(altered, c.code);
        reject_lean(&altered, &c.targets);
        Ok(())
    }

    #[test]
    fn sizes_and_shapes() -> Result<()> {
        let problems = family::expand(&example("polyroots"))?;
        for (i, n) in [0, 1, 2].into_iter().enumerate() {
            assert_eq!(propose(&problems[8 * i + 3])?["answer"], n);
        }
        for q in [
            j!(["rational"]),
            j!(["rational", ["values", 1], ["values", 2]]),
            j!(["integral", ["other"]]),
            j!(["real", ["values", 1]]),
            j!(["infinite", ["values", "invalid"]]),
            j!(["rational", ["values", ["mul", 3]]]),
            j!(["integral", ["values", -66049, 1]]),
            j!(["rational", ["values", 360, 0, 0, -360]]),
            j!(["rational", ["values", ["div", 1, 10_i128.pow(30)], 1]]),
        ] {
            assert!(
                propose(&j!({"where":["polyroots",q],"ask":"one"})).is_err(),
                "{q}"
            );
        }
        let mut long = vec![j!("values"), j!(-1)];
        long.extend(vec![j!(0); 31]);
        long.push(j!(1));
        let e = j!(["polyroots", ["rational", long]]);
        raw(&e)?;
        assert_eq!(values(&e)?.len(), 2);
        long.push(j!(0));
        assert!(raw(&j!(["polyroots", ["rational", long]])).is_err());
        let mut e = j!(["polyroots"]);
        for _ in 0..17 {
            e.as_array_mut().unwrap().push(j!(["infinite", ["values"]]));
        }
        assert!(raw(&e).is_err());
        let e = j!(["polyroots", ["integral", ["values", -65536, 1]]]);
        assert_eq!(values(&e)?, vec![Some(Fraction(65536.into(), 1.into()))]);
        Ok(())
    }
}
