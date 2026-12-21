use super::*;
use algebra::derivative;

pub(super) fn derivatives(args: &[V], vars: &mut V) -> Result<Vec<String>> {
    let Some(mut cs) = coefficients(&args[0])? else {
        return Ok(vec![]);
    };
    while cs.last().is_some_and(|c| c.0.is_zero()) {
        cs.pop();
    }
    let mut out = vec![];
    for q in &args[1..] {
        let (tag, _) = op(q)?;
        match tag {
            "differentiate" => {
                if let Some(x) = fractions::eval(&q[2])? {
                    out.push(format!(
                        "(x-({}))",
                        derivative(&cs, fixed(&q[1])?, &scalar(&x))
                    ));
                }
            }
            "tangent" => {
                if let (Some(a), Some(b)) = (fractions::eval(&q[1])?, fractions::eval(&q[2])?) {
                    let a = scalar(&a);
                    out.push(format!(
                        "(x-({})-({})*({}-{a}))",
                        derivative(&cs, 0, &a),
                        derivative(&cs, 1, &a),
                        scalar(&b)
                    ));
                }
            }
            "stationary" => {
                if cs.len() > 1 {
                    out.push(format!("(0*x+{})", derivative(&cs, 1, "x")));
                }
            }
            _ => {
                // For an extremum the first nonzero derivative has even order.
                // A reciprocal witness enforces strict sign without an epsilon.
                let at = if tag.ends_with("values") { "y" } else { "x" };
                let mut tests = vec![];
                if at == "y" {
                    tests.push(format!("(x-({}))^2", derivative(&cs, 0, at)));
                }
                for k in 1..cs.len() {
                    let v = derivative(&cs, k, at);
                    if k % 2 == 0 {
                        if at == "y" {
                            vars["y"] = j!("rational");
                        }
                        vars["z"] = j!("rational");
                        let sign = if tag.starts_with("min") { "1" } else { "(-1)" };
                        out.push(format!(
                            "({}+(z*max(0,{sign}*({v}))-1)^2+0*x)",
                            tests.join("+")
                        ));
                    }
                    tests.push(format!("({v})^2"));
                }
            }
        }
    }
    Ok(out)
}

pub(super) fn limits(qs: &[V]) -> Result<Vec<String>> {
    let mut out = vec![];
    'query: for q in qs {
        let Some(a) = fractions::eval(&q[1])? else {
            continue;
        };
        let mut branches = vec![];
        let sides = &op(q)?.1[1..];
        for (i, s) in sides.iter().enumerate() {
            if sides.len() == 2
                && ((q[0] == "leftlimit" && i == 1) || (q[0] == "rightlimit" && i == 0))
            {
                continue;
            }
            let (Some(p), Some(d)) = (if s[0] == "values" {
                (coefficients(s)?, Some(vec![unit()]))
            } else {
                (coefficients(&s[1])?, coefficients(&s[2])?)
            }) else {
                continue 'query;
            };
            // Cancel common powers of (t-a) one at a time. Test each
            // possible order, preserving both one-sided requirements.
            let scale = p.iter().chain(&d).fold(Z::one(), |s, c| s.lcm(&c.1))
                * a.1.pow(p.len().max(d.len()) as u32);
            let mut cases = vec![];
            let mut lower = vec![];
            for k in 0..d.len() {
                let num = derivative(&p, k, &scalar(&a));
                let den = derivative(&d, k, &scalar(&a));
                let prior = sum(lower.clone());
                cases.push(format!(
                    "({prior}+(x*({den})-({num}))^2+{})",
                    zero(&format!("{scale}*({den})"))
                ));
                lower.push(format!("({num})^2+({den})^2"));
            }
            if cases.is_empty() {
                continue 'query;
            }
            branches.push(format!("({})", cases.join("*")));
        }
        out.push(format!("({})", sum(branches)));
    }
    Ok(out)
}

fn polynomial(cs: &[Z]) -> String {
    format!(
        "({})",
        sum(cs
            .iter()
            .enumerate()
            .filter(|(_, c)| !c.is_zero())
            .map(|(i, c)| if i == 0 {
                lit(c)
            } else {
                format!("{}*x^{i}", lit(c))
            })
            .collect())
    )
}

pub(super) fn quotients(qs: &[V], vars: &mut V) -> Result<Vec<String>> {
    use crate::equations::{convolution, divisors, operands};
    let mut out = vec![];
    for q in qs {
        let (kind, cols) = operands(q)?;
        let Some(rows) = cols
            .iter()
            .map(|cs| {
                cs.iter()
                    .map(fractions::eval)
                    .collect::<Result<Option<Vec<_>>>>()
            })
            .collect::<Result<Option<Vec<_>>>>()?
        else {
            continue;
        };
        let scale = rows.iter().flatten().fold(Z::one(), |n, c| n.lcm(&c.1));
        let [a, b, c, d] = [0, 1, 2, 3].map(|i| {
            rows[i]
                .iter()
                .map(|v| &v.0 * (&scale / &v.1))
                .collect::<Vec<_>>()
        });
        let mut coeffs = vec![];
        convolution(&a, &d, false, &mut coeffs);
        convolution(&c, &b, true, &mut coeffs);
        if kind == "infinite" {
            let norm = |cs: &[Z]| sum(cs.iter().map(|c| format!("{}^2", lit(c))).collect());
            out.push(format!(
                "(x-{}*{}*{})",
                zero(&norm(&coeffs)),
                nonzero(&norm(&b)),
                nonzero(&norm(&d))
            ));
            continue;
        }
        let Some(low) = coeffs.iter().find(|c| !c.is_zero()) else {
            continue;
        };
        vars["y"] = j!("rational");
        let (a, b, c, d) = (
            polynomial(&a),
            polynomial(&b),
            polynomial(&c),
            polynomial(&d),
        );
        let mut tests = vec![format!("({a}*{d}-{c}*{b})^2"), format!("(y*{b}*{d}-1)^2")];
        if kind == "integral" {
            let g = coeffs.iter().fold(&scale * &scale, |g, c| g.gcd(c));
            let mut candidates = vec!["x".into()];
            for a in divisors(&(low / g), &mut 0)? {
                candidates.push(format!("(x^2-{a}^2)"))
            }
            tests.push(format!("({})^2", candidates.join("*")));
        }
        out.push(format!("({}+0*x)", sum(tests)));
    }
    Ok(out)
}

pub(super) fn piecewise(args: &[V]) -> Result<Vec<String>> {
    let (Some(a), Some(b)) = (fractions::eval(&args[0])?, fractions::eval(&args[1])?) else {
        return Ok(vec![]);
    };
    let mut knots = vec![];
    let mut scale = a.1.lcm(&b.1);
    for v in op(&args[2])?.1 {
        let Some(row) = coefficients(v)? else {
            return Ok(vec![]);
        };
        for f in &row {
            scale = scale.lcm(&f.1);
        }
        let [l, c, r] = if row.len() == 2 {
            [
                Fraction(-&row[0].0, row[0].1.clone()),
                row[1].clone(),
                row[0].clone(),
            ]
        } else {
            [row[0].clone(), row[1].clone(), row[2].clone()]
        };
        knots.push((l, c, r));
    }
    let lift = |f: Fraction| f.0 * (&scale / f.1);
    let (mut slope, mut intercept) = (lift(a), lift(b) * &scale);
    let mut jumps = Map::<Z, Z>::new();
    for (l, c, r) in knots {
        let (l, c, r) = (lift(l), lift(c), lift(r));
        slope += &l;
        intercept -= &l * &c;
        *jumps.entry(c).or_default() += r - l;
    }
    let mut out = vec![];
    for q in &args[3..] {
        let Some(y) = fractions::eval(&q[1])? else {
            continue;
        };
        let (mut m, mut b) = (slope.clone(), intercept.clone());
        let mut lo = None;
        let mut flats = vec![];
        let mut points = vec![];
        let tag = string(&q[0])?;
        for hi in jumps.keys().map(Some).chain([None]) {
            let offset = format!("({}*{}-{}^2*{})", lit(&b), y.1, scale, lit(&y.0));
            if m.is_zero() {
                if let ("starts", Some(c), _) | ("ends", _, Some(c)) = (tag, lo, hi) {
                    out.push(format!("((x*{scale}-{})^2+{offset}^2)", lit(c)));
                }
                if (tag != "lefttail" || lo.is_none()) && (tag != "righttail" || hi.is_none()) {
                    flats.push(nonzero(&offset))
                }
            } else if matches!(tag, "points" | "roots") {
                let mut tests = vec![format!("({}*{scale}*{}*x+{offset})^2", lit(&m), y.1)];
                if let Some(c) = lo {
                    tests.push(format!("min(0,x*{scale}-{})^2", lit(c)))
                }
                if let Some(c) = hi {
                    tests.push(format!("max(0,x*{scale}-{})^2", lit(c)))
                }
                points.push(format!("({})", sum(tests)));
            }
            if let Some(c) = hi {
                m += &jumps[c];
                b -= &jumps[c] * c;
            }
            lo = hi;
        }
        let absent = flats
            .into_iter()
            .fold("1".to_string(), |a, b| product(&a, &b));
        match tag {
            "points" => out.extend(points),
            "roots" if !points.is_empty() => out.push(format!("({}+1-{absent})", points.join("*"))),
            "flat" | "lefttail" | "righttail" => out.push(format!("(x-1+{absent})")),
            _ => (),
        }
    }
    Ok(out)
}

pub(super) fn divisors(qs: &[V]) -> Result<Vec<String>> {
    use crate::divisors::evaluate;
    let divides = |x: &Z, y: &Z| {
        if x.is_zero() {
            zero(&lit(y))
        } else {
            zero(&format!("mod({},{})", lit(y), x.abs()))
        }
    };
    let mut out = vec![];
    for q in qs {
        if let Ok((kind @ ("commondivisors" | "commonmultiples"), [a, n, vs @ ..])) = op(q) {
            let Some(start) = evaluate(a)? else { continue };
            let Some(xs) = vs
                .iter()
                .map(evaluate)
                .collect::<Result<Option<Vec<_>>>>()?
            else {
                continue;
            };
            for i in 0..fixed(n)? {
                let z = &start + i;
                let mut tests = vec![format!("(x-{})^2", lit(&z))];
                for x in &xs {
                    let ok = if kind == "commondivisors" {
                        divides(&z, x)
                    } else {
                        divides(x, &z)
                    };
                    tests.push(format!("(1-{ok})"));
                }
                out.push(format!("({})", sum(tests)));
            }
        } else if let Ok((kind @ ("gcd" | "lcm" | "coprime" | "divides" | "exactdiv"), [a, b])) =
            op(q)
        {
            let (Some(a), Some(b)) = (evaluate(a)?, evaluate(b)?) else {
                continue;
            };
            let x = lit(&a);
            let y = lit(&b);
            out.push(match kind {
                "exactdiv" if b.is_zero() => continue,
                "exactdiv" => format!("((x*{y}-{x})^2+1-{})", divides(&b, &a)),
                "divides" => format!("(x-{})", divides(&a, &b)),
                "coprime" => format!("(x-{})", zero(&format!("gcd({x},{y})-1"))),
                _ => format!("(x-{kind}({x},{y}))"),
            });
        } else if let Some(z) = evaluate(q)? {
            out.push(format!("(x-{})", lit(&z)));
        }
    }
    Ok(out)
}

pub(super) fn radicals(args: &[V]) -> Result<Vec<String>> {
    let Some(Fraction(num, den)) = fractions::eval(&args[0])?.filter(|x| !x.0.is_negative()) else {
        return Ok(vec![]);
    };
    let m = num * &den;
    let get = |v| crate::radicals::evaluate(v, &m, &den, 1);
    let mut out = vec![];
    for q in &args[1..] {
        let Some(mut v) = get(&q[1])? else { continue };
        if q[0] == "compare" {
            let Some(w) = get(&q[2])? else { continue };
            v = v.sum(w, true);
        }
        let (a, b, h) = (lit(&v.a), lit(&v.b), lit(&v.h));
        let norm = format!("({a}^2-{m}*{b}^2)");
        let sign = |z: &str| format!("min(1,max(-1,{z}))");
        out.push(match string(&q[0])? {
            "constant" => format!("(x*{h}-{a})"),
            "coefficient" => format!("(x*{h}-{b}*{den})"),
            "norm" => format!("(x*{h}^2-{norm})"),
            "trace" => format!("(x*{h}-2*{a})"),
            "value" => format!("(((x*{h}-{a})^2-{m}*{b}^2)^2+min(0,(x*{h}-{a})*{b})^2)"),
            _ => {
                let s = if m.is_zero() || v.b.is_zero() {
                    sign(&a)
                } else if v.a.is_zero() || v.a.signum() == v.b.signum() {
                    sign(&b)
                } else {
                    format!("{}*{}", sign(&a), sign(&norm))
                };
                format!("(x-{s})")
            }
        });
    }
    Ok(out)
}

pub(super) fn spectrum(args: &[V]) -> Result<Vec<String>> {
    let Some(p) = crate::spectrum::Plane::new([&args[0][1], &args[0][2]])? else {
        return Ok(vec![]);
    };
    let (a, b, c, d, s) = (lit(&p.a), lit(&p.b), lit(&p.c), lit(&p.d), &p.scale);
    let poly = |z: &str| format!("(({z}-{a})*({z}-{d})-{b}*{c})");
    let scalar = p.a == p.d && p.b.is_zero() && p.c.is_zero();
    let roots = p.roots();
    let mut out = vec![];
    for q in &args[1..] {
        let tag = string(&q[0])?;
        if tag == "eigenvalues" {
            out.push(poly(&format!("x*{s}")));
            continue;
        }
        if tag == "eigenpair" {
            let Some(v) = coefficients(q)? else { continue };
            let (u, w) = (&v[1].0 * &v[2].1, &v[2].0 * &v[1].1);
            let (u, w, t, h) = (lit(&u), lit(&w), lit(&v[0].0), &v[0].1);
            let test = zero(&format!(
                "(({a}*{u}+{b}*{w})*{h}-{s}*{t}*{u})^2+(({c}*{u}+{d}*{w})*{h}-{s}*{t}*{w})^2"
            ));
            out.push(format!("(x-{test}*{})", nonzero(&format!("{u}^2+{w}^2"))));
            continue;
        }
        if tag == "diagonalizable" {
            let disc = format!("(({a}-{d})^2+4*{b}*{c})");
            let r = ((&p.a - &p.d).pow(2) + Z::from(4) * &p.b * &p.c)
                .max(Z::zero())
                .sqrt();
            let repeated = zero(&format!("({a}-{d})^2+{b}^2+{c}^2"));
            out.push(format!(
                "(x-max({repeated},{}*{}))",
                zero(&format!("{disc}-{r}^2")),
                nonzero(&disc)
            ));
            continue;
        }
        let Some(r) = &roots else { continue };
        if tag == "eigenvector" {
            let Some(t) = fractions::eval(&q[1])? else {
                continue;
            };
            let z = t.0 * s;
            let col = p.vector(&(&z / &t.1));
            out.push(format!(
                "((x*{s}-{})^2+{}^2)",
                lit(&col[fixed(&q[2])?]),
                poly(&format!("({}/{})", lit(&z), t.1))
            ));
            continue;
        }
        if r[0] == r[1] && !scalar {
            continue;
        }
        if tag == "diagonal" {
            let f = if q[1] == 0 { "max" } else { "min" };
            out.push(format!(
                "({}^2+{f}(0,2*x*{s}-{a}-{d})^2)",
                poly(&format!("x*{s}"))
            ));
            continue;
        }
        let cols = if scalar {
            [[s.clone(), Z::zero()], [Z::zero(), s.clone()]]
        } else {
            [p.vector(&r[0]), p.vector(&r[1])]
        };
        let det = format!(
            "({}*{}-{}*{})",
            lit(&cols[0][0]),
            lit(&cols[1][1]),
            lit(&cols[0][1]),
            lit(&cols[1][0])
        );
        if tag == "basis" {
            let (i, j) = (fixed(&q[1])?, fixed(&q[2])?);
            out.push(format!("((x*{s}-{})^2+{})", lit(&cols[j][i]), zero(&det)));
        } else if let Some(t) = fractions::eval(&q[1])? {
            let Some(k) = r.iter().position(|v| v * &t.1 == &t.0 * s) else {
                continue;
            };
            let (i, j) = (fixed(&q[2])?, fixed(&q[3])?);
            if scalar {
                out.push(format!("(x-{})", zero(&format!("{i}-{j}"))));
                continue;
            }
            let sign = if k == j { "1" } else { "(-1)" };
            out.push(format!(
                "(x*{det}-{sign}*{}*{})",
                lit(&cols[k][i]),
                lit(&cols[1 - k][1 - j])
            ));
        }
    }
    Ok(out)
}
