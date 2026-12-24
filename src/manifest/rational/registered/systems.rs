use super::*;

const COORDS: [&str; 12] = ["a", "b", "c", "d", "e", "f", "g", "h", "j", "k", "l", "m"];

pub(super) fn triangular(e: &V, vars: &mut V) -> Result<Vec<String>> {
    let mut defined = true;
    let s = crate::polysys::parse(e, |v| {
        Ok(if let Some(x) = fractions::eval(v)? {
            scalar(&x)
        } else {
            defined = false;
            String::new()
        })
    })?;
    if !defined {
        return Ok(vec![]);
    }
    let poly = |p: &Vec<(String, Vec<u32>)>| {
        let mut terms = vec![];
        for (c, ks) in p {
            let mut t = c.clone();
            for (sym, &k) in COORDS.iter().zip(ks) {
                if k > 0 {
                    t += &format!("*{sym}^{k}");
                }
            }
            terms.push(t);
        }
        format!("({})", sum(terms))
    };
    let mut tests = vec![];
    for (row, v) in s.rows.iter().zip(COORDS) {
        vars[v] = j!("rational");
        let mut terms = vec![format!("{v}^{}", row.len())];
        for (k, c) in row.iter().enumerate() {
            terms.push(if k == 0 {
                poly(c)
            } else {
                format!("{}*{v}^{k}", poly(c))
            })
        }
        tests.push(format!("({})^2", sum(terms)));
    }
    for p in &s.zeros {
        tests.push(format!("{}^2", poly(p)));
    }
    tests.push(format!("(x-{})^2", poly(&s.image)));
    Ok(vec![format!("({})", sum(tests))])
}

// Nietslov's image reader names coordinates by single letters. A system
// expanded from a field extension continues past the twelfth; x is the
// image and i is reserved.
const MORE: [&str; 12] = ["n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "y", "z"];
fn coord(i: usize) -> String {
    COORDS
        .iter()
        .chain(&MORE)
        .nth(i)
        .map_or_else(|| format!("u{i}"), |s| (*s).to_owned())
}

pub(super) fn linear(args: &[V], vars: &mut V) -> Result<Vec<String>> {
    expanded(args, vars, 1)
}

// A system over an extension of degree `scale`, written over its base. Rank
// and nullity over the extension are those over the base divided by the
// degree.
fn expanded(args: &[V], vars: &mut V, scale: usize) -> Result<Vec<String>> {
    let n = fixed(&args[0])?;
    ensure!(n <= 24, "a manifest names at most 24 coordinates");
    let Some(rows) = op(&args[1])?
        .1
        .iter()
        .map(coefficients)
        .collect::<Result<Option<Vec<_>>>>()?
    else {
        return Ok(vec![]);
    };
    let mut reduced = rows.clone();
    let (pivots, rank) = crate::linsolve::reduce(&mut reduced, n)?;
    let norm = |row: &[Fraction]| sum(row.iter().map(|x| format!("{}^2", lit(&x.0))).collect());
    let rank_expr = format!(
        "({})",
        sum(reduced
            .iter()
            .map(|row| nonzero(&norm(&row[1..])))
            .collect())
    );
    let consistent = zero(&sum(reduced[rank..]
        .iter()
        .map(|r| format!("{}^2", lit(&r[0].0)))
        .collect()));
    let blocks = blocks(&reduced, n, scale, |x| lit(&x.0));
    let mut out = vec![];
    for q in &args[2..] {
        let tag = string(&q[0])?;
        let expr = match tag {
            "rank" if scale > 1 => blocks.clone(),
            "nullity" if scale > 1 => format!("{}-{blocks}", n / scale),
            "rank" => rank_expr.clone(),
            "nullity" => format!("{n}-{rank_expr}"),
            "consistent" => consistent.clone(),
            "determined" => format!("{consistent}*{}", zero(&format!("{n}-{rank_expr}"))),
            "isfree" => format!("1-{}", pivot(&reduced, fixed(&q[1])?, |x| lit(&x.0))),
            _ => {
                let j = fixed(&q[1])?;
                let kernel = tag == "kernel";
                if (kernel && pivots[j].is_some()) || (tag == "solution" && rank != n) {
                    continue;
                }
                let assign = if tag == "specified" {
                    let Some(xs) = coefficients(&q[2])? else {
                        continue;
                    };
                    Some(xs)
                } else {
                    None
                };
                let index = if kernel { fixed(&q[2])? } else { j };
                let mut tests = vec![format!("(x-{})^2", coord(index))];
                for (i, pivot) in pivots.iter().enumerate() {
                    vars[coord(i)] = j!("rational");
                    if pivot.is_none() {
                        let value = assign.as_ref().map_or_else(
                            || usize::from(kernel && j == i).to_string(),
                            |a| scalar(&a[i]),
                        );
                        tests.push(format!("({}-{value})^2", coord(i)));
                    }
                }
                for row in &rows {
                    let terms = sum(row[1..]
                        .iter()
                        .enumerate()
                        .map(|(i, a)| format!("{}*{}", scalar(a), coord(i)))
                        .collect());
                    let b = if kernel { "0".into() } else { scalar(&row[0]) };
                    tests.push(format!("({terms}-{b})^2"));
                }
                out.push(format!("({})", sum(tests)));
                continue;
            }
        };
        out.push(format!("(x-({expr}))"));
    }
    Ok(out)
}

// A system over a field of degree d over its base becomes a system over the
// base with d coordinates per unknown: coordinate p of a·r^k is the entry for
// unknown (j, k) in equation (i, p). Queries name the reported coordinate.
pub(super) fn field(e: &V, vars: &mut V) -> Result<Vec<String>> {
    use crate::exact::{self, Base};
    let s = crate::fieldsolve::parse(e)?;
    let (f, n) = (&s.field, s.width);
    let d = f.degree();
    let basis = |k: usize| {
        let mut x = f.int(&Z::zero());
        x[k] = Fraction(Z::one(), Z::one());
        x
    };
    let read = |v: &V| -> Result<Option<Vec<exact::Elem>>> {
        op(v)?.1.iter().map(|x| exact::eval(f, x)).collect()
    };
    let mut rows = vec![];
    for r in s.rows {
        let Some(xs) = read(r)? else {
            return Ok(vec![]);
        };
        for p in 0..d {
            let mut row = vec![xs[0][p].clone()];
            for a in &xs[1..] {
                for k in 0..d {
                    row.push(f.mul(a, &basis(k))[p].clone());
                }
            }
            rows.push(row);
        }
    }
    let at = |i: usize| j!(i * d + s.part);
    let mut queries = vec![];
    for q in s.queries {
        queries.push(match op(q)? {
            ("solution", [i]) => j!(["solution", at(fixed(i)?)]),
            ("particular", [i]) => j!(["particular", at(fixed(i)?)]),
            ("isfree", [i]) => j!(["isfree", fixed(i)? * d]),
            ("kernel", [j, i]) => j!(["kernel", fixed(j)? * d, at(fixed(i)?)]),
            ("specified", [i, v]) => {
                let values = match read(v)? {
                    Some(xs) => xs.iter().flatten().map(fraction).collect(),
                    None => vec![j!(["div", 1, 0]); n * d],
                };
                let mut tagged = vec![j!("values")];
                tagged.extend(values);
                j!(["specified", at(fixed(i)?), tagged])
            }
            _ => q.clone(),
        });
    }
    match &f.base {
        Base::Rationals => {
            let mut equations = vec![j!("equations")];
            for row in &rows {
                let mut tagged = vec![j!("equation")];
                tagged.extend(row.iter().map(fraction));
                equations.push(V::Array(tagged));
            }
            let mut args = vec![j!(n * d), V::Array(equations)];
            args.extend(queries);
            expanded(&args, vars, d)
        }
        Base::Modulo(p) => residues(n * d, rows, &queries, p, d, vars),
    }
}

// Whether column c leads a row of the reduced system [b | A].
fn pivot(reduced: &[Vec<Fraction>], c: usize, lit: impl Fn(&Fraction) -> String) -> String {
    let norm = |row: &[Fraction]| sum(row.iter().map(|x| format!("{}^2", lit(x))).collect());
    let tests = reduced
        .iter()
        .map(|r| format!("{}*{}", zero(&norm(&r[1..c + 1])), nonzero(&lit(&r[c + 1]))))
        .collect();
    format!("({})", sum(tests))
}

// Over an extension of degree d, the rank counts the unknowns whose first
// base coordinate leads a row: each such unknown leads d rows.
fn blocks(
    reduced: &[Vec<Fraction>],
    n: usize,
    d: usize,
    lit: impl Fn(&Fraction) -> String + Copy,
) -> String {
    format!(
        "({})",
        sum((0..n / d).map(|j| pivot(reduced, j * d, lit)).collect())
    )
}

fn fraction(x: &Fraction) -> V {
    if x.1.is_one() {
        value(&x.0)
    } else {
        j!(["div", value(&x.0), value(&x.1)])
    }
}

// Over the residues modulo p, each equation holds up to a multiple of p,
// carried by a bounded integer w. Nietslov's images need rational unknowns,
// so a product of linear factors confines each unknown to its integers.
// Rank, freedom and consistency count the nonzero rows of the reduced
// system, as over the rationals; Nietslov solves the congruences itself.
fn residues(
    n: usize,
    rows: Vec<Vec<Fraction>>,
    queries: &[V],
    p: &Z,
    scale: usize,
    vars: &mut V,
) -> Result<Vec<String>> {
    use crate::exact::{Base, Field};
    ensure!(n <= 24, "a manifest names at most 24 coordinates");
    let base = Field {
        base: Base::Modulo(p.clone()),
        modulus: None,
        evidence: vec![],
    };
    let mut reduced: Vec<Vec<_>> = rows
        .iter()
        .map(|r| r.iter().map(|x| vec![x.clone()]).collect())
        .collect();
    let (pivots, rank) = crate::fieldsolve::reduce(&base, &mut reduced, n);
    let reduced: Vec<Vec<Fraction>> = reduced
        .into_iter()
        .map(|r| r.into_iter().map(|x| x[0].clone()).collect())
        .collect();
    let norm = |row: &[Fraction]| sum(row.iter().map(|x| format!("{}^2", lit(&x.0))).collect());
    let rank_expr = format!(
        "({})",
        sum(reduced
            .iter()
            .map(|row| nonzero(&norm(&row[1..])))
            .collect())
    );
    let consistent = zero(&sum(reduced[rank..]
        .iter()
        .map(|r| format!("{}^2", lit(&r[0].0)))
        .collect()));
    let blocks = blocks(&reduced, n, scale, |x| lit(&x.0));
    let top = p - Z::one();
    // The integers 0..=k as the roots of one polynomial.
    let upto = |v: &str, k: &Z| -> Result<String> {
        let k = k.to_usize().context("modulus too large for a manifest")?;
        ensure!(k < 100_000, "modulus too large for a manifest");
        Ok(format!(
            "({})",
            (0..=k)
                .map(|m| format!("({v}-{m})"))
                .collect::<Vec<_>>()
                .join("*")
        ))
    };
    let mut out = vec![];
    let mut bytes = 0;
    for q in queries {
        let tag = string(&q[0])?;
        let expr = match tag {
            "rank" => blocks.clone(),
            "nullity" => format!("{}-{blocks}", n / scale),
            "consistent" => consistent.clone(),
            "determined" => format!("{consistent}*{}", zero(&format!("{n}-{rank_expr}"))),
            "isfree" => format!("1-{}", pivot(&reduced, fixed(&q[1])?, |x| lit(&x.0))),
            _ => {
                let j = fixed(&q[1])?;
                let kernel = tag == "kernel";
                if (kernel && pivots[j].is_some()) || (tag == "solution" && rank != n) {
                    continue;
                }
                let assign = if tag == "specified" {
                    let Some(xs) = coefficients(&q[2])? else {
                        continue;
                    };
                    Some(xs)
                } else {
                    None
                };
                let index = if kernel { fixed(&q[2])? } else { j };
                let mut tests = vec![format!("(x-{})^2", coord(index))];
                for (i, pivot) in pivots.iter().enumerate() {
                    vars[coord(i)] = j!("rational");
                    tests.push(format!("{}^2", upto(&coord(i), &top)?));
                    if pivot.is_none() {
                        let value = assign.as_ref().map_or_else(
                            || usize::from(kernel && j == i).to_string(),
                            |a| lit(&a[i].0),
                        );
                        tests.push(format!("({}-{value})^2", coord(i)));
                    }
                }
                for row in &rows {
                    let terms = sum(row[1..]
                        .iter()
                        .enumerate()
                        .map(|(i, a)| format!("{}*{}", lit(&a.0), coord(i)))
                        .collect());
                    let b = if kernel { Z::zero() } else { row[0].0.clone() };
                    let reach: Z = row[1..].iter().map(|a| &a.0 * &top).sum();
                    // The left side lies in 0..reach, so it exceeds b by one of
                    // the multiples 0, p, …, (reach/p)·p.
                    let offset = format!("({terms}-{})/{}", lit(&b), lit(p));
                    tests.push(format!("{}^2", upto(&offset, &(reach / p))?));
                }
                let factor = format!("({})", sum(tests));
                bytes += factor.len();
                ensure!(bytes <= 1_900_000, "residue image exceeds manifest limits");
                out.push(factor);
                continue;
            }
        };
        out.push(format!("(x-({expr}))"));
    }
    Ok(out)
}

pub(super) fn subspaces(e: &V) -> Result<Vec<String>> {
    use crate::subspaces::{Row, dot, span};
    let (n, vs, qs) = span(e)?;
    let mut basis = vec![];
    let mut directions = vec![];
    let mut rank = vec![];
    let norm = |r: &Row| sum(r.xs.iter().map(|z| format!("{}^2", lit(z))).collect());
    for v in vs {
        let Some(row) = Row::read(v, n)? else {
            return Ok(vec![]);
        };
        let r = row.residual(&basis)?;
        rank.push(nonzero(&norm(&r)));
        if !r.zero() {
            directions.push(row);
            basis.push(r)
        }
    }
    let project = |x: &Row, bs: &[Row], i: usize| {
        let mut terms = vec![];
        for b in bs {
            terms.push(format!(
                "{}*{}/{}",
                lit(&b.xs[i]),
                lit(&dot(&x.xs, &b.xs)),
                dot(&b.xs, &b.xs)
            ));
        }
        format!("({})", sum(terms))
    };
    let mut out = vec![];
    let rank = sum(rank);
    for q in qs {
        let tag = string(&q[0])?;
        let text = match tag {
            "dimension" => rank.clone(),
            "independent" => zero(&format!("{}-({rank})", vs.len())),
            "basis" => {
                let (k, i) = (fixed(&q[1])?, fixed(&q[2])?);
                let Some(x) = directions.get(k) else { continue };
                format!(
                    "({}-{})/{}",
                    lit(&x.xs[i]),
                    project(x, &basis[..k], i),
                    x.den
                )
            }
            _ => {
                let Some(x) = Row::read(&q[1], n)? else {
                    continue;
                };
                let res = |i: usize| format!("({}-{})", lit(&x.xs[i]), project(&x, &basis, i));
                match tag {
                    "perpendicular" => zero(&sum(basis
                        .iter()
                        .map(|b| {
                            format!(
                                "({})^2",
                                sum(b
                                    .xs
                                    .iter()
                                    .zip(&x.xs)
                                    .map(|(a, b)| format!("{}*{}", lit(a), lit(b)))
                                    .collect())
                            )
                        })
                        .collect())),
                    "contains" => {
                        let r = x.residual(&basis)?;
                        zero(&norm(&r))
                    }
                    "distancesq" => format!(
                        "({})/{}^2",
                        sum((0..n).map(|i| format!("{}^2", res(i))).collect()),
                        x.den
                    ),
                    "residual" => format!("{}/{}", res(fixed(&q[2])?), x.den),
                    _ => format!("{}/{}", project(&x, &basis, fixed(&q[2])?), x.den),
                }
            }
        };
        out.push(expression(text));
    }
    image_factors(out)
}

pub(super) fn conics(args: &[V]) -> Result<Vec<String>> {
    use crate::nonlinear::{integer_term, residual, roots};
    let ints = |v: &V| {
        op(v)?
            .1
            .iter()
            .map(integer_term)
            .collect::<Result<Option<Vec<_>>>>()
    };
    let Some(level) = ints(&args[0])? else {
        return Ok(vec![]);
    };
    let m = &level[0];
    let levels = if level.len() == 2 {
        vec![level[1].clone()]
    } else {
        roots(Z::one(), level[1].clone(), -&level[2])
    };
    let mut rows: Vec<[Z; 6]> = vec![];
    for row in op(&args[1])?.1 {
        let Some(cs) = ints(row)? else {
            return Ok(vec![]);
        };
        rows.push(
            cs.try_into()
                .map_err(|_| anyhow::anyhow!("invalid conic"))?,
        );
    }
    let row_test = |u: &str, v: &str| {
        let mut tests = vec![];
        for r in &rows {
            let [a, b, c, d, e, f] = r.each_ref().map(lit);
            tests.push(format!(
                "(({a}*{u}+{b}*{v}+{d})*{u}+({c}*{v}+{e})*{v}-{f})^2"
            ));
        }
        zero(&sum(tests))
    };
    let mut possible = vec![];
    let mut infinite = vec![];
    for t in &levels {
        let mut ids = vec![];
        let mut pivot: Option<(Z, Z, Z)> = None;
        for r in &rows {
            let at = |u: Z| residual(r, &u, &(t - m * &u));
            let (l, c, r) = (at(-Z::one()), at(Z::zero()), at(Z::one()));
            ids.push(format!("{}^2+{}^2+{}^2", lit(&l), lit(&c), lit(&r)));
            if pivot.is_none() && !(l.is_zero() && c.is_zero() && r.is_zero()) {
                pivot = Some(((&l + &r) / 2 - &c, (r - l) / 2, c));
            }
        }
        infinite.push(zero(&sum(ids)));
        let Some((a, b, c)) = pivot else { continue };
        // Restrict to the line. An integer root needs an exact square
        // discriminant and exact division. Keep all conics in each test.
        let mut candidates = vec![];
        if a.is_zero() {
            if !b.is_zero() {
                candidates.push((-c, b));
            }
        } else {
            let d = &b * &b - Z::from(4) * &a * &c;
            let root = d.max(Z::zero()).sqrt();
            candidates.push((&root - &b, &a * 2));
            if !root.is_zero() {
                candidates.push((-root - b, a * 2));
            }
        }
        for (n, d) in candidates {
            let u = lit(&(&n / &d));
            let v = format!("({}-{}*{u})", lit(t), lit(m));
            let ok = format!(
                "({}*{})",
                zero(&format!("{}*{u}-{}", lit(&d), lit(&n))),
                row_test(&u, &v)
            );
            possible.push((u, v, ok));
        }
    }
    let finite = zero(&sum(infinite));
    let mut out = vec![];
    for q in &args[2..] {
        match string(&q[0])? {
            "pairs" => out.push(format!(
                "((x-({}))^2+1-{finite})",
                sum(possible.iter().map(|v| v.2.clone()).collect())
            )),
            "infinite" => out.push(format!("(x-1+{finite})")),
            "contains" => {
                let Some(xs) = ints(q)? else { continue };
                let (u, v) = (lit(&xs[0]), lit(&xs[1]));
                let level = sum(levels
                    .iter()
                    .map(|t| zero(&format!("{}*{u}+{v}-{}", lit(m), lit(t))))
                    .collect());
                out.push(format!("(x-({level})*{})", row_test(&u, &v)));
            }
            _ => {
                let Some(cs) = coefficients(q)? else { continue };
                for (u, v, ok) in &possible {
                    out.push(format!(
                        "((x-{}*{u}-{}*{v}-{})^2+1-{finite}*{ok})",
                        scalar(&cs[0]),
                        scalar(&cs[1]),
                        scalar(&cs[2])
                    ));
                }
            }
        }
    }
    Ok(out)
}

pub(super) fn rotations(args: &[V]) -> Result<Vec<String>> {
    use crate::rotations::Phase;
    let Some(xs) = coefficients(&args[0])? else {
        return Ok(vec![]);
    };
    let (lo, hi) = (&xs[0], &xs[1]);
    if lo > hi {
        return Ok(vec![]);
    }
    let mut phases = vec![];
    for q in &args[1..] {
        let (Some(a), Some(b)) = (Phase::parse(&q[1])?, Phase::parse(&q[2])?) else {
            return Ok(vec![]);
        };
        phases.push((a, b));
    }
    let (u, v) = &phases[0];
    let d = &u.offset.1 * &v.offset.1;
    let (b, c) = (&u.offset.0 * &v.offset.1, &v.offset.0 * &u.offset.1);
    let kind = string(&args[0][0])?;
    let mut out = vec![];
    for (a, b) in [
        ((&u.rate.0 - &v.rate.0) * &d, &b - &c),
        ((&u.rate.0 + &v.rate.0) * &d, b + c),
    ] {
        let (l, r) = if a.is_positive() { (lo, hi) } else { (hi, lo) };
        let mut k = (&a * &l.0 + &b * &l.1).div_ceil(&(&d * &l.1));
        let last = (&a * &r.0 + &b * &r.1).div_floor(&(&d * &r.1));
        while k <= last {
            let n = &k * &d - &b;
            let mut tests = vec![format!("({}*x+{}-{}*{d})^2", lit(&a), lit(&b), lit(&k))];
            for (p, open) in [
                (lo, matches!(kind, "leftopen" | "open")),
                (hi, matches!(kind, "rightopen" | "open")),
            ] {
                if open {
                    tests.push(zero(&format!(
                        "{}*{}-{}*{}",
                        lit(&n),
                        p.1,
                        lit(&a),
                        lit(&p.0)
                    )))
                }
            }
            for (u, v) in &phases[1..] {
                let angle = |p: &Phase| {
                    let den = &p.rate.1 * &a;
                    let num = &p.rate.0 * &n * &p.offset.1 + &p.offset.0 * &den;
                    (num, den * &p.offset.1)
                };
                let ((s, t), (m, h)) = (angle(u), angle(v));
                let modulus = (&t * &h).abs();
                let (g, w) = (lit(&(s * h)), lit(&(m * t)));
                tests.push(format!("(mod({g}-{w},{modulus})*mod({g}+{w},{modulus}))^2"));
            }
            out.push(format!("({})", sum(tests)));
            k += 1;
        }
    }
    Ok(out)
}
