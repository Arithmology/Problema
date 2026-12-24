use super::*;

fn entry(row: &[Fraction], i: usize) -> String {
    row.get(i).map_or_else(|| "0".into(), scalar)
}
fn same(a: &Fraction, b: &Fraction) -> String {
    zero(&format!(
        "{}-{}",
        number_text(&value(&a.0 * &b.1)),
        number_text(&value(&b.0 * &a.1))
    ))
}
fn identical<K: Ord>(a: &Map<K, Fraction>, b: &Map<K, Fraction>) -> String {
    if a.keys().ne(b.keys()) {
        return "0".into();
    }
    a.values()
        .zip(b.values())
        .map(|(x, y)| same(x, y))
        .fold("1".to_string(), |a, b| product(&a, &b))
}

// Keep the last convolution in the declaration. Even for a high series
// index, only the lower-order prefix is needed for a division recurrence.
pub(super) fn generating(args: &[V]) -> Result<Vec<String>> {
    use crate::generating::evaluate;
    let expr = &args[0];
    let (tag, xs) = op(expr)?;
    let mut out = vec![];
    for v in op(&args[1])?.1 {
        let i = fixed(v)?;
        let n = i + 1;
        let s = match tag {
            "series" => {
                let Some(row) = coefficients(expr)? else {
                    return Ok(vec![]);
                };
                entry(&row, i)
            }
            "pow" if xs[1] == 0 => {
                if evaluate(&xs[0], 1)?.is_none() {
                    return Ok(vec![]);
                }
                usize::from(i == 0).to_string()
            }
            _ => {
                let Some(a) = evaluate(&xs[0], n)? else {
                    return Ok(vec![]);
                };
                let right = if tag == "pow" {
                    j!(["pow", xs[0], fixed(&xs[1])? - 1])
                } else {
                    xs[1].clone()
                };
                let Some(b) = evaluate(&right, n)? else {
                    return Ok(vec![]);
                };
                match tag {
                    "add" => format!("{}+{}", scalar(&a[i]), scalar(&b[i])),
                    "sub" => format!("{}-{}", scalar(&a[i]), scalar(&b[i])),
                    "div" => {
                        if b[0].0.is_zero() {
                            return Ok(vec![]);
                        }
                        let Some(prev) = evaluate(expr, i.max(1))? else {
                            return Ok(vec![]);
                        };
                        let terms = sum((1..=i)
                            .filter(|&j| !b[j].0.is_zero())
                            .map(|j| format!("{}*{}", scalar(&b[j]), scalar(&prev[i - j])))
                            .collect());
                        format!("({}-({terms}))/{}", scalar(&a[i]), scalar(&b[0]))
                    }
                    _ => sum((0..n)
                        .map(|j| format!("{}*{}", scalar(&a[j]), scalar(&b[i - j])))
                        .collect()),
                }
            }
        };
        out.push(expression(s))
    }
    image_factors(out)
}

pub(super) fn polynomial(args: &[V]) -> Result<Vec<String>> {
    use crate::polynomial::expand;
    let n = fixed(&args[0])?;
    let p = &args[1];
    let Some(table) = expand(p, n)? else {
        return Ok(vec![]);
    };
    let coeff = |key: &Vec<usize>| -> Result<String> {
        let at = |e| -> Result<String> {
            let row = expand(e, n)?.context("undefined polynomial")?;
            Ok(row.get(key).map_or_else(|| "0".into(), scalar))
        };
        Ok(match op(p) {
            Ok(("neg", [v])) => format!("0-{}", at(v)?),
            Ok((tag @ ("add" | "sub"), [a, b])) => format!(
                "{}{}{}",
                at(a)?,
                if tag == "add" { "+" } else { "-" },
                at(b)?
            ),
            Ok((tag @ ("mul" | "pow"), [a, b])) if tag == "mul" || b != 0 => {
                let (l, r) = if tag == "pow" {
                    let k = fixed(b)?;
                    (j!(["pow", a, k / 2]), j!(["pow", a, k - k / 2]))
                } else {
                    (a.clone(), b.clone())
                };
                let a = expand(&l, n)?.context("undefined polynomial")?;
                let b = expand(&r, n)?.context("undefined polynomial")?;
                let mut terms = vec![];
                for (idx, c) in &a {
                    let Some(rest) = key
                        .iter()
                        .zip(idx)
                        .map(|(i, j)| i.checked_sub(*j))
                        .collect::<Option<Vec<_>>>()
                    else {
                        continue;
                    };
                    if let Some(v) = b.get(&rest) {
                        terms.push(format!("{}*{}", scalar(c), scalar(v)));
                    }
                }
                sum(terms)
            }
            _ => at(p)?,
        })
    };
    let mut out = vec![];
    for q in &args[2..] {
        match op(q)? {
            ("identity", [x]) => {
                if let Some(row) = expand(x, n)? {
                    out.push(expression(identical(&table, &row)))
                }
            }
            ("evaluate", _) => {
                let Some(pt) = coefficients(q)? else { continue };
                let mut terms = vec![];
                for (k, c) in &table {
                    let mut term = scalar(c);
                    for (i, &j) in k.iter().enumerate() {
                        if j > 0 {
                            term += &format!("*{}^{j}", scalar(&pt[i]))
                        }
                    }
                    terms.push(term)
                }
                out.push(expression(sum(terms)));
            }
            ("coefficient", xs) => out.push(expression(coeff(&collect(xs.iter().map(fixed))?)?)),
            ("coefficients", _) => {
                for key in table.keys() {
                    out.push(expression(coeff(key)?))
                }
            }
            _ => bail!("unknown polynomial coefficient query"),
        }
    }
    image_factors(out)
}

pub(super) fn trigpoly(args: &[V]) -> Result<Vec<String>> {
    use crate::trigpoly::{add, expand, mul, neg, whole};
    let n = fixed(&args[0])?;
    let Some(table) = expand(&args[1], n)? else {
        return Ok(vec![]);
    };
    let mut out = vec![];
    'query: for q in &args[2..] {
        let (tag, items) = op(q)?;
        if tag == "evaluate" {
            let mut points = vec![];
            for x in items {
                let Some(v) = coefficients(x)? else {
                    continue 'query;
                };
                if add(&mul(&v[0], &v[0]), &mul(&v[1], &v[1])) != unit() {
                    continue 'query;
                }
                points.push(v)
            }
            let mut terms = vec![];
            for ((sine, k), v) in &table {
                let (mut a, mut b) = (unit(), whole(0));
                for (freq, pt) in k.iter().zip(&points) {
                    let c = &pt[0];
                    let s = if *freq < 0 {
                        neg(&pt[1])
                    } else {
                        pt[1].clone()
                    };
                    for _ in 0..freq.abs() {
                        (a, b) = (
                            add(&mul(&a, c), &neg(&mul(&b, &s))),
                            add(&mul(&b, c), &mul(&a, &s)),
                        );
                    }
                }
                terms.push(format!(
                    "{}*{}",
                    scalar(v),
                    scalar(if *sine { &b } else { &a })
                ))
            }
            out.push(expression(sum(terms)))
        } else if let Some(mut other) = expand(&q[1], n)? {
            if tag == "identity" {
                out.push(expression(identical(&table, &other)))
            } else {
                let mut src = table.clone();
                let dc = (false, vec![0; n]);
                let a = src.remove(&dc).unwrap_or_else(|| whole(0));
                let b = other.remove(&dc).unwrap_or_else(|| whole(0));
                out.push(Q(
                    format!("({}-{})", scalar(&a), scalar(&b)),
                    identical(&src, &other),
                ));
            }
        }
    }
    image_factors(out)
}

fn minor(a: &[Vec<Fraction>], i: usize, j: usize) -> Result<String> {
    let mut m = a.to_vec();
    m.remove(i);
    for row in &mut m {
        row.remove(j);
    }
    let v = if m.is_empty() {
        unit()
    } else {
        crate::matrices::eliminate(m)?.0
    };
    Ok(if (i + j).is_multiple_of(2) {
        scalar(&v)
    } else {
        format!("(0-{})", scalar(&v))
    })
}
fn determinant(a: &[Vec<Fraction>]) -> Result<String> {
    Ok(format!(
        "({})",
        sum(collect(a[0].iter().enumerate().map(|(j, x)| Ok(format!(
            "{}*{}",
            scalar(x),
            minor(a, 0, j)?
        ))))?)
    ))
}
pub(super) fn matrices(qs: &[V]) -> Result<Vec<String>> {
    use crate::matrices::evaluate;
    let mut out = vec![];
    for q in qs {
        let p = &q[1];
        let (kind, items) = op(p)?;
        let Some(m) = evaluate(p)? else { continue };
        if q[0] == "determinant" {
            out.push(expression(determinant(&m)?));
            continue;
        }
        if q[0] == "trace" {
            out.push(expression(sum(m
                .iter()
                .enumerate()
                .map(|(i, row)| scalar(&row[i]))
                .collect())));
            continue;
        }
        let grid = |x: &V| evaluate(x)?.context("undefined matrix");
        let at = |i: usize, j: usize| -> Result<String> {
            Ok(match kind {
                "inverse" => {
                    let a = grid(&items[0])?;
                    format!("{}/{}", minor(&a, j, i)?, determinant(&a)?)
                }
                "scale" => format!(
                    "{}*{}",
                    scalar(&fractions::eval(&p[1])?.context("missing scale")?),
                    scalar(&grid(&p[2])?[i][j])
                ),
                "add" | "sub" => format!(
                    "{}{}{}",
                    scalar(&grid(&p[1])?[i][j]),
                    if kind == "add" { "+" } else { "-" },
                    scalar(&grid(&p[2])?[i][j])
                ),
                "mul" | "power" if kind == "mul" || p[2] != 0 => {
                    let (a, b) = if kind == "power" {
                        let k = fixed(&p[2])?;
                        (
                            grid(&j!(["power", p[1], k / 2]))?,
                            grid(&j!(["power", p[1], k - k / 2]))?,
                        )
                    } else {
                        (grid(&p[1])?, grid(&p[2])?)
                    };
                    sum(a[i]
                        .iter()
                        .zip(&b)
                        .map(|(x, y)| format!("{}*{}", scalar(x), scalar(&y[j])))
                        .collect())
                }
                _ => scalar(&m[i][j]),
            })
        };
        if q[0] == "entry" {
            out.push(expression(at(fixed(&q[2])?, fixed(&q[3])?)?))
        } else {
            for (i, r) in m.iter().enumerate() {
                for j in 0..r.len() {
                    out.push(expression(at(i, j)?))
                }
            }
        }
    }
    image_factors(out)
}

pub(super) fn factors_of(args: &[V]) -> Result<Vec<String>> {
    use crate::factors::{divide, multiply, polynomial};
    let Some(p) = polynomial(&args[0])? else {
        return Ok(vec![]);
    };
    let mut out = vec![];
    'qs: for q in &args[1..] {
        let (tag, items) = op(q)?;
        let text = match tag {
            "reconstruct" => {
                let mut prod = vec![unit()];
                for t in items.iter().rev() {
                    let Some(d) = polynomial(t)? else {
                        continue 'qs;
                    };
                    prod = multiply(&prod, &d)?;
                }
                if prod.len() != p.len() {
                    "0".into()
                } else {
                    p.iter()
                        .zip(&prod)
                        .map(|(a, b)| same(a, b))
                        .fold("1".to_string(), |a, b| product(&a, &b))
                }
            }
            "multiplicity" | "residue" => {
                let Some(x) = fractions::eval(&q[1])? else {
                    continue;
                };
                if tag == "residue" {
                    derivative(&p, 0, &scalar(&x))
                } else {
                    if p.is_empty() {
                        continue;
                    }
                    // Block the prefix products so neither nesting depth
                    // nor duplication grows with every derivative order.
                    let d = p.iter().fold(Z::one(), |d, c| d.lcm(&c.1)) * x.1.pow(p.len() as u32);
                    let tests = (0..p.len() - 1)
                        .map(|k| zero(&format!("{d}*({})", derivative(&p, k, &scalar(&x)))))
                        .collect::<Vec<_>>();
                    let mut blocks = vec![];
                    let mut prefix = "1".to_string();
                    for chunk in tests.chunks(8) {
                        let count = chunk
                            .iter()
                            .rev()
                            .fold("0".to_string(), |acc, z| format!("{z}*(1+{acc})"));
                        blocks.push(format!("{prefix}*{count}"));
                        prefix = product(&prefix, &chunk.join("*"));
                    }
                    sum(blocks)
                }
            }
            _ => {
                let Some(d) = polynomial(&q[1])?.filter(|d| !d.is_empty()) else {
                    continue;
                };
                let (quot, _) = divide(&p, &d)?;
                let coefficient = |k: usize, skip: usize| {
                    let terms = sum(quot
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| *i >= skip && *i <= k && k - i < d.len())
                        .map(|(i, c)| format!("{}*{}", scalar(c), scalar(&d[k - i])))
                        .collect());
                    format!("({}-({terms}))", entry(&p, k))
                };
                match tag {
                    "quotient" => {
                        let i = fixed(&q[2])?;
                        format!(
                            "{}/{}",
                            coefficient(i + d.len() - 1, i + 1),
                            scalar(d.last().unwrap())
                        )
                    }
                    "remainder" => coefficient(fixed(&q[2])?, 0),
                    _ => {
                        let scale = quot
                            .iter()
                            .chain(&p)
                            .chain(&d)
                            .fold(Z::one(), |d, c| d * &c.1);
                        (0..d.len() - 1)
                            .map(|k| zero(&format!("{scale}*{}", coefficient(k, 0))))
                            .fold("1".to_string(), |a, b| product(&a, &b))
                    }
                }
            }
        };
        out.push(expression(text))
    }
    image_factors(out)
}

pub(super) fn derivative(cs: &[Fraction], k: usize, x: &str) -> String {
    sum(cs
        .iter()
        .enumerate()
        .skip(k)
        .filter(|(_, c)| !c.0.is_zero())
        .map(|(i, c)| {
            let m = (i - k + 1..=i).fold(Z::one(), |a, j| a * j);
            if i == k {
                format!("{m}*{}", scalar(c))
            } else {
                format!("{m}*{}*{x}^{}", scalar(c), i - k)
            }
        })
        .collect())
}

// Ring elements enter as their rational coordinates. A product's chosen
// coordinate is a sum over the ring's structure constants, and every
// result is reduced modulo the characteristic by Nietslov's mod. Residues
// enter from 0 to m - 1, so each reduced sum is natural. As for rational
// polynomials, the children of the last operation are expanded here and
// the final tables are compared and evaluated there.
pub(super) fn ring_polynomial(e: &V) -> Result<Vec<String>> {
    use crate::ringpoly::{self, Elem};
    let s = ringpoly::parse(e)?;
    let (r, n, part) = (&s.ring, s.n, s.part);
    let size = r.size();
    let basis = |a: usize| -> Elem {
        let mut v = r.zero();
        v[a] = unit();
        v
    };
    // structure[a][b] is the element e_a e_b.
    let structure: Vec<Vec<Elem>> = (0..size)
        .map(|a| (0..size).map(|b| r.mul(&basis(a), &basis(b))).collect())
        .collect();
    let modulus = r.characteristic();
    let reduce = |x: String| match &modulus {
        Some(m) => format!("mod({x},{m})"),
        None => x,
    };
    // Negation and subtraction stay natural under a modulus.
    let negate = |x: String| match &modulus {
        Some(m) => format!("{m}-{x}"),
        None => format!("0-{x}"),
    };
    // One coordinate of a product of two ring elements.
    let times = |x: &Elem, y: &Elem, t: usize| -> Vec<String> {
        let mut terms = vec![];
        for (a, u) in x.iter().enumerate().filter(|(_, u)| !u.0.is_zero()) {
            for (b, v) in y.iter().enumerate().filter(|(_, v)| !v.0.is_zero()) {
                let c = &structure[a][b][t];
                if !c.0.is_zero() {
                    terms.push(format!("{}*{}*{}", scalar(u), scalar(v), scalar(c)));
                }
            }
        }
        terms
    };
    let expand = |e: &V| ringpoly::expand(r, e, n);
    let Some(table) = expand(s.expression)? else {
        return Ok(vec![]);
    };
    let entry =
        |t: &Map<Vec<usize>, Elem>, k: &Vec<usize>| t.get(k).cloned().unwrap_or_else(|| r.zero());
    let coeff = |key: &Vec<usize>| -> Result<String> {
        let at = |e: &V| -> Result<Elem> {
            Ok(entry(&expand(e)?.context("undefined polynomial")?, key))
        };
        Ok(match op(s.expression) {
            Ok(("neg", [v])) => reduce(negate(scalar(&at(v)?[part]))),
            Ok((tag @ ("add" | "sub"), [a, b])) => {
                let y = scalar(&at(b)?[part]);
                let y = if tag == "add" {
                    y
                } else {
                    format!("({})", negate(y))
                };
                reduce(format!("{}+{y}", scalar(&at(a)?[part])))
            }
            Ok((tag @ ("mul" | "pow"), [a, b])) if tag == "mul" || b != 0 => {
                let (l, q) = if tag == "pow" {
                    let k = fixed(b)?;
                    (j!(["pow", a, k / 2]), j!(["pow", a, k - k / 2]))
                } else {
                    (a.clone(), b.clone())
                };
                let a = expand(&l)?.context("undefined polynomial")?;
                let b = expand(&q)?.context("undefined polynomial")?;
                let mut terms = vec![];
                for (idx, c) in &a {
                    let Some(rest) = key
                        .iter()
                        .zip(idx)
                        .map(|(i, j)| i.checked_sub(*j))
                        .collect::<Option<Vec<_>>>()
                    else {
                        continue;
                    };
                    if let Some(v) = b.get(&rest) {
                        terms.extend(times(c, v, part));
                    }
                }
                reduce(sum(terms))
            }
            _ => scalar(&at(s.expression)?[part]),
        })
    };
    // The value at a point, one coordinate at a time. Over a ring of one
    // coordinate the powers stay in the declaration; otherwise each
    // monomial's value at the point enters as a ring element.
    let value = |t: &Map<Vec<usize>, Elem>, point: &[Elem], c: usize| -> Result<String> {
        let mut terms = vec![];
        for (k, a) in t {
            if size == 1 {
                let mut term = scalar(&a[0]);
                for (x, &j) in point.iter().zip(k) {
                    if j > 0 {
                        term += &format!("*{}^{j}", scalar(&x[0]));
                    }
                }
                terms.push(term);
            } else {
                let mut m = r.int(&Z::one());
                for (x, &j) in point.iter().zip(k) {
                    m = r.mul(&m, &r.pow(x, j as u32));
                }
                terms.extend(times(a, &m, c));
            }
        }
        Ok(reduce(sum(terms)))
    };
    let mut out = vec![];
    let mut bytes = 0;
    for q in s.queries {
        let mut push = |x: String| -> Result<()> {
            bytes += x.len();
            ensure!(
                bytes <= 1_900_000,
                "the ring polynomial manifest is too large"
            );
            out.push(expression(x));
            Ok(())
        };
        match op(q)? {
            ("coefficient", xs) => push(coeff(&collect(xs.iter().map(fixed))?)?)?,
            ("coefficients", []) => {
                for key in table.keys() {
                    push(coeff(key)?)?
                }
            }
            ("identity", [x]) => {
                if let Some(row) = expand(x)? {
                    let test = if table.keys().ne(row.keys()) {
                        "0".to_string()
                    } else {
                        table
                            .values()
                            .zip(row.values())
                            .flat_map(|(a, b)| a.iter().zip(b).map(|(x, y)| same(x, y)))
                            .fold("1".to_string(), |a, b| product(&a, &b))
                    };
                    push(test)?
                }
            }
            ("functional", [x]) => {
                if let Some(row) = expand(x)? {
                    let mut diff = table.clone();
                    for (k, v) in &row {
                        let d = r.sub(&entry(&diff, k), v);
                        diff.insert(k.clone(), d);
                    }
                    let elements = r
                        .elements()
                        .context("functional identity needs a finite ring")?;
                    let mut points: Vec<Vec<Elem>> = vec![vec![]];
                    for _ in 0..n {
                        points = points
                            .iter()
                            .flat_map(|p| {
                                elements.iter().map(move |x| {
                                    let mut q = p.clone();
                                    q.push(x.clone());
                                    q
                                })
                            })
                            .collect();
                    }
                    let mut residues = vec![];
                    for p in &points {
                        for c in 0..size {
                            residues.push(value(&diff, p, c)?);
                        }
                    }
                    push(zero(&sum(residues)))?
                }
            }
            ("evaluate", xs) => {
                let point: Option<Vec<Elem>> = collect(xs.iter().map(|x| ringpoly::eval(r, x)))?
                    .into_iter()
                    .collect();
                if let Some(p) = point {
                    push(value(&table, &p, part)?)?
                }
            }
            _ => bail!("unknown ring polynomial query"),
        }
    }
    image_factors(out)
}
