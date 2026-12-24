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

/// A signed product of atomic texts, or `None` for zero. Integer literals
/// give their sign to the operator, so the reader meets no parenthesized
/// constant.
type Term = Option<(bool, Vec<String>)>;

fn one() -> Term {
    Some((false, vec![]))
}
// A numerator or denominator of a rational term.
fn atom(s: &str) -> Term {
    let inner = s.strip_prefix('(').and_then(|s| s.strip_suffix(')'));
    match inner.unwrap_or(s).parse::<Z>() {
        Ok(z) if z.is_zero() => None,
        Ok(z) => Some((
            z.is_negative(),
            Some(coefficient(&z.abs()))
                .filter(|c| c != "1")
                .into_iter()
                .collect(),
        )),
        Err(_) => Some((false, vec![s.into()])),
    }
}
fn times(a: &Term, b: &Term) -> Term {
    let ((p, x), (q, y)) = (a.as_ref()?, b.as_ref()?);
    Some((p != q, x.iter().chain(y).cloned().collect()))
}
fn negate(a: Term) -> Term {
    a.map(|(s, x)| (!s, x))
}
fn text(a: &Term) -> String {
    let Some((s, x)) = a else {
        return "0".into();
    };
    let body = if x.is_empty() {
        "1".into()
    } else {
        x.join("*")
    };
    match (s, x.len()) {
        (true, _) => format!("(0-{body})"),
        (false, 0 | 1) => body,
        _ => format!("({body})"),
    }
}
// The value of a product of literals. Only denominators are folded: they
// are coefficients of the input, like the closed denominators of terms.
fn numeral(a: &Term) -> Option<Z> {
    let Some((s, x)) = a else {
        return Some(Z::zero());
    };
    let z = x
        .iter()
        .try_fold(Z::one(), |z, f| Some(z * f.parse::<Z>().ok()?))?;
    Some(if *s { -z } else { z })
}
fn tidy(a: Term) -> Term {
    numeral(&a).map_or(a, |z| atom(&z.to_string()))
}
fn power(a: &Term, k: usize) -> Term {
    match numeral(a) {
        Some(z) => atom(&z.pow(k as u32).to_string()),
        None if k == 1 => a.clone(),
        None => Some((false, vec![format!("{}^{k}", text(a))])),
    }
}
// One when a denominator is defined. The power and the inverse of an
// undefined matrix stay undefined.
fn defined(a: &Term) -> Term {
    match numeral(a) {
        Some(z) if z.is_zero() => None,
        Some(_) => one(),
        None => Some((false, vec![format!("min(1,abs({}))", text(a))])),
    }
}

// Integer numerators over one denominator, written in the entries of the
// question. A zero denominator is undefined.
#[derive(Clone)]
struct Grid {
    rows: Vec<Vec<Term>>,
    den: Term,
}

impl Grid {
    fn undefined(m: usize, n: usize) -> Self {
        Self {
            rows: vec![vec![None; n]; m],
            den: None,
        }
    }
    fn key(&self) -> String {
        let row = |r: &Vec<Term>| r.iter().map(text).collect::<Vec<_>>().join(",");
        self.rows.iter().map(row).collect::<Vec<_>>().join(";")
    }
}

/// Minors, products and powers are named definitions over earlier names.
/// Nietslov expands them as text and evaluates each closed group once, so
/// the declaration holds no value that Problema computed.
#[derive(Default)]
struct Board {
    defs: serde_json::Map<String, V>,
    names: Map<String, String>,
    sizes: Map<String, usize>,
    minors: Map<(String, u16, u16), Term>,
}

impl Board {
    // The length of a text once every name is replaced by its value.
    fn size(&self, s: &str) -> usize {
        let words = s.split(|c: char| !c.is_ascii_alphanumeric());
        let (added, named) = words.fold((0, 0), |(a, n), w| match self.sizes.get(w) {
            Some(k) => (a + k + 2, n + w.len()),
            None => (a, n),
        });
        s.len() + added - named
    }

    // A signed sum. Two or more products become one definition.
    fn sum(&mut self, terms: Vec<Term>) -> Term {
        let terms: Vec<_> = terms.into_iter().flatten().collect();
        if terms.len() < 2 {
            return terms.into_iter().next();
        }
        let mut value = String::new();
        for (s, x) in &terms {
            if *s {
                value.push('-')
            } else if !value.is_empty() {
                value.push('+')
            }
            value += &if x.is_empty() {
                "1".into()
            } else {
                x.join("*")
            };
        }
        self.define(value)
    }

    fn define(&mut self, value: String) -> Term {
        if let Some(name) = self.names.get(&value) {
            return Some((false, vec![name.clone()]));
        }
        // Names sort in the order of their definitions.
        let name = format!("m{:04}", self.names.len());
        self.sizes.insert(name.clone(), self.size(&value));
        self.defs.insert(name.clone(), j!({ "value": value }));
        self.names.insert(value, name.clone());
        Some((false, vec![name]))
    }

    // The minor of a row set and an equal column set, expanded along its
    // first row. Minors that the reader has not met yet come first, so that
    // it evaluates them with most of its nesting budget.
    fn minor(&mut self, a: &[Vec<Term>], key: &str, rs: u16, cs: u16) -> Term {
        let r = rs.trailing_zeros() as usize;
        if rs.count_ones() == 1 {
            return a[r][cs.trailing_zeros() as usize].clone();
        }
        let id = (key.to_string(), rs, cs);
        if let Some(t) = self.minors.get(&id) {
            return t.clone();
        }
        let sub = rs & !(1 << r);
        let mut kids: Vec<_> = (0..16usize)
            .filter(|c| cs >> c & 1 == 1)
            .enumerate()
            .collect();
        kids.sort_by_key(|&(_, c)| {
            sub.count_ones() > 1
                && self
                    .minors
                    .contains_key(&(key.to_string(), sub, cs & !(1 << c)))
        });
        let mut terms = vec![];
        for (t, c) in kids {
            if a[r][c].is_some() {
                let m = self.minor(a, key, sub, cs & !(1 << c));
                let p = times(&m, &a[r][c]);
                terms.push(if t % 2 == 1 { negate(p) } else { p });
            }
        }
        let v = self.sum(terms);
        self.minors.insert(id, v.clone());
        v
    }

    fn determinant(&mut self, g: &Grid) -> Term {
        let all = (1 << g.rows.len()) - 1;
        self.minor(&g.rows, &g.key(), all, all)
    }

    fn product(&mut self, a: &Grid, b: &Grid) -> Grid {
        let rows = (0..a.rows.len())
            .map(|i| {
                (0..b.rows[0].len())
                    .map(|j| {
                        let ps = (0..b.rows.len()).map(|k| times(&a.rows[i][k], &b.rows[k][j]));
                        self.sum(ps.collect())
                    })
                    .collect()
            })
            .collect();
        Grid {
            rows,
            den: tidy(times(&a.den, &b.den)),
        }
    }

    // The adjugate over the determinant, by the cofactors of the same
    // definitions.
    fn inverse(&mut self, a: Grid) -> Grid {
        let n = a.rows.len();
        if a.den.is_none() {
            return Grid::undefined(n, n);
        }
        let (key, all) = (a.key(), (1 << n) - 1);
        // Nietslov decides whether the determinant vanishes.
        let d = self.minor(&a.rows, &key, all, all);
        let d = match &d {
            Some((false, x)) if x.len() == 1 && self.sizes.contains_key(&x[0]) => d,
            _ => self.define(text(&d)),
        };
        let cofactor = |b: &mut Self, i: usize, j: usize| {
            let c = if n == 1 {
                one()
            } else {
                b.minor(&a.rows, &key, all & !(1 << j), all & !(1 << i))
            };
            times(&if (i + j) % 2 == 1 { negate(c) } else { c }, &a.den)
        };
        let rows = (0..n)
            .map(|i| (0..n).map(|j| cofactor(self, i, j)).collect())
            .collect();
        Grid {
            rows,
            den: times(&d, &defined(&a.den)),
        }
    }

    fn grid(&mut self, e: &V) -> Result<Grid> {
        let map = |g: Grid, f: &dyn Fn(&Term) -> Term| Grid {
            rows: g.rows.iter().map(|r| r.iter().map(f).collect()).collect(),
            den: g.den,
        };
        Ok(match op(e)? {
            ("matrix", rows) => literal(collect(
                rows.iter().map(|r| collect(op(r)?.1.iter().map(term))),
            )?),
            ("identity", [n]) => {
                let n = fixed(n)?;
                let row = |i| (0..n).map(|j| if i == j { one() } else { None }).collect();
                Grid {
                    rows: (0..n).map(row).collect(),
                    den: one(),
                }
            }
            ("scale", [c, a]) => {
                let Q(n, d) = term(c)?;
                let a = self.grid(a)?;
                let den = tidy(times(&atom(&d), &a.den));
                Grid {
                    den,
                    ..map(a, &|x| times(&atom(&n), x))
                }
            }
            ("transpose", [a]) => {
                let a = self.grid(a)?;
                let rows = (0..a.rows[0].len())
                    .map(|j| a.rows.iter().map(|r| r[j].clone()).collect())
                    .collect();
                Grid { rows, den: a.den }
            }
            (tag @ ("add" | "sub"), [x, y]) => {
                let (a, b) = (self.grid(x)?, self.grid(y)?);
                let (p, q, den) = if a.den == b.den {
                    (one(), one(), a.den.clone())
                } else {
                    (b.den.clone(), a.den.clone(), tidy(times(&a.den, &b.den)))
                };
                let rows = (a.rows.iter().zip(&b.rows))
                    .map(|(r, s)| {
                        (r.iter().zip(s))
                            .map(|(x, y)| {
                                let y = times(y, &q);
                                let y = if tag == "sub" { negate(y) } else { y };
                                self.sum(vec![times(x, &p), y])
                            })
                            .collect()
                    })
                    .collect();
                Grid { rows, den }
            }
            ("mul", [x, y]) => {
                let (a, b) = (self.grid(x)?, self.grid(y)?);
                self.product(&a, &b)
            }
            ("power", [x, k]) => {
                let (a, k) = (self.grid(x)?, fixed(k)?);
                let mut out = self.grid(&j!(["identity", a.rows.len()]))?;
                let mut base = a.clone();
                for bit in (0..usize::BITS - k.leading_zeros()).rev() {
                    out = self.product(&out, &out);
                    if k >> bit & 1 == 1 {
                        out = self.product(&out, &base);
                    }
                }
                base.rows = out.rows;
                base.den = if k == 0 {
                    defined(&a.den)
                } else {
                    power(&a.den, k)
                };
                base
            }
            ("inverse", [x]) => {
                let a = self.grid(x)?;
                self.inverse(a)
            }
            _ => bail!("invalid matrix expression"),
        })
    }
}

// The entries over the least common multiple of their denominators. An
// undefined entry makes the whole matrix undefined.
fn literal(qs: Vec<Vec<Q>>) -> Grid {
    let (m, n) = (qs.len(), qs[0].len());
    let dens: Vec<Vec<_>> = qs
        .iter()
        .map(|r| r.iter().map(|q| atom(&q.1)).collect())
        .collect();
    if dens.iter().flatten().any(Option::is_none) {
        return Grid::undefined(m, n);
    }
    let (mut lcm, mut symbolic) = (Z::one(), Vec::<String>::new());
    for d in dens.iter().flatten() {
        match numeral(d) {
            Some(z) => lcm = lcm.lcm(&z),
            None if symbolic.contains(&text(d)) => {}
            None => symbolic.push(text(d)),
        }
    }
    let scale = |own: &Term| {
        let k = numeral(own).map_or_else(|| lcm.clone(), |z| &lcm / z);
        let rest = symbolic
            .iter()
            .filter(|s| numeral(own).is_some() || **s != text(own));
        rest.fold(atom(&k.to_string()), |f, s| times(&f, &atom(s)))
    };
    let rows = (qs.iter().zip(&dens))
        .map(|(r, ds)| {
            (r.iter().zip(ds))
                .map(|(q, d)| times(&atom(&q.0), &scale(d)))
                .collect()
        })
        .collect();
    let den = symbolic
        .iter()
        .fold(atom(&lcm.to_string()), |f, s| times(&f, &atom(s)));
    Grid { rows, den }
}

pub(super) fn matrices(qs: &[V], vars: &mut V) -> Result<Factors> {
    let mut b = Board::default();
    let mut values = vec![];
    for q in qs {
        let g = b.grid(&q[1])?;
        let n = g.rows.len();
        if g.den.is_none() {
            continue;
        }
        match q[0].as_str() {
            Some("determinant") => values.push((b.determinant(&g), power(&g.den, n))),
            Some("trace") => {
                let t = b.sum((0..n).map(|i| g.rows[i][i].clone()).collect());
                values.push((t, g.den.clone()))
            }
            Some("entry") => {
                let x = &g.rows[fixed(&q[2])?][fixed(&q[3])?];
                values.push((x.clone(), g.den.clone()))
            }
            Some("entries") => {
                values.extend(g.rows.iter().flatten().map(|x| (x.clone(), g.den.clone())))
            }
            _ => bail!("invalid matrix query"),
        }
    }
    // A determinant of the entries can vanish. An inverse witness rules out
    // the pole. When every such value has the same denominator, the values
    // are conditional and the witness is their condition. Otherwise each
    // factor carries its own.
    let mut poles: Vec<_> = values
        .iter()
        .filter(|(_, d)| numeral(d).is_none())
        .map(|(_, d)| text(d))
        .collect();
    poles.dedup();
    let mut out = Factors::default();
    let (mut first, mut rest) = (0, 0);
    for (n, d) in values {
        let (n, pole) = (text(&n), text(&d));
        let f = match numeral(&d) {
            Some(z) if z.is_zero() => continue,
            Some(z) if z.is_one() => format!("(x-{n})"),
            Some(_) => format!("(x*{pole}-{n})"),
            None if poles.len() == 1 => format!("(x*{pole}-{n})"),
            None => format!("((x*{pole}-{n})^2+(w*{pole}-1)^2)"),
        };
        let conditional = numeral(&d).is_none() && poles.len() == 1;
        first += b.size(&f) + 1;
        rest += if conditional { 0 } else { b.size(&f) + 1 };
        out.push(f);
        out.factors.last_mut().unwrap().conditional = conditional;
    }
    if !poles.is_empty() {
        vars["w"] = j!("rational");
    }
    if let [pole] = &poles[..] {
        let c = format!("(w*{pole}-1)");
        rest += b.size(&c);
        out.condition = Some(c);
    }
    // Nietslov bounds every expanded equation and all the text it compiles.
    let total: usize = b.sizes.values().sum();
    ensure!(
        first.max(rest) <= 1_900_000 && total <= 12_000_000,
        "matrix declaration exceeds manifest limits"
    );
    // Keep the definitions that the equations reach.
    let mut used = Set::new();
    let mut pending: Vec<String> = out.factors.iter().map(|f| f.residual.clone()).collect();
    pending.extend(out.condition.clone());
    while let Some(s) = pending.pop() {
        for w in s.split(|c: char| !c.is_ascii_alphanumeric()) {
            if let Some(v) = b.defs.get(w)
                && used.insert(w.to_string())
            {
                pending.push(v["value"].as_str().unwrap_or_default().into());
            }
        }
    }
    out.definitions = b
        .defs
        .into_iter()
        .filter(|(k, _)| used.contains(k))
        .collect();
    Ok(out)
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
