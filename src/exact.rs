//! Exact fields: the rationals, the residues modulo a prime, and either of
//! these with a root of a monic irreducible polynomial adjoined. This
//! arithmetic only proposes answers. Lean proves the irreducibility and
//! recomputes every result.
use super::*;
use fractions::Fraction;

const PRIME_LIMIT: u64 = (1 << 31) - 1;
const DEGREE_LIMIT: usize = 8;
// Lean tries every monic factor up to half the degree modulo p, about 2 ms
// each for p near 1000, and checks the field twice per certificate.
const SEARCH_LIMIT: u64 = 1000;
// Kronecker's search interpolates every choice of divisors at the chosen
// points, about 50 ms each in the kernel.
const TUPLE_LIMIT: usize = 128;
const NODE_LIMIT: usize = 1024;
const COEFFICIENT_LIMIT: i64 = 1_000_000;
// Lean lists the divisors of each value one by one.
const VALUE_LIMIT: u64 = 10_000;

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Base {
    Rationals,
    Modulo(Z),
}

#[derive(Clone, Debug)]
pub(crate) enum Evidence {
    Modulo(u64),
    Values(Vec<i64>),
}

/// A prime field, or a simple extension of one by a root of
/// x^d + m[d-1] x^(d-1) + … + m[0].
#[derive(Clone, Debug)]
pub(crate) struct Field {
    pub base: Base,
    pub modulus: Option<Vec<Z>>,
    pub evidence: Vec<Evidence>,
}

pub(crate) type Elem = Vec<Fraction>;

fn zero() -> Fraction {
    Fraction(Z::zero(), Z::one())
}

fn whole(n: Z) -> Fraction {
    Fraction(n, Z::one())
}

impl Base {
    fn reduce(&self, x: Fraction) -> Fraction {
        match self {
            Base::Rationals => x,
            Base::Modulo(p) => whole(x.0.mod_floor(p)),
        }
    }
    fn int(&self, n: &Z) -> Fraction {
        self.reduce(whole(n.clone()))
    }
    fn add(&self, a: &Fraction, b: &Fraction) -> Fraction {
        let x = Fraction::new(&a.0 * &b.1 + &b.0 * &a.1, &a.1 * &b.1).unwrap();
        self.reduce(x)
    }
    fn neg(&self, a: &Fraction) -> Fraction {
        self.reduce(Fraction(-&a.0, a.1.clone()))
    }
    fn sub(&self, a: &Fraction, b: &Fraction) -> Fraction {
        self.add(a, &self.neg(b))
    }
    fn mul(&self, a: &Fraction, b: &Fraction) -> Fraction {
        self.reduce(Fraction::new(&a.0 * &b.0, &a.1 * &b.1).unwrap())
    }
    fn inv(&self, a: &Fraction) -> Option<Fraction> {
        if a.0.is_zero() {
            return None;
        }
        Some(match self {
            Base::Rationals => Fraction::new(a.1.clone(), a.0.clone()).unwrap(),
            Base::Modulo(p) => whole(a.0.modpow(&(p - Z::from(2)), p)),
        })
    }
}

// Polynomials over the base, lowest coefficient first, without trailing zeros.
fn trim(mut f: Vec<Fraction>) -> Vec<Fraction> {
    while f.last().is_some_and(|c| c.0.is_zero()) {
        f.pop();
    }
    f
}

fn divmod(b: &Base, f: &[Fraction], g: &[Fraction]) -> (Vec<Fraction>, Vec<Fraction>) {
    let mut r = trim(f.to_vec());
    let lead = b.inv(g.last().unwrap()).unwrap();
    let mut q = vec![zero(); r.len().saturating_sub(g.len() - 1).max(1)];
    while r.len() >= g.len() {
        let k = r.len() - g.len();
        let c = b.mul(r.last().unwrap(), &lead);
        for (i, a) in g.iter().enumerate() {
            r[k + i] = b.sub(&r[k + i], &b.mul(&c, a));
        }
        q[k] = c;
        r = trim(r);
    }
    (trim(q), r)
}

fn poly_mul(b: &Base, f: &[Fraction], g: &[Fraction]) -> Vec<Fraction> {
    if f.is_empty() || g.is_empty() {
        return vec![];
    }
    let mut out = vec![zero(); f.len() + g.len() - 1];
    for (i, a) in f.iter().enumerate() {
        for (j, c) in g.iter().enumerate() {
            out[i + j] = b.add(&out[i + j], &b.mul(a, c));
        }
    }
    trim(out)
}

fn poly_sub(b: &Base, f: &[Fraction], g: &[Fraction]) -> Vec<Fraction> {
    let n = f.len().max(g.len());
    let at = |h: &[Fraction], i: usize| h.get(i).cloned().unwrap_or_else(zero);
    trim((0..n).map(|i| b.sub(&at(f, i), &at(g, i))).collect())
}

impl Field {
    pub(crate) fn degree(&self) -> usize {
        self.modulus.as_ref().map_or(1, Vec::len)
    }

    fn monic(&self) -> Vec<Fraction> {
        let mut m: Vec<Fraction> = self
            .modulus
            .iter()
            .flatten()
            .map(|c| self.base.int(c))
            .collect();
        m.push(whole(Z::one()));
        m
    }

    fn pad(&self, mut f: Vec<Fraction>) -> Elem {
        f.resize(self.degree(), zero());
        f
    }

    pub(crate) fn int(&self, n: &Z) -> Elem {
        self.pad(vec![self.base.int(n)])
    }

    pub(crate) fn root(&self) -> Option<Elem> {
        let m = self.modulus.as_ref()?;
        Some(if m.len() == 1 {
            vec![self.base.neg(&self.base.int(&m[0]))]
        } else {
            self.pad(vec![zero(), whole(Z::one())])
        })
    }

    pub(crate) fn is_zero(&self, a: &Elem) -> bool {
        a.iter().all(|c| c.0.is_zero())
    }

    pub(crate) fn add(&self, a: &Elem, c: &Elem) -> Elem {
        a.iter().zip(c).map(|(x, y)| self.base.add(x, y)).collect()
    }

    pub(crate) fn neg(&self, a: &Elem) -> Elem {
        a.iter().map(|x| self.base.neg(x)).collect()
    }

    pub(crate) fn sub(&self, a: &Elem, c: &Elem) -> Elem {
        self.add(a, &self.neg(c))
    }

    pub(crate) fn mul(&self, a: &Elem, c: &Elem) -> Elem {
        if self.modulus.is_none() {
            return vec![self.base.mul(&a[0], &c[0])];
        }
        let product = poly_mul(&self.base, a, c);
        let (_, r) = divmod(&self.base, &product, &self.monic());
        self.pad(r)
    }

    pub(crate) fn inv(&self, a: &Elem) -> Option<Elem> {
        if self.is_zero(a) {
            return None;
        }
        if self.modulus.is_none() {
            return Some(vec![self.base.inv(&a[0])?]);
        }
        // Extended Euclid: s·a ≡ g (mod m) with g a nonzero constant.
        let b = &self.base;
        let (mut r0, mut r1) = (self.monic(), trim(a.clone()));
        let (mut s0, mut s1) = (vec![], vec![whole(Z::one())]);
        while r1.len() > 1 {
            let (q, r) = divmod(b, &r0, &r1);
            let s = poly_sub(b, &s0, &poly_mul(b, &q, &s1));
            (r0, r1, s0, s1) = (r1, r, s1, s);
        }
        let c = b.inv(r1.first()?)?;
        Some(self.pad(s1.iter().map(|x| b.mul(x, &c)).collect()))
    }

    pub(crate) fn div(&self, a: &Elem, c: &Elem) -> Option<Elem> {
        Some(self.mul(a, &self.inv(c)?))
    }

    pub(crate) fn pow(&self, a: &Elem, k: u32) -> Elem {
        let mut out = self.int(&Z::one());
        for _ in 0..k {
            out = self.mul(&out, a);
        }
        out
    }
}

fn prime(p: u64) -> bool {
    p >= 2
        && (2..)
            .take_while(|d| d * d <= p)
            .all(|d| !p.is_multiple_of(d))
}

pub(crate) fn coefficient(v: &V) -> Result<Z> {
    let n = small(v)?;
    ensure!(
        n.abs() <= COEFFICIENT_LIMIT as i128,
        "polynomial coefficients are limited to ±10^6"
    );
    Ok(Z::from(n))
}

fn modulus(v: &V) -> Result<u64> {
    let p = small(v)?;
    ensure!(
        (2..=PRIME_LIMIT as i128).contains(&p) && prime(p as u64),
        "expected a prime modulus below 2^31"
    );
    Ok(p as u64)
}

// Every monic polynomial of degree e over the residues modulo p.
fn monics(p: u64, e: usize) -> impl Iterator<Item = Vec<Fraction>> {
    let total = p.pow(e as u32);
    (0..total).map(move |mut code| {
        let mut f = vec![];
        for _ in 0..e {
            f.push(whole(Z::from(code % p)));
            code /= p;
        }
        f.push(whole(Z::one()));
        f
    })
}

fn divides(b: &Base, g: &[Fraction], f: &[Fraction]) -> bool {
    divmod(b, f, g).1.is_empty()
}

fn value(f: &[Z], t: i64) -> Z {
    f.iter().rev().fold(Z::one(), |acc, c| acc * Z::from(t) + c)
}

fn divisors(n: &Z) -> Option<Vec<Z>> {
    let n = n.abs().to_u64()?;
    let mut out = vec![];
    let mut d = 1;
    while d * d <= n {
        if n.is_multiple_of(d) {
            for x in [d, n / d] {
                if !out.contains(&Z::from(x)) {
                    out.push(Z::from(x));
                }
            }
        }
        d += 1;
    }
    Some(out.iter().flat_map(|x| [x.clone(), -x]).collect())
}

// The monic polynomial of degree e with the given values at the points.
fn interpolate(ts: &[i64], vs: &[Z]) -> Option<Vec<Fraction>> {
    let e = ts.len();
    let b = Base::Rationals;
    let mut rows: Vec<Vec<Fraction>> = ts
        .iter()
        .zip(vs)
        .map(|(&t, v)| {
            let mut row: Vec<Fraction> = (0..e).map(|k| whole(Z::from(t).pow(k as u32))).collect();
            row.push(whole(v - Z::from(t).pow(e as u32)));
            row
        })
        .collect();
    for j in 0..e {
        let p = (j..e).find(|&r| !rows[r][j].0.is_zero())?;
        rows.swap(j, p);
        let inv = b.inv(&rows[j][j])?;
        rows[j] = rows[j].iter().map(|x| b.mul(x, &inv)).collect();
        for r in 0..e {
            if r != j && !rows[r][j].0.is_zero() {
                let c = rows[r][j].clone();
                rows[r] = rows[r]
                    .iter()
                    .zip(&rows[j])
                    .map(|(x, y)| b.sub(x, &b.mul(&c, y)))
                    .collect();
            }
        }
    }
    let mut g: Vec<Fraction> = rows.iter().map(|r| r[e].clone()).collect();
    g.push(whole(Z::one()));
    Some(g)
}

// Refute every monic factor of degree e of the integer polynomial m.
fn refute(m: &[Z], e: usize) -> Result<Evidence> {
    let monic: Vec<Z> = m.iter().cloned().chain([Z::one()]).collect();
    for q in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] {
        if q.pow(e as u32) > SEARCH_LIMIT / 4 {
            break;
        }
        let b = Base::Modulo(Z::from(q));
        let f: Vec<Fraction> = monic.iter().map(|c| b.int(c)).collect();
        if !monics(q, e).any(|g| divides(&b, &g, &f)) {
            return Ok(Evidence::Modulo(q));
        }
    }
    // Kronecker: points with few divisors keep the search small.
    let mut points: Vec<(usize, i64)> = vec![];
    for t in (0..40).map(|k| if k % 2 == 0 { k / 2 } else { -(k + 1) / 2 }) {
        let v = value(m, t);
        if v.is_zero() {
            bail!("the polynomial is not irreducible over the rationals");
        }
        if v.abs() <= Z::from(VALUE_LIMIT) {
            points.push((divisors(&v).unwrap().len(), t));
        }
    }
    points.sort();
    let ts: Vec<i64> = points.iter().take(e).map(|&(_, t)| t).collect();
    ensure!(
        ts.len() == e,
        "no small points for the irreducibility search"
    );
    let lists: Vec<Vec<Z>> = collect(ts.iter().map(|&t| {
        divisors(&value(m, t)).context("value too large for the irreducibility search")
    }))?;
    let total = lists.iter().try_fold(1usize, |n, l| n.checked_mul(l.len()));
    ensure!(
        total.is_some_and(|n| n <= TUPLE_LIMIT),
        "the irreducibility search is too large"
    );
    let rational: Vec<Fraction> = monic.iter().map(|c| whole(c.clone())).collect();
    let mut choice = vec![0; e];
    loop {
        let vs: Vec<Z> = choice
            .iter()
            .zip(&lists)
            .map(|(&i, l)| l[i].clone())
            .collect();
        if let Some(g) = interpolate(&ts, &vs) {
            ensure!(
                !divides(&Base::Rationals, &g, &rational),
                "the polynomial is not irreducible over the rationals"
            );
        }
        let Some(k) = (0..e).find(|&k| choice[k] + 1 < lists[k].len()) else {
            break;
        };
        choice[k] += 1;
        choice[..k].fill(0);
    }
    Ok(Evidence::Values(ts))
}

pub(crate) fn field(v: &V) -> Result<Field> {
    Ok(match op(v)? {
        ("rationals", []) => Field {
            base: Base::Rationals,
            modulus: None,
            evidence: vec![],
        },
        ("modulo", [p]) => Field {
            base: Base::Modulo(Z::from(modulus(p)?)),
            modulus: None,
            evidence: vec![],
        },
        ("adjoin", [base, cs @ ..]) => {
            let base = field(base)?;
            ensure!(
                base.modulus.is_none(),
                "adjoin to the rationals or a prime field"
            );
            ensure!(
                (1..=DEGREE_LIMIT).contains(&cs.len()),
                "expected a monic polynomial of degree 1 to 8"
            );
            let m = collect(cs.iter().map(coefficient))?;
            let mut evidence = vec![];
            match &base.base {
                Base::Rationals => {
                    for e in 1..=m.len() / 2 {
                        evidence.push(refute(&m, e)?);
                    }
                }
                Base::Modulo(p) => {
                    let p = p.to_u64().unwrap();
                    let work = (1..=m.len() / 2)
                        .try_fold(0u64, |n, e| n.checked_add(p.checked_pow(e as u32)?));
                    ensure!(
                        work.is_some_and(|n| n <= SEARCH_LIMIT),
                        "the irreducibility search is too large"
                    );
                    let b = &base.base;
                    let f: Vec<Fraction> = m.iter().chain([&Z::one()]).map(|c| b.int(c)).collect();
                    for e in 1..=m.len() / 2 {
                        ensure!(
                            !monics(p, e).any(|g| divides(b, &g, &f)),
                            "the polynomial is not irreducible modulo {p}"
                        );
                    }
                }
            }
            Field {
                base: base.base,
                modulus: Some(m),
                evidence,
            }
        }
        _ => bail!("expected rationals, modulo or adjoin"),
    })
}

pub(crate) fn evidence(ev: &[Evidence]) -> String {
    let items: Vec<String> = ev
        .iter()
        .map(|e| match e {
            Evidence::Modulo(q) => format!(".modulo {q}"),
            Evidence::Values(ts) => format!(
                ".values [{}]",
                ts.iter().map(i64::to_string).collect::<Vec<_>>().join(", ")
            ),
        })
        .collect();
    format!("[{}]", items.join(", "))
}

pub(crate) fn integers(m: &[Z]) -> String {
    format!(
        "[{}]",
        m.iter().map(Z::to_string).collect::<Vec<_>>().join(", ")
    )
}

/// The Lean field, with its primality or irreducibility proof.
pub(crate) fn lean(f: &Field) -> String {
    let prime = |p: &Z| format!("(Number.modulo {p} (Prime.of_test (by decide +kernel)))");
    match (&f.base, &f.modulus) {
        (Base::Rationals, None) => "Number.rationals".into(),
        (Base::Modulo(p), None) => prime(p),
        (Base::Rationals, Some(m)) => format!(
            "(Number.adjoin Number.rationals ({}.map (Extension.Hom.integers Rat).map) \
             (Extension.certify_sound {} {} (by decide +kernel)))",
            integers(m),
            integers(m),
            evidence(&f.evidence)
        ),
        (Base::Modulo(p), Some(m)) => {
            let rs: Vec<Z> = m.iter().map(|c| c.mod_floor(p)).collect();
            format!(
                "(Number.adjoin {} {} ((Extension.finite_iff (all := List.finRange {p}) \
                 List.mem_finRange _).mp (by decide +kernel)))",
                prime(p),
                integers(&rs)
            )
        }
    }
}

/// Scalars in the field: integers, the root and the field operations.
pub(crate) fn eval(f: &Field, v: &V) -> Result<Option<Elem>> {
    if !v.is_array() {
        return Ok(Some(f.int(&Z::from(small(v)?))));
    }
    Ok(match op(v)? {
        ("root", []) => f.root(),
        ("neg", [a]) => eval(f, a)?.map(|x| f.neg(&x)),
        ("pow", [a, k]) => {
            let k = power(k)?;
            eval(f, a)?.map(|x| f.pow(&x, k))
        }
        (name @ ("add" | "sub" | "mul" | "div"), [a, b]) => {
            let (Some(x), Some(y)) = (eval(f, a)?, eval(f, b)?) else {
                return Ok(None);
            };
            match name {
                "add" => Some(f.add(&x, &y)),
                "sub" => Some(f.sub(&x, &y)),
                "mul" => Some(f.mul(&x, &y)),
                _ => f.div(&x, &y),
            }
        }
        _ => bail!("invalid field scalar"),
    })
}

pub(crate) fn power(k: &V) -> Result<u32> {
    let k = small(k)?;
    ensure!((0..=64).contains(&k), "powers are limited to 0..64");
    Ok(k as u32)
}

/// The candidate's term, counted towards the size limit.
pub(crate) fn term(v: &V, nodes: &mut usize) -> Result<String> {
    *nodes += 1;
    ensure!(*nodes <= NODE_LIMIT, "field expressions too large");
    if !v.is_array() {
        return Ok(format!("(Number.Term.int {})", number(v)?));
    }
    Ok(match op(v)? {
        ("root", []) => "Number.Term.root".into(),
        ("neg", [a]) => format!("(Number.Term.neg {})", term(a, nodes)?),
        ("pow", [a, k]) => format!("(Number.Term.pow {} {})", term(a, nodes)?, power(k)?),
        (name @ ("add" | "sub" | "mul" | "div"), [a, b]) => {
            format!(
                "(Number.Term.{name} {} {})",
                term(a, nodes)?,
                term(b, nodes)?
            )
        }
        _ => bail!("invalid field scalar"),
    })
}

/// The meaning of a scalar, written directly as partial field operations
/// on the field K, independently of the candidate's term.
pub(crate) fn meaning(v: &V) -> Result<String> {
    if !v.is_array() {
        return Ok(format!(
            "(some ((Lean.Grind.Ring.intCast.intCast {} : K.carrier)))",
            number(v)?
        ));
    }
    Ok(match op(v)? {
        ("root", []) => "K.root".into(),
        ("neg", [a]) => format!("({}.map fun x => -x)", meaning(a)?),
        ("pow", [a, k]) => format!("({}.map fun x => x ^ ({} : Nat))", meaning(a)?, power(k)?),
        ("div", [a, b]) => format!(
            "({}.bind fun x => {}.bind fun y => if y = 0 then none else some (x / y))",
            meaning(a)?,
            meaning(b)?
        ),
        (name @ ("add" | "sub" | "mul"), [a, b]) => {
            let sign = match name {
                "add" => "+",
                "sub" => "-",
                _ => "*",
            };
            format!(
                "({}.bind fun x => {}.map fun y => x {sign} y)",
                meaning(a)?,
                meaning(b)?
            )
        }
        _ => bail!("invalid field scalar"),
    })
}

#[cfg(test)]
mod tests;
