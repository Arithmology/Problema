//! Polynomials over exact commutative rings: the integers, the residues
//! modulo any n, the exact fields, and any of these extended by a root of
//! any monic polynomial. The candidate expands with exact ring arithmetic.
//! Lean recomputes every coefficient, value and identity.
use super::*;
use exact::{Base, Field};
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined results of the polynomial over the stated commutative ring. The ring is the integers, the residues modulo n for n at least 2, the rationals, the field of integers modulo a prime, either of these with a root r of a monic irreducible polynomial adjoined, or any of these rings extended by a root r of any monic polynomial; adjoin and extend list the polynomial's integer coefficients of 1, r, r^2, ... below its leading 1. Elements are written by their coefficients of 1, r, r^2, ..., each in the coordinates of the ring it extends, and part names the reported coordinate, counted from zero; residues are reported from 0 to n - 1. Root names the last adjoined root, and root k the root adjoined k steps before it. A monomial lists exponents in coordinate order. The coefficients query reports that coordinate of every nonzero coefficient. Identity is 1 when every coefficient agrees and 0 otherwise. Functional is 1 when the two polynomials agree at every point of a finite ring and 0 otherwise. Division is defined only in fields. Undefined scalars invalidate their expression.";
pub(crate) const OPERATORS: &[&str] = &[
    "ringpoly",
    "integers",
    "residues",
    "rationals",
    "modulo",
    "adjoin",
    "extend",
    "root",
    "part",
    "monomial",
    "coefficient",
    "coefficients",
    "identity",
    "functional",
    "evaluate",
];

const RESIDUE_LIMIT: i128 = 1_000_000_000_000_000_000;
const DEGREE_LIMIT: usize = 8;
const COORDINATE_LIMIT: usize = 16;
const NESTING_LIMIT: usize = 3;
const DIMENSION_LIMIT: usize = 8;
const NODE_LIMIT: usize = 256;
const DEPTH_LIMIT: usize = 10;
const MONOMIAL_LIMIT: usize = 64;
const TOTAL_DEGREE: usize = 64;
const QUERY_LIMIT: usize = 64;
const BIT_LIMIT: u64 = 4096;
// Base-ring multiplications and key comparisons in the kernel's coefficient
// products, and base-ring multiplications in its sweep over every point of
// a finite ring. A unit costs the kernel about 0.2 ms, so each limit keeps
// the slowest certificate near 12 s of CPU.
const WORK_LIMIT: usize = 1 << 16;
const POINT_LIMIT: u64 = 4096;
const SWEEP_LIMIT: usize = 1 << 15;

/// An exact commutative ring, as Lean's `Number.Ring` bundles.
#[derive(Clone, Debug)]
pub(crate) enum Ring {
    Integers,
    Residues(Z),
    Field(Field),
    Extend(Box<Ring>, Vec<Z>),
}

/// The rational coordinates of an element, as Lean's `Exact.parts`.
pub(crate) type Elem = Vec<Fraction>;

fn whole(n: Z) -> Fraction {
    Fraction(n, Z::one())
}

impl Ring {
    pub(crate) fn size(&self) -> usize {
        match self {
            Ring::Integers | Ring::Residues(_) => 1,
            Ring::Field(f) => f.degree(),
            Ring::Extend(b, m) => b.size() * m.len(),
        }
    }

    /// The number of elements of a finite ring.
    pub(crate) fn order(&self) -> Option<Z> {
        match self {
            Ring::Integers => None,
            Ring::Residues(n) => Some(n.clone()),
            Ring::Field(f) => match &f.base {
                Base::Rationals => None,
                Base::Modulo(p) => Some(p.pow(f.degree() as u32)),
            },
            Ring::Extend(b, m) => b.order().map(|q| q.pow(m.len() as u32)),
        }
    }

    /// The modulus every coordinate is reduced by, if any.
    pub(crate) fn characteristic(&self) -> Option<Z> {
        match self {
            Ring::Integers => None,
            Ring::Residues(n) => Some(n.clone()),
            Ring::Field(f) => match &f.base {
                Base::Rationals => None,
                Base::Modulo(p) => Some(p.clone()),
            },
            Ring::Extend(b, _) => b.characteristic(),
        }
    }

    // Base operations in one multiplication: the kernel multiplies by the
    // root once per coefficient and reduces each time.
    fn cost(&self) -> usize {
        match self {
            Ring::Integers | Ring::Residues(_) => 1,
            Ring::Field(f) => 2 * f.degree() * f.degree(),
            Ring::Extend(b, m) => 2 * m.len() * m.len() * b.cost(),
        }
    }

    pub(crate) fn zero(&self) -> Elem {
        self.int(&Z::zero())
    }

    pub(crate) fn int(&self, n: &Z) -> Elem {
        match self {
            Ring::Integers => vec![whole(n.clone())],
            Ring::Residues(m) => vec![whole(n.mod_floor(m))],
            Ring::Field(f) => f.int(n),
            Ring::Extend(b, m) => {
                let mut v = b.int(n);
                v.resize(b.size() * m.len(), whole(Z::zero()));
                v
            }
        }
    }

    fn parts(&self, a: &Elem) -> Vec<Elem> {
        let Ring::Extend(b, _) = self else {
            unreachable!("only extensions have parts")
        };
        a.chunks(b.size()).map(<[Fraction]>::to_vec).collect()
    }

    pub(crate) fn add(&self, a: &Elem, c: &Elem) -> Elem {
        match self {
            Ring::Integers => vec![whole(&a[0].0 + &c[0].0)],
            Ring::Residues(m) => vec![whole((&a[0].0 + &c[0].0).mod_floor(m))],
            Ring::Field(f) => f.add(a, c),
            Ring::Extend(b, _) => {
                let (x, y) = (self.parts(a), self.parts(c));
                x.iter().zip(&y).flat_map(|(u, v)| b.add(u, v)).collect()
            }
        }
    }

    pub(crate) fn neg(&self, a: &Elem) -> Elem {
        match self {
            Ring::Integers => vec![whole(-&a[0].0)],
            Ring::Residues(m) => vec![whole((-&a[0].0).mod_floor(m))],
            Ring::Field(f) => f.neg(a),
            Ring::Extend(b, _) => self.parts(a).iter().flat_map(|u| b.neg(u)).collect(),
        }
    }

    pub(crate) fn sub(&self, a: &Elem, c: &Elem) -> Elem {
        self.add(a, &self.neg(c))
    }

    pub(crate) fn mul(&self, a: &Elem, c: &Elem) -> Elem {
        match self {
            Ring::Integers => vec![whole(&a[0].0 * &c[0].0)],
            Ring::Residues(m) => vec![whole((&a[0].0 * &c[0].0).mod_floor(m))],
            Ring::Field(f) => f.mul(a, c),
            Ring::Extend(b, m) => {
                let d = m.len();
                let (x, y) = (self.parts(a), self.parts(c));
                let mut p = vec![b.zero(); 2 * d - 1];
                for (i, u) in x.iter().enumerate() {
                    for (j, v) in y.iter().enumerate() {
                        p[i + j] = b.add(&p[i + j], &b.mul(u, v));
                    }
                }
                // r^d = -(m[0] + m[1] r + … + m[d-1] r^(d-1)).
                for k in (d..2 * d - 1).rev() {
                    let top = p[k].clone();
                    for (i, c) in m.iter().enumerate() {
                        p[k - d + i] = b.sub(&p[k - d + i], &b.mul(&top, &b.int(c)));
                    }
                }
                p.truncate(d);
                p.concat()
            }
        }
    }

    pub(crate) fn is_zero(&self, a: &Elem) -> bool {
        a.iter().all(|x| x.0.is_zero())
    }

    /// The adjoined roots, the last one first.
    pub(crate) fn roots(&self) -> Vec<Elem> {
        match self {
            Ring::Integers | Ring::Residues(_) => vec![],
            Ring::Field(f) => f.root().into_iter().collect(),
            Ring::Extend(b, m) => {
                let embed = |mut x: Elem| {
                    x.resize(b.size() * m.len(), whole(Z::zero()));
                    x
                };
                let own = if m.len() == 1 {
                    b.neg(&b.int(&m[0]))
                } else {
                    let mut v = b.zero();
                    v.extend(b.int(&Z::one()));
                    embed(v)
                };
                let mut out = vec![own];
                out.extend(b.roots().into_iter().map(embed));
                out
            }
        }
    }

    pub(crate) fn divide(&self, a: &Elem, c: &Elem) -> Option<Elem> {
        match self {
            Ring::Field(f) => f.div(a, c),
            _ => None,
        }
    }

    pub(crate) fn pow(&self, a: &Elem, k: u32) -> Elem {
        let mut out = self.int(&Z::one());
        for _ in 0..k {
            out = self.mul(&out, a);
        }
        out
    }

    /// Every element of a finite ring.
    pub(crate) fn elements(&self) -> Option<Vec<Elem>> {
        let vectors = |xs: Vec<Elem>, d: usize| {
            let mut out = vec![vec![]];
            for _ in 0..d {
                out = out
                    .iter()
                    .flat_map(|v: &Elem| {
                        xs.iter().map(move |x| {
                            let mut w = v.clone();
                            w.extend(x.iter().cloned());
                            w
                        })
                    })
                    .collect();
            }
            out
        };
        match self {
            Ring::Integers => None,
            Ring::Residues(n) => Some((0..n.to_u64()?).map(|i| vec![whole(Z::from(i))]).collect()),
            Ring::Field(f) => match &f.base {
                Base::Rationals => None,
                Base::Modulo(p) => {
                    let base = (0..p.to_u64()?).map(|i| vec![whole(Z::from(i))]).collect();
                    Some(vectors(base, f.degree()))
                }
            },
            Ring::Extend(b, m) => Some(vectors(b.elements()?, m.len())),
        }
    }
}

/// The ring, from integers, residues, a field, or a nested extension.
pub(crate) fn ring(v: &V) -> Result<Ring> {
    fn read(v: &V, nesting: usize) -> Result<Ring> {
        Ok(match op(v)? {
            ("integers", []) => Ring::Integers,
            ("residues", [n]) => {
                let n = small(n)?;
                ensure!(
                    (2..=RESIDUE_LIMIT).contains(&n),
                    "expected residues modulo 2 to 10^18"
                );
                Ring::Residues(Z::from(n))
            }
            ("rationals" | "modulo" | "adjoin", _) => Ring::Field(exact::field(v)?),
            ("extend", [base, cs @ ..]) => {
                ensure!(nesting < NESTING_LIMIT, "at most three nested extensions");
                let base = read(base, nesting + 1)?;
                ensure!(
                    (1..=DEGREE_LIMIT).contains(&cs.len()),
                    "expected a monic polynomial of degree 1 to 8"
                );
                let m = collect(cs.iter().map(exact::coefficient))?;
                ensure!(
                    base.size() * m.len() <= COORDINATE_LIMIT,
                    "at most 16 coordinates over the base ring"
                );
                Ring::Extend(Box::new(base), m)
            }
            _ => bail!("expected integers, residues, rationals, modulo, adjoin or extend"),
        })
    }
    read(v, 0)
}

/// The candidate's ring, with its primality or irreducibility proof.
pub(crate) fn lean(r: &Ring) -> String {
    let prime = |p: &Z| format!("{p} (Prime.of_test (by decide +kernel))");
    match r {
        Ring::Integers => "Number.integers".into(),
        Ring::Residues(n) => format!("(Number.residues {n})"),
        Ring::Field(f) => match (&f.base, &f.modulus) {
            (Base::Rationals, _) => format!("(Number.Field.infinite {})", exact::lean(f)),
            (Base::Modulo(p), None) => format!("(Number.prime {})", prime(p)),
            (Base::Modulo(p), Some(m)) => {
                let rs: Vec<Z> = m.iter().map(|c| c.mod_floor(p)).collect();
                format!(
                    "(Number.galois {} {} ((Extension.finite_iff (all := List.finRange {p}) \
                     List.mem_finRange _).mp (by decide +kernel)))",
                    prime(p),
                    exact::integers(&rs)
                )
            }
        },
        Ring::Extend(b, m) => format!("(Number.extendInts {} {})", lean(b), exact::integers(m)),
    }
}

type Key = Vec<usize>;
type Table = Map<Key, Elem>;

pub(crate) struct Problem<'a> {
    pub ring: Ring,
    pub part: usize,
    pub n: usize,
    pub expression: &'a V,
    pub queries: &'a [V],
}

fn fixed(v: &V, max: usize) -> Result<usize> {
    Ok(v.as_u64()
        .filter(|&k| k <= max as u64)
        .context("expected a bounded natural number literal")? as usize)
}

fn key(xs: &[V], n: usize) -> Result<Key> {
    ensure!(xs.len() == n, "expected one exponent per coordinate");
    let k = collect(xs.iter().map(|x| fixed(x, TOTAL_DEGREE)))?;
    ensure!(
        k.iter().sum::<usize>() <= TOTAL_DEGREE,
        "total degree exceeds 64"
    );
    Ok(k)
}

fn times(a: &Key, b: &Key) -> Key {
    a.iter().zip(b).map(|(i, j)| i + j).collect()
}

fn level(xs: &[V]) -> Result<usize> {
    Ok(match xs {
        [] => 0,
        [k] => fixed(k, NESTING_LIMIT)?,
        _ => bail!("expected root or root k"),
    })
}

/// The candidate's scalar term, counted towards the size limit.
fn term(v: &V, nodes: &mut usize) -> Result<String> {
    *nodes += 1;
    ensure!(*nodes <= NODE_LIMIT, "polynomial input too large");
    if !v.is_array() {
        return Ok(format!("(Number.Scalar.int {})", number(v)?));
    }
    Ok(match op(v)? {
        ("root", xs) => format!("(Number.Scalar.root {})", level(xs)?),
        ("neg", [a]) => format!("(Number.Scalar.neg {})", term(a, nodes)?),
        ("pow", [a, k]) => format!(
            "(Number.Scalar.pow {} {})",
            term(a, nodes)?,
            exact::power(k)?
        ),
        (name @ ("add" | "sub" | "mul" | "div"), [a, b]) => format!(
            "(Number.Scalar.{name} {} {})",
            term(a, nodes)?,
            term(b, nodes)?
        ),
        _ => bail!("invalid ring scalar"),
    })
}

/// The meaning of a scalar, written directly as partial operations on the
/// ring R, independently of the candidate's term.
fn meaning(v: &V) -> Result<String> {
    if !v.is_array() {
        return Ok(format!(
            "(some ((Lean.Grind.Ring.intCast.intCast {} : R.carrier)))",
            number(v)?
        ));
    }
    Ok(match op(v)? {
        ("root", xs) => format!("(R.roots[{}]?)", level(xs)?),
        ("neg", [a]) => format!("({}.map fun x => -x)", meaning(a)?),
        ("pow", [a, k]) => format!(
            "({}.map fun x => x ^ ({} : Nat))",
            meaning(a)?,
            exact::power(k)?
        ),
        ("div", [a, b]) => format!(
            "({}.bind fun x => {}.bind fun y => R.divide x y)",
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
        _ => bail!("invalid ring scalar"),
    })
}

fn divides(v: &V) -> bool {
    v.as_array()
        .is_some_and(|xs| xs.first() == Some(&j!("div")) || xs.iter().any(divides))
}

// Bound every table before its values are known: the kernel never holds
// more monomials than these shapes, whatever the scalars turn out to be.
struct Budget<'a> {
    ring: &'a Ring,
    n: usize,
    nodes: usize,
    work: usize,
}

impl Budget<'_> {
    fn scalar(&mut self, v: &V) -> Result<()> {
        let mut size = 0;
        term(v, &mut size)?;
        self.nodes += size;
        ensure!(self.nodes <= NODE_LIMIT, "polynomial input too large");
        ensure!(
            matches!(self.ring, Ring::Field(_)) || !divides(v),
            "division is defined only in fields"
        );
        Ok(())
    }

    // Each raw product costs one ring multiplication, and grouping it with
    // the keys of the result costs about twice their number.
    fn product(&mut self, a: &Set<Key>, b: &Set<Key>) -> Result<Set<Key>> {
        let mut keys = Set::new();
        for i in a {
            for j in b {
                let k = times(i, j);
                ensure!(
                    k.iter().sum::<usize>() <= TOTAL_DEGREE,
                    "total degree exceeds 64"
                );
                keys.insert(k);
                ensure!(keys.len() <= MONOMIAL_LIMIT, "too many monomials");
            }
        }
        self.work += a.len() * b.len() * (self.ring.cost() + 2 * keys.len());
        ensure!(self.work <= WORK_LIMIT, "too many coefficient products");
        Ok(keys)
    }

    fn expression(&mut self, e: &V, depth: usize) -> Result<Set<Key>> {
        self.nodes += 1;
        ensure!(
            depth <= DEPTH_LIMIT && self.nodes <= NODE_LIMIT,
            "polynomial expression too large"
        );
        let n = self.n;
        let unit = || Set::from([vec![0; n]]);
        Ok(match op(e) {
            Ok(("monomial", xs)) => Set::from([key(xs, self.n)?]),
            Ok(("neg", [a])) => self.expression(a, depth + 1)?,
            Ok(("add" | "sub", [a, b])) => {
                let mut left = self.expression(a, depth + 1)?;
                left.extend(self.expression(b, depth + 1)?);
                ensure!(left.len() <= MONOMIAL_LIMIT, "too many monomials");
                left
            }
            Ok(("mul", [a, b])) => {
                let (left, right) = (
                    self.expression(a, depth + 1)?,
                    self.expression(b, depth + 1)?,
                );
                self.product(&left, &right)?
            }
            Ok(("pow", [p, k])) => {
                let base = self.expression(p, depth + 1)?;
                let mut out = unit();
                for _ in 0..fixed(k, TOTAL_DEGREE)? {
                    out = self.product(&out, &base)?;
                }
                out
            }
            _ => {
                self.scalar(e)?;
                unit()
            }
        })
    }

    // Evaluating a table costs one power and one product per monomial.
    fn sweep(&self, keys: &Set<Key>) -> usize {
        keys.iter()
            .map(|k| (k.iter().sum::<usize>() + 1) * self.ring.cost())
            .sum()
    }
}

pub(crate) fn parse(e: &V) -> Result<Problem<'_>> {
    let ("ringpoly", [ring, part, size, expression, queries @ ..]) = op(e)? else {
        bail!("expected a polynomial over a ring")
    };
    let ring = self::ring(ring)?;
    let ("part", [j]) = op(part)? else {
        bail!("expected the reported part")
    };
    let part = small(j)?;
    ensure!(
        (0..ring.size() as i128).contains(&part),
        "part outside the ring's coordinates"
    );
    let n = fixed(size, DIMENSION_LIMIT)?;
    ensure!(queries.len() <= QUERY_LIMIT, "too many polynomial queries");
    let mut budget = Budget {
        ring: &ring,
        n,
        nodes: 0,
        work: 0,
    };
    let keys = budget.expression(expression, 1)?;
    let (mut results, mut sweep) = (0, 0);
    for q in queries {
        results += match op(q)? {
            ("coefficient", xs) => {
                key(xs, n)?;
                1
            }
            ("coefficients", []) => keys.len(),
            ("identity", [r]) => {
                budget.expression(r, 1)?;
                1
            }
            ("functional", [r]) => {
                let other = budget.expression(r, 1)?;
                let order = ring
                    .order()
                    .context("functional identity needs a finite ring")?;
                let points = order.pow(n as u32);
                ensure!(
                    points <= Z::from(POINT_LIMIT),
                    "functional identity over more than 4096 points"
                );
                let points = points.to_usize().unwrap();
                sweep += points * (budget.sweep(&keys) + budget.sweep(&other));
                ensure!(sweep <= SWEEP_LIMIT, "functional identity too large");
                1
            }
            ("evaluate", xs) => {
                ensure!(xs.len() == n, "expected one value per coordinate");
                for x in xs {
                    budget.scalar(x)?;
                }
                budget.work += budget.sweep(&keys);
                ensure!(budget.work <= WORK_LIMIT, "too many coefficient products");
                1
            }
            _ => bail!("invalid polynomial query"),
        };
        ensure!(results <= QUERY_LIMIT, "too many polynomial results");
    }
    Ok(Problem {
        ring,
        part: part as usize,
        n,
        expression,
        queries,
    })
}

pub(crate) fn raw(e: &V) -> Result<String> {
    fn emit(e: &V, n: usize) -> Result<String> {
        Ok(match op(e) {
            Ok(("monomial", xs)) => format!(
                "(some (RingPolynomial.Expr.monomial (n := {n}) (R := R.carrier) ⟨{:?}, by decide⟩))",
                key(xs, n)?
            ),
            Ok((op @ ("add" | "sub" | "mul"), [p, q])) => format!(
                "({}.bind (fun a => {}.map (RingPolynomial.Expr.{op} a)))",
                emit(p, n)?,
                emit(q, n)?
            ),
            Ok(("neg", [p])) => format!(
                "({}.map (RingPolynomial.Expr.mul (.const (-1))))",
                emit(p, n)?
            ),
            Ok(("pow", [p, k])) => format!(
                "({}.map (fun a => RingPolynomial.Expr.pow a {}))",
                emit(p, n)?,
                fixed(k, TOTAL_DEGREE)?
            ),
            _ => format!(
                "((Number.Scalar.value R {}).map (RingPolynomial.Expr.const (n := {n})))",
                term(e, &mut 0)?
            ),
        })
    }
    let s = parse(e)?;
    let n = s.n;
    let queries = collect(s.queries.iter().map(|q| {
        Ok(match op(q)? {
            ("coefficients", []) => ".coefficients".into(),
            ("coefficient", xs) => format!("(.coefficient ⟨{:?}, by decide⟩)", key(xs, n)?),
            ("identity", [p]) => format!("(.identity {})", emit(p, n)?),
            ("functional", [p]) => format!("(.functional {})", emit(p, n)?),
            ("evaluate", xs) => {
                let terms = collect(
                    xs.iter()
                        .map(|x| Ok(format!("(Number.Scalar.value R {})", term(x, &mut 0)?))),
                )?;
                format!("(.evaluate [{}])", terms.join(", "))
            }
            _ => bail!("invalid polynomial query"),
        })
    }))?;
    Ok(format!(
        "(let R : Number.Ring := {}; RingPolynomial.solve R {} {n} {} [{}])",
        lean(&s.ring),
        s.part,
        emit(s.expression, n)?,
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    fn vector(xs: &[V]) -> Result<String> {
        let es = collect(xs.iter().map(|v| Ok(int(v)?.to_string())))?;
        Ok(format!("⟨[{}], by decide⟩", es.join(", ")))
    }
    fn expression(v: &V, d: usize) -> Result<String> {
        let read = |x| expression(x, d);
        Ok(match op(v) {
            Ok(("monomial", es)) => format!(
                "(some (RingPolynomial.Expr.monomial (n := {d}) (R := R.carrier) {}))",
                vector(es)?
            ),
            Ok((name @ ("mul" | "sub" | "add"), [a, b])) => format!(
                "(Option.bind {} (fun u => Option.map (fun v => RingPolynomial.Expr.{name} u v) {}))",
                read(a)?,
                read(b)?
            ),
            Ok(("pow", [a, k])) => format!(
                "(Option.map (fun u => RingPolynomial.Expr.pow u {}) {})",
                int(k)?,
                read(a)?
            ),
            Ok(("neg", [a])) => format!(
                "(Option.map (fun u => RingPolynomial.Expr.mul (.const (-1)) u) {})",
                read(a)?
            ),
            _ => format!(
                "(Option.map (RingPolynomial.Expr.const (n := {d})) {})",
                meaning(v)?
            ),
        })
    }
    let s = parse(e)?;
    let d = s.n;
    let mut qs = vec![];
    for q in s.queries {
        qs.push(match op(q)? {
            ("evaluate", xs) => {
                let vs = collect(xs.iter().map(meaning))?;
                format!("(.evaluate [{}])", vs.join(", "))
            }
            ("identity", [other]) => format!("(.identity {})", expression(other, d)?),
            ("functional", [other]) => format!("(.functional {})", expression(other, d)?),
            ("coefficient", es) => format!("(.coefficient {})", vector(es)?),
            ("coefficients", []) => ".coefficients".into(),
            _ => bail!("unrecognized polynomial question"),
        });
    }
    Ok(format!(
        "(let R : Number.Ring := {}; RingPolynomial.reading R {} {d} {} [{}])",
        reference::ring(&op(e)?.1[0])?,
        s.part,
        expression(s.expression, d)?,
        qs.join(", ")
    ))
}

fn power(k: &V) -> Result<u32> {
    Ok(fixed(k, TOTAL_DEGREE)? as u32)
}

fn bounded(x: Elem) -> Result<Elem> {
    ensure!(
        x.iter()
            .all(|c| c.0.bits() <= BIT_LIMIT && c.1.bits() <= BIT_LIMIT),
        "ring coefficients too large"
    );
    Ok(x)
}

/// Scalars in the ring: integers, the root and the ring operations.
pub(crate) fn eval(r: &Ring, v: &V) -> Result<Option<Elem>> {
    if !v.is_array() {
        return Ok(Some(r.int(&Z::from(small(v)?))));
    }
    Ok(match op(v)? {
        ("root", xs) => r.roots().into_iter().nth(level(xs)?),
        ("neg", [a]) => eval(r, a)?.map(|x| r.neg(&x)),
        ("pow", [a, k]) => {
            let k = power(k)?;
            match eval(r, a)? {
                Some(x) => Some(bounded(r.pow(&x, k))?),
                None => None,
            }
        }
        (name @ ("add" | "sub" | "mul" | "div"), [a, b]) => {
            let (Some(x), Some(y)) = (eval(r, a)?, eval(r, b)?) else {
                return Ok(None);
            };
            let z = match name {
                "add" => Some(r.add(&x, &y)),
                "sub" => Some(r.sub(&x, &y)),
                "mul" => Some(r.mul(&x, &y)),
                _ => r.divide(&x, &y),
            };
            match z {
                Some(z) => Some(bounded(z)?),
                None => None,
            }
        }
        _ => bail!("invalid ring scalar"),
    })
}

fn accumulate(r: &Ring, out: &mut Table, key: Key, value: Elem) -> Result<()> {
    let sum = match out.remove(&key) {
        Some(prev) => bounded(r.add(&prev, &value))?,
        None => value,
    };
    if !r.is_zero(&sum) {
        out.insert(key, sum);
    }
    Ok(())
}

fn product(r: &Ring, a: &Table, b: &Table) -> Result<Table> {
    let mut out = Table::new();
    for (i, u) in a {
        for (j, v) in b {
            accumulate(r, &mut out, times(i, j), bounded(r.mul(u, v))?)?;
        }
    }
    Ok(out)
}

/// The sparse expansion, in the kernel's order: powers multiply one factor
/// at a time.
pub(crate) fn expand(r: &Ring, e: &V, n: usize) -> Result<Option<Table>> {
    let unit = || vec![0; n];
    let child = |p| expand(r, p, n);
    Ok(Some(match op(e) {
        Ok(("monomial", xs)) => Table::from([(key(xs, n)?, r.int(&Z::one()))]),
        Ok(("neg", [p])) => {
            let Some(a) = child(p)? else {
                return Ok(None);
            };
            a.into_iter().map(|(k, v)| (k, r.neg(&v))).collect()
        }
        Ok((name @ ("add" | "sub" | "mul"), [p, q])) => {
            let (Some(mut a), Some(b)) = (child(p)?, child(q)?) else {
                return Ok(None);
            };
            if name == "mul" {
                product(r, &a, &b)?
            } else {
                for (k, v) in b {
                    let v = if name == "sub" { r.neg(&v) } else { v };
                    accumulate(r, &mut a, k, v)?;
                }
                a
            }
        }
        Ok(("pow", [p, k])) => {
            let Some(base) = child(p)? else {
                return Ok(None);
            };
            let mut out = Table::from([(unit(), r.int(&Z::one()))]);
            for _ in 0..power(k)? {
                out = product(r, &out, &base)?;
            }
            out
        }
        _ => {
            let Some(v) = eval(r, e)? else {
                return Ok(None);
            };
            let mut out = Table::new();
            accumulate(r, &mut out, unit(), v)?;
            out
        }
    }))
}

/// The value of a table at a point.
pub(crate) fn at(r: &Ring, table: &Table, point: &[Elem]) -> Result<Elem> {
    let mut total = r.zero();
    for (k, c) in table {
        let mut term = c.clone();
        for (x, &e) in point.iter().zip(k) {
            term = bounded(r.mul(&term, &r.pow(x, e as u32)))?;
        }
        total = bounded(r.add(&total, &term))?;
    }
    Ok(total)
}

fn indicator(b: bool) -> Option<Fraction> {
    Some(whole(Z::from(u8::from(b))))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let s = parse(e)?;
    let (r, n) = (&s.ring, s.n);
    let Some(table) = expand(r, s.expression, n)? else {
        return Ok(vec![]);
    };
    let part = |x: &Elem| Some(x[s.part].clone());
    let mut out = vec![];
    for q in s.queries {
        match op(q)? {
            ("coefficient", xs) => {
                let k = key(xs, n)?;
                out.push(part(&table.get(&k).cloned().unwrap_or_else(|| r.zero())));
            }
            ("coefficients", []) => out.extend(
                table
                    .values()
                    .map(|c| c[s.part].clone())
                    .collect::<Set<_>>()
                    .into_iter()
                    .map(Some),
            ),
            ("identity", [other]) => {
                out.push(expand(r, other, n)?.and_then(|t| indicator(t == table)))
            }
            ("functional", [other]) => {
                let Some(t) = expand(r, other, n)? else {
                    out.push(None);
                    continue;
                };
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
                let mut agree = true;
                for p in &points {
                    if at(r, &table, p)? != at(r, &t, p)? {
                        agree = false;
                        break;
                    }
                }
                out.push(indicator(agree));
            }
            ("evaluate", xs) => {
                let point: Option<Vec<Elem>> = collect(xs.iter().map(|x| eval(r, x)))?
                    .into_iter()
                    .collect();
                out.push(match point {
                    Some(p) => part(&at(r, &table, &p)?),
                    None => None,
                });
            }
            _ => bail!("invalid polynomial query"),
        }
    }
    Ok(out)
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests;
