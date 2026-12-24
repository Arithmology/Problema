//! Ratios of affine quantities, in x alone or in several unknowns with an
//! observed quantity. Rust combines solution sets by set algebra. Lean
//! instead tests exceptional points, and for several unknowns eliminates
//! each branch of the disjunctive normal form.
use super::*;
use fractions::Fraction;
use model::{Kind, Model};

fn variable_x(v: &V) -> bool {
    v == &j!(["var", "x"])
}

// A quantity is a known value, x, a*x, x+b or a*x+b.
pub(crate) fn coefficients(v: &V) -> (V, V) {
    if variable_x(v) {
        return (j!(1), j!(0));
    }
    if let Ok(("mul", [a, x])) = op(v)
        && variable_x(x)
    {
        return (a.clone(), j!(0));
    }
    if let Ok(("add", [term, b])) = op(v) {
        if variable_x(term) {
            return (j!(1), b.clone());
        }
        if let Ok(("mul", [a, x])) = op(term)
            && variable_x(x)
        {
            return (a.clone(), b.clone());
        }
    }
    (j!(0), v.clone())
}

fn compile(e: &V, depth: usize, size: &mut usize) -> Result<String> {
    *size += 1;
    ensure!(depth <= 12 && *size <= 127, "ratio formula too large");
    Ok(match op(e)? {
        (op @ ("and" | "or"), [p, q]) => {
            let code = if op == "and" { "both" } else { "either" };
            format!(
                "(Ratio.Formula.{code} {} {})",
                compile(p, depth + 1, size)?,
                compile(q, depth + 1, size)?
            )
        }
        ("eq", [lhs, r]) => {
            let ("div", [num, den]) = op(lhs)? else {
                bail!("expected a ratio on the left")
            };
            let (a, b) = coefficients(num);
            let (c, d) = coefficients(den);
            let args = collect(
                [&a, &b, &c, &d, r]
                    .into_iter()
                    .map(|x| Ok(format!("{}.eval", fractions::term(x, depth + 1, size)?))),
            )?;
            format!("(Ratio.Formula.ratio {})", args.join(" "))
        }
        _ => bail!("expected a proportion or a binary conjunction or disjunction"),
    })
}
pub(crate) fn formula(e: &V) -> Result<String> {
    let ("ratios", [tree]) = op(e)? else {
        bail!("expected one ratio formula")
    };
    compile(tree, 1, &mut 0)
}
pub(crate) fn criterion(e: &V, b: &str) -> Result<(String, String)> {
    let (f, theorem) = if several(e) {
        (problem(e)?, "Proportion.Problem.criterion")
    } else {
        (formula(e)?, "Ratio.Formula.criterion")
    };
    let s = format!("{f}.space");
    let xs = format!("{s}.exceptions.values");
    Ok((
        format!("{s}.outside = false ∧ {xs} ≠ [] ∧ {xs}.all (Fraction.upper {b}) = true"),
        format!("{theorem} {f} {b}"),
    ))
}

// Several unknowns: ["ratios", formula, ["observe", quantity]]. The unknowns
// are the distinct variable names, sorted. Every affine quantity lists one
// coefficient per unknown and then its constant, and a missing term is zero.
pub(crate) const UNKNOWNS: usize = 6;
const BRANCHES: usize = 64;
const NODES: usize = 1024;

pub(crate) fn several(e: &V) -> bool {
    e[0] == "ratios" && e[2][0] == "observe"
}

fn variable(v: &V) -> bool {
    v.as_array()
        .is_some_and(|xs| xs.first() == Some(&j!("var")))
}

fn closed(v: &V) -> bool {
    v.as_array()
        .is_none_or(|xs| !variable(v) && xs.iter().skip(1).all(closed))
}

fn gather(v: &V, out: &mut Set<String>) -> Result<()> {
    if variable(v) {
        let [_, name] = array(v)? else {
            bail!("invalid unknown")
        };
        let name = string(name)?;
        ensure!(
            name != "x"
                && name.len() <= 8
                && name.starts_with(|c: char| c.is_ascii_lowercase())
                && name
                    .chars()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit()),
            "unknowns are short lowercase names other than x"
        );
        out.insert(name.into());
    } else if let Some(xs) = v.as_array() {
        for x in xs.iter().skip(1) {
            gather(x, out)?;
        }
    }
    Ok(())
}

pub(crate) fn unknowns(e: &V) -> Result<Vec<String>> {
    let ("ratios", [tree, observed]) = op(e)? else {
        bail!("expected a ratio formula and an observation")
    };
    let ("observe", [q]) = op(observed)? else {
        bail!("expected one observed quantity")
    };
    let mut names = Set::new();
    gather(tree, &mut names)?;
    gather(q, &mut names)?;
    ensure!(names.len() <= UNKNOWNS, "at most {UNKNOWNS} unknowns");
    Ok(names.into_iter().collect())
}

/// Coefficient terms for each unknown, then the constant term.
#[derive(Clone)]
pub(crate) struct Affine(Vec<Option<V>>);

impl Affine {
    fn map(self, f: impl Fn(V) -> V) -> Self {
        Self(self.0.into_iter().map(|t| t.map(&f)).collect())
    }

    fn join(self, other: Self, op: &str) -> Self {
        Self(
            self.0
                .into_iter()
                .zip(other.0)
                .map(|(a, b)| match (a, b) {
                    (Some(a), Some(b)) => Some(j!([op, a, b])),
                    (None, Some(b)) if op == "sub" => Some(j!(["neg", b])),
                    (a, b) => a.or(b),
                })
                .collect(),
        )
    }

    pub(crate) fn terms(&self) -> impl Iterator<Item = V> + '_ {
        self.0.iter().map(|t| t.clone().unwrap_or(j!(0)))
    }

    // Undefined when any term is undefined, as in Proportion.Affine.value.
    pub(crate) fn numeric(&self) -> Result<Option<Vec<Fraction>>> {
        Ok(collect(self.terms().map(|t| fractions::eval(&t)))?
            .into_iter()
            .collect())
    }
}

pub(crate) fn affine(v: &V, names: &[String]) -> Result<Affine> {
    let n = names.len();
    if closed(v) {
        let mut out = vec![None; n + 1];
        out[n] = Some(v.clone());
        return Ok(Affine(out));
    }
    let part = |v| affine(v, names);
    Ok(match op(v)? {
        ("var", [u]) => {
            let u = string(u)?;
            let i = names.iter().position(|x| x == u);
            let mut out = vec![None; n + 1];
            out[i.context("undeclared unknown")?] = Some(j!(1));
            Affine(out)
        }
        ("add", [first, rest @ ..]) if !rest.is_empty() => {
            let mut s = part(first)?;
            for r in rest {
                s = s.join(part(r)?, "add");
            }
            s
        }
        ("sub", [a, b]) => part(a)?.join(part(b)?, "sub"),
        ("neg", [a]) => part(a)?.map(|t| j!(["neg", t])),
        ("mul", [c, a]) if closed(c) => part(a)?.map(|t| j!(["mul", c, t])),
        ("mul", [a, c]) if closed(c) => part(a)?.map(|t| j!(["mul", t, c])),
        ("div", [a, c]) if closed(c) => part(a)?.map(|t| j!(["div", t, c])),
        _ => bail!("expected an affine quantity in the unknowns"),
    })
}

fn branches(e: &V) -> Result<usize> {
    Ok(match op(e)? {
        ("and", [p, q]) => branches(p)?.saturating_mul(branches(q)?),
        ("or", [p, q]) => branches(p)?.saturating_add(branches(q)?),
        _ => 1,
    })
}

fn lean_affine(a: &Affine, nodes: &mut usize) -> Result<String> {
    let mut terms = vec![];
    for t in a.terms() {
        let mut size = 0;
        terms.push(format!("{}.eval", fractions::term(&t, 1, &mut size)?));
        *nodes += size;
        ensure!(*nodes <= NODES, "proportion expressions too large");
    }
    let constant = terms.pop().context("missing constant")?;
    Ok(format!(
        "(Proportion.Affine.mk [{}] {constant})",
        terms.join(", ")
    ))
}

fn problem_tree(
    e: &V,
    names: &[String],
    depth: usize,
    size: &mut usize,
    nodes: &mut usize,
) -> Result<String> {
    *size += 1;
    ensure!(depth <= 12 && *size <= 127, "ratio formula too large");
    Ok(match op(e)? {
        (op @ ("and" | "or"), [p, q]) => {
            let code = if op == "and" { "both" } else { "either" };
            format!(
                "(Proportion.Formula.{code} {} {})",
                problem_tree(p, names, depth + 1, size, nodes)?,
                problem_tree(q, names, depth + 1, size, nodes)?
            )
        }
        ("eq", [lhs, r]) => {
            let ("div", [num, den]) = op(lhs)? else {
                bail!("expected a ratio on the left")
            };
            ensure!(closed(r), "the rate must be a known value");
            let mut used = 0;
            let rate = fractions::term(r, depth + 1, &mut used)?;
            *nodes += used;
            format!(
                "(Proportion.Formula.ratio {} {} {rate}.eval)",
                lean_affine(&affine(num, names)?, nodes)?,
                lean_affine(&affine(den, names)?, nodes)?
            )
        }
        _ => bail!("expected a proportion or a binary conjunction or disjunction"),
    })
}

pub(crate) fn problem(e: &V) -> Result<String> {
    let names = unknowns(e)?;
    ensure!(
        branches(&e[1])? <= BRANCHES,
        "at most {BRANCHES} alternatives after distributing conjunctions"
    );
    let mut nodes = 0;
    let tree = problem_tree(&e[1], &names, 1, &mut 0, &mut nodes)?;
    let observed = lean_affine(&affine(&e[2][1], &names)?, &mut nodes)?;
    Ok(format!(
        "(Proportion.Problem.mk {} {tree} {observed})",
        names.len()
    ))
}

// Membership in the observed values. One unknown evaluates the formula.
pub(crate) fn member(e: &V, w: &str) -> String {
    if several(e) {
        format!("by change expr.holds {w}; exact (expr.holds_iff {w}).mpr (by decide +kernel)")
    } else {
        format!("by change expr.test {w} = true; decide +kernel")
    }
}

pub(crate) fn model(p: &V) -> Result<Model> {
    let q = string(&p["ask"])?;
    if q == "prove-le" {
        fields(p, &["where", "ask", "bound"])?;
    } else {
        fields(p, &["where", "ask"])?;
    }
    let e = &p["where"];
    let expr = if several(e) { problem(e)? } else { formula(e)? };
    let mut defs = format!("def expr := {expr}\ndef region := expr.space\n");
    let (query, stmt) = match q {
        "one" | "unique" | "all" | "count" => (format!(".{q}"), format!("(Ask.{q} expr.holds)")),
        "classify" => (".classifySize".into(), "(classifySize expr.holds)".into()),
        "min" | "max" => {
            let cost = if q == "min" {
                "region.cost"
            } else {
                "(fun x => -region.cost x)"
            };
            (
                format!("(.{q} region.cost)"),
                format!("(Ask.optimize expr.holds {cost})"),
            )
        }
        "prove-le" => {
            defs += &format!("def bound := {}\n", fractions::bound(p)?);
            (
                "(.prove (fun x => Fraction.upper bound x = true))".into(),
                "(Ask.prove (∀ x, expr.holds x → Fraction.upper bound x = true))".into(),
            )
        }
        _ => bail!("invalid ratio question"),
    };
    defs += &format!("def compiled := Meaning.mk (X := Rat) none expr.holds {query}\n");
    Ok(Model {
        kind: Kind::Ratio,
        rational: None,
        defs,
        stmt,
        sets: None,
        vars: Map::new(),
        axes: vec![],
        volume: 1,
    })
}

#[derive(Default)]
pub(crate) struct Space {
    pub outside: bool,
    pub points: Set<Fraction>,
}

impl Space {
    pub fn contains(&self, x: &Fraction) -> bool {
        self.outside != self.points.contains(x)
    }

    fn combine(&self, other: &Self, both: bool) -> Self {
        let join = |p, q| if both { p && q } else { p || q };
        let outside = join(self.outside, other.outside);
        let points = self
            .points
            .union(&other.points)
            .filter(|x| join(self.contains(x), other.contains(x)) != outside)
            .cloned()
            .collect();
        Self { outside, points }
    }

    // One of k+1 consecutive integers must avoid k excluded values.
    pub fn first(&self) -> Option<Fraction> {
        if self.outside {
            (0..=self.points.len())
                .map(|i| Fraction(Z::from(i), Z::one()))
                .find(|x| self.contains(x))
        } else {
            self.points.first().cloned()
        }
    }

    pub fn count(&self) -> V {
        if self.outside {
            j!("infinite")
        } else {
            j!(self.points.len())
        }
    }

    pub fn listing(&self) -> V {
        let mut items = Vec::new();
        if self.outside {
            items.push(j!("rationals-except"));
        }
        items.extend(self.points.iter().map(Fraction::pair));
        V::Array(items)
    }

    pub fn violates(&self, b: Option<&Fraction>) -> Option<Fraction> {
        let Some(b) = b else { return self.first() };
        if !self.outside {
            return self.points.last().filter(|x| *x > b).cloned();
        }
        let k = b.0.div_floor(&b.1);
        (1..=self.points.len() + 1)
            .map(|i| Fraction(&k + i, Z::one()))
            .find(|x| self.contains(x))
    }
}

fn atom(num: &V, den: &V, rate: &V) -> Result<Space> {
    let (a, b) = coefficients(num);
    let (c, d) = coefficients(den);
    let [Some(a), Some(b), Some(c), Some(d), Some(r)] = [
        fractions::eval(&a)?,
        fractions::eval(&b)?,
        fractions::eval(&c)?,
        fractions::eval(&d)?,
        fractions::eval(rate)?,
    ] else {
        return Ok(Space::default());
    };
    if c.0.is_zero() && d.0.is_zero() {
        return Ok(Space::default());
    }
    // Clear each pair's denominators to get A*x + B = 0. Exclude the
    // original pole even when both coefficients cancel.
    let slope = &a.0 * &c.1 * &r.1 - &r.0 * &c.0 * &a.1;
    let offset = &b.0 * &d.1 * &r.1 - &r.0 * &d.0 * &b.1;
    let pole = Fraction::new(-&d.0 * &c.1, &c.0 * &d.1);
    if slope.is_zero() {
        return Ok(if offset.is_zero() {
            Space {
                outside: true,
                points: pole.into_iter().collect(),
            }
        } else {
            Space::default()
        });
    }
    let root = Fraction::new(-offset * a.1 * c.1, slope * b.1 * d.1);
    Ok(Space {
        outside: false,
        points: root
            .into_iter()
            .filter(|x| Some(x) != pole.as_ref())
            .collect(),
    })
}

fn solve_tree(e: &V) -> Result<Space> {
    match op(e)? {
        (kind @ ("and" | "or"), [p, q]) => {
            Ok(solve_tree(p)?.combine(&solve_tree(q)?, kind == "and"))
        }
        ("eq", [lhs, r]) => atom(&lhs[1], &lhs[2], r),
        _ => bail!("invalid ratio formula"),
    }
}

pub(crate) fn solve(e: &V) -> Result<Space> {
    if several(e) {
        return solve_problem(e);
    }
    solve_tree(&e[1])
}

fn zero() -> Fraction {
    Fraction(Z::zero(), Z::one())
}
fn add(a: &Fraction, b: &Fraction) -> Fraction {
    Fraction::new(&a.0 * &b.1 + &b.0 * &a.1, &a.1 * &b.1).expect("positive denominators")
}
fn mul(a: &Fraction, b: &Fraction) -> Fraction {
    Fraction::new(&a.0 * &b.0, &a.1 * &b.1).expect("positive denominators")
}
fn neg(a: &Fraction) -> Fraction {
    Fraction(-&a.0, a.1.clone())
}
fn div(a: &Fraction, b: &Fraction) -> Option<Fraction> {
    Fraction::new(&a.0 * &b.1, &a.1 * &b.0)
}
fn inner(a: &[Fraction], b: &[Fraction]) -> Fraction {
    a.iter()
        .zip(b)
        .fold(zero(), |s, (x, y)| add(&s, &mul(x, y)))
}

// An equation [rhs | coefficients] with a denominator [coefficients | constant].
#[derive(Clone)]
struct Lit {
    row: Vec<Fraction>,
    pole: Vec<Fraction>,
}

fn literals(e: &V, names: &[String]) -> Result<Vec<Vec<Option<Lit>>>> {
    Ok(match op(e)? {
        ("and", [p, q]) => {
            let (l, r) = (literals(p, names)?, literals(q, names)?);
            l.iter()
                .flat_map(|a| r.iter().map(move |b| [a.clone(), b.clone()].concat()))
                .collect()
        }
        ("or", [p, q]) => [literals(p, names)?, literals(q, names)?].concat(),
        ("eq", [lhs, rate]) => {
            let ("div", [num, den]) = op(lhs)? else {
                bail!("expected a ratio on the left")
            };
            let n = names.len();
            let parts = (
                affine(num, names)?.numeric()?,
                affine(den, names)?.numeric()?,
                fractions::eval(rate)?,
            );
            let lit = if let (Some(a), Some(c), Some(r)) = parts {
                // a·v + a₀ = r(c·v + c₀) and c·v + c₀ ≠ 0.
                let rhs = add(&mul(&r, &c[n]), &neg(&a[n]));
                let coeffs = (0..n).map(|i| add(&a[i], &neg(&mul(&r, &c[i]))));
                Some(Lit {
                    row: [rhs].into_iter().chain(coeffs).collect(),
                    pole: c,
                })
            } else {
                None
            };
            vec![vec![lit]]
        }
        _ => bail!("invalid ratio formula"),
    })
}

// The observed values on one branch: solve the equations, then remove the
// values at which a denominator proportional to the observation vanishes.
fn image(n: usize, branch: &[Option<Lit>], o: &[Fraction], f: &Fraction) -> Result<Space> {
    let Some(lits) = branch.iter().cloned().collect::<Option<Vec<_>>>() else {
        return Ok(Space::default());
    };
    let mut rows: Vec<_> = lits.iter().map(|l| l.row.clone()).collect();
    let (pivots, rank) = crate::linsolve::reduce(&mut rows, n)?;
    if rows[rank..].iter().any(|r| !r[0].0.is_zero()) {
        return Ok(Space::default());
    }
    let entry = |j: usize, k: Option<usize>| {
        pivots[j].map_or_else(zero, |r| match k {
            None => rows[r][0].clone(),
            Some(k) => neg(&rows[r][k + 1]),
        })
    };
    let v0: Vec<_> = (0..n).map(|j| entry(j, None)).collect();
    let basis: Vec<Vec<_>> = (0..n)
        .filter(|&k| pivots[k].is_none())
        .map(|k| {
            (0..n)
                .map(|j| {
                    if j == k {
                        Fraction(Z::one(), Z::one())
                    } else {
                        entry(j, Some(k))
                    }
                })
                .collect()
        })
        .collect();
    let flat = |c: &[Fraction]| basis.iter().all(|d| inner(c, d).0.is_zero());
    let value = |q: &[Fraction]| add(&inner(&q[..n], &v0), &q[n]);
    if lits
        .iter()
        .any(|l| flat(&l.pole[..n]) && value(&l.pole).0.is_zero())
    {
        return Ok(Space::default());
    }
    let at = add(&inner(o, &v0), f);
    let Some(d) = basis.iter().find(|d| !inner(o, d).0.is_zero()) else {
        return Ok(Space {
            outside: false,
            points: [at].into(),
        });
    };
    let k = inner(o, d);
    let d: Vec<_> = collect(d.iter().map(|x| div(x, &k).context("zero direction")))?;
    let mut points = Set::new();
    for l in &lits {
        let lambda = inner(&l.pole[..n], &d);
        let rest: Vec<_> = (0..n)
            .map(|i| add(&l.pole[i], &neg(&mul(&lambda, &o[i]))))
            .collect();
        if let Some(shift) = div(&value(&l.pole), &lambda)
            && flat(&rest)
        {
            points.insert(add(&at, &neg(&shift)));
        }
    }
    Ok(Space {
        outside: true,
        points,
    })
}

fn solve_problem(e: &V) -> Result<Space> {
    let names = unknowns(e)?;
    let n = names.len();
    ensure!(branches(&e[1])? <= BRANCHES, "too many alternatives");
    let Some(observed) = affine(&e[2][1], &names)?.numeric()? else {
        return Ok(Space::default());
    };
    let mut s = Space::default();
    for branch in literals(&e[1], &names)? {
        s = s.combine(&image(n, &branch, &observed[..n], &observed[n])?, false);
    }
    Ok(s)
}

// Check every exception and one ordinary point. For different upper
// bounds, sample the interval between them until a point avoids all holes.
pub(crate) fn candidates(a: &V, b: &V) -> Result<Vec<V>> {
    let l = solve(&a["where"])?;
    let r = solve(&b["where"])?;
    let mut xs: Set<_> = l.points.union(&r.points).cloned().collect();
    if l.outside != r.outside {
        let outside = Space {
            outside: true,
            points: xs.clone(),
        };
        xs.extend(outside.first());
    } else if l.outside && has(a, "bound") {
        let common = l.combine(&r, true);
        match (fractions::eval(&a["bound"])?, fractions::eval(&b["bound"])?) {
            (Some(x), Some(y)) if x != y => {
                let (lo, mut hi) = if x < y { (x, y) } else { (y, x) };
                while !common.contains(&hi) {
                    hi = Fraction::new(&lo.0 * &hi.1 + &hi.0 * &lo.1, &lo.1 * &hi.1 * 2)
                        .context("invalid midpoint")?;
                }
                xs.insert(hi);
            }
            (Some(x), None) | (None, Some(x)) => {
                let floor = x.0.div_floor(&x.1);
                xs.extend(
                    (0..=common.points.len())
                        .map(|i| Fraction(&floor - i, Z::one()))
                        .find(|x| common.contains(x)),
                );
            }
            _ => (),
        }
    }
    Ok(xs.iter().map(Fraction::pair).collect())
}

pub(crate) fn proofs(p: &V, b: &V, only: Judgment) -> Result<verify::Proofs> {
    use verify::common_answer;
    let q = string(&p["ask"])?;
    let method = match q {
        "one" => "choose",
        "unique" => "single",
        "min" => "minimum",
        "max" => "maximum",
        "prove-le" => "upper bound",
        _ => "",
    };
    let mut proofs = verify::Proofs::default();
    let reduce = |rule: &str| format!("by rw [expr.exact]; exact {rule}");
    let multi = several(&p["where"]);
    let member = |w: &str| member(&p["where"], w);
    if let Some(reason) = b.get("refutation") {
        proofs.coherence = match (q, op(reason)?) {
            ("one" | "unique" | "min" | "max", ("reduce", [])) => {
                reduce(&format!("region.{method}.no (by decide +kernel)"))
            }
            ("prove-le", ("counterexample", [x])) => {
                let w = fractions::witness(x)?;
                format!(
                    "by\n  intro h\n  have bad : Fraction.upper bound {w} = false := by decide +kernel\n  exact Bool.false_ne_true (bad.symm.trans (h {w} ({})))",
                    member(&w)
                )
            }
            _ => bail!("invalid ratio refutation"),
        };
        return Ok(proofs);
    }
    if only != Judgment::Validity {
        proofs.coherence = match (q, op(&b["coherence"])?) {
            ("all" | "count" | "classify", ("total", [])) => "True.intro".into(),
            ("one" | "unique" | "min" | "max" | "prove-le", ("reduce", [])) => {
                reduce(&format!("(region.{method}).coherent (by decide +kernel)"))
            }
            _ => bail!("invalid ratio coherence"),
        };
    }
    if only == Judgment::Coherence {
        return Ok(proofs);
    }
    let a = &b["answer"];
    if q == "all" {
        let items = array(a)?;
        let outside = items.first().is_some_and(|x| x == "rationals-except");
        let xs = &items[usize::from(outside)..];
        ensure!(xs.len() <= limits::LIST, "too many exceptional values");
        let terms = collect(xs.iter().map(fractions::witness))?.join(", ");
        let args = format!("{outside} ([{terms}] : List Rat)");
        proofs.answer = format!("(Ratio.listing {args})");
        proofs.validity = if let Some(row) = b.get("counterexample") {
            let w = fractions::witness(row)?;
            let sign = if outside { "∉" } else { "∈" };
            let link = if multi {
                format!("((h {w}).trans (expr.holds_iff {w}))")
            } else {
                format!("(h {w})")
            };
            format!(
                "by\n  intro h\n  have bad : ¬ ({w} {sign} ([{terms}] : List Rat) ↔ expr.test {w} = true) := by decide +kernel\n  exact bad {link}"
            )
        } else {
            ensure!(
                b["validity"] == j!(["extensional"]),
                "expected extensional proof"
            );
            reduce(&format!(
                "region.listed {args} (by decide +kernel) (by decide +kernel) (by decide +kernel)"
            ))
        };
        return Ok(proofs);
    }
    ensure!(!has(b, "counterexample"), "expected a set comparison");
    proofs.answer = if matches!(q, "one" | "unique" | "min" | "max") {
        fractions::witness(a)?
    } else {
        common_answer(q, a)?
    };
    let w = &proofs.answer;
    proofs.validity = match (q, op(&b["validity"])?) {
        ("one" | "unique", ("member", [])) => member(w),
        ("min" | "max", ("optimal", [])) | ("prove-le", ("reduce", [])) => reduce(&format!(
            "((region.{method}).yes {w} (by decide +kernel)).validity"
        )),
        ("count", ("reduce", [])) => reduce(&format!(
            "(region.cardinality.yes {w} (by decide +kernel)).validity"
        )),
        ("classify", ("size", [n])) => reduce(&format!(
            "region.classified {} {w} (by decide +kernel) rfl",
            common_answer("count", n)?
        )),
        _ => bail!("invalid ratio validity"),
    };
    Ok(proofs)
}
