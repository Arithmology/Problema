//! Polynomial evolution systems. The solver keeps one sparse series for the
//! whole of space. Lean instead expands every unknown around each point.
use super::*;
use fractions::Fraction;
use std::cell::{Cell, RefCell};

pub(crate) const WORDING: &str = "Choose $x from distinct defined observations of a polynomial system in time t and the listed space variables. The solution at a point is the unique formal power series around it at the start. In d the first argument is an unknown and the rest are the variables to differentiate by, where t(k) repeats t k times. Each equation gives one time derivative of an unknown, using only lower time derivatives on its right side. Its initial expressions are the unknown and its lower time derivatives at the start. An undefined start or constant in the system gives no observations. Each group under at has a time, or the start if none is written, and a point with one coordinate per space variable. An undefined time or coordinate omits the group. At the start the group observes any system. At another time each unknown must be a polynomial in t, of degree less than its order plus 16, or the group gives no observations. An undefined constant omits its observation.";
pub(crate) const OPERATORS: &[&str] = &[
    "evolution",
    "system",
    "start",
    "space",
    "equation",
    "initial",
    "d",
    "t",
    "at",
    "point",
];
// Time coefficients computed beyond the initial data for another time.
const STEPS: usize = 16;
// Coefficients that Lean combines over all groups.
const WORK: usize = 1 << 16;

struct System<'a> {
    start: &'a V,
    // The time and the space variables.
    width: usize,
    equations: Vec<Equation>,
}

struct Equation {
    initial: Vec<Term>,
    rate: Term,
}

struct Group<'a> {
    time: &'a V,
    point: &'a [V],
    observations: Vec<Term>,
}

enum Term {
    Constant(V),
    Symbol(Symbol),
    Add(Box<Term>, Box<Term>),
    Sub(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Pow(Box<Term>, usize),
}

enum Symbol {
    Time,
    Space(usize),
    // An unknown with its time order and places of differentiation.
    Jet(usize, usize, Vec<usize>),
}

#[derive(Clone, Copy, PartialEq)]
enum Place {
    Initial,
    Rate,
    Observation,
}

#[derive(Default)]
struct Names<'a> {
    space: Vec<&'a str>,
    // Each unknown and the order of its equation.
    unknowns: Vec<(&'a str, usize)>,
    nodes: Cell<usize>,
}

fn name(v: &V) -> Result<&str> {
    let s = string(v)?;
    ensure!(
        s != "t"
            && (1..=16).contains(&s.len())
            && s.starts_with(|c: char| c.is_ascii_alphabetic())
            && s.bytes().all(|c| c.is_ascii_alphanumeric()),
        "expected a short name other than t"
    );
    Ok(s)
}

fn count(v: &V, most: i128) -> Result<usize> {
    let n = small(v)?;
    ensure!((0..=most).contains(&n), "expected a count up to {most}");
    Ok(n as usize)
}

// A tree without names and powers is one rational constant.
fn constant(e: &V) -> bool {
    match e {
        V::Array(xs) => xs.first().is_some_and(|f| f != "pow") && xs.iter().skip(1).all(constant),
        _ => !e.is_string(),
    }
}

impl Names<'_> {
    // Time derivatives are counted and space variables keep their order.
    fn derivative(&self, vs: &[V]) -> Result<(usize, Vec<usize>)> {
        let (mut time, mut places) = (0, vec![]);
        for v in vs {
            if v == "t" {
                time += 1;
            } else if v.is_array() {
                let ("t", [k]) = op(v)? else {
                    bail!("only t can carry a count")
                };
                time += count(k, 32)?;
            } else {
                let place = self.space.iter().position(|s| v == s);
                places.push(place.context("unknown variable of differentiation")?);
            }
        }
        ensure!(
            !vs.is_empty() && time <= 32 && places.len() <= 16,
            "expected 1 to 32 time and at most 16 space derivatives"
        );
        Ok((time, places))
    }

    fn symbol(&self, e: &V, place: Place) -> Result<Symbol> {
        if let Some(j) = self.space.iter().position(|s| e == s) {
            ensure!(place != Place::Observation, "a point fixes the coordinates");
            return Ok(Symbol::Space(j));
        }
        ensure!(
            place != Place::Initial,
            "initial data use the space variables only"
        );
        if e == "t" {
            ensure!(place == Place::Rate, "a group fixes the time");
            return Ok(Symbol::Time);
        }
        let (u, (time, places)) = if e.is_array() {
            let ("d", [u, vs @ ..]) = op(e)? else {
                bail!("expected a derivative")
            };
            (u, self.derivative(vs)?)
        } else {
            (e, (0, vec![]))
        };
        let i = self.unknowns.iter().position(|(s, _)| u == s);
        let i = i.context("unknown name")?;
        ensure!(
            place != Place::Rate || time < self.unknowns[i].1,
            "a right side uses only lower time derivatives"
        );
        Ok(Symbol::Jet(i, time, places))
    }

    fn term(&self, e: &V, place: Place) -> Result<Term> {
        self.nodes.set(self.nodes.get() + 1);
        ensure!(self.nodes.get() <= 256, "evolution system above 256 nodes");
        if constant(e) {
            return Ok(Term::Constant(e.clone()));
        }
        if e.is_string() || e[0] == "d" {
            return Ok(Term::Symbol(self.symbol(e, place)?));
        }
        let child = |v| Ok::<_, anyhow::Error>(Box::new(self.term(v, place)?));
        Ok(match op(e)? {
            ("neg", [a]) => Term::Sub(Box::new(Term::Constant(j!(0))), child(a)?),
            ("add", [a, b]) => Term::Add(child(a)?, child(b)?),
            ("sub", [a, b]) => Term::Sub(child(a)?, child(b)?),
            ("mul", [a, b]) => Term::Mul(child(a)?, child(b)?),
            ("pow", [a, k]) => Term::Pow(child(a)?, count(k, 16)?),
            _ => bail!("expected a polynomial expression"),
        })
    }

    fn terms(&self, es: &[V], place: Place) -> Result<Vec<Term>> {
        es.iter().map(|e| self.term(e, place)).collect()
    }
}

fn parse(e: &V) -> Result<(System<'_>, Vec<Group<'_>>)> {
    let ("evolution", [system, groups @ ..]) = op(e)? else {
        bail!("expected an evolution system")
    };
    let ("system", [start, rest @ ..]) = op(system)? else {
        bail!("expected a system")
    };
    let ("start", [start]) = op(start)? else {
        bail!("expected a start time")
    };
    let (mut names, mut rest) = (Names::default(), rest);
    if let [s, tail @ ..] = rest
        && s[0] == "space"
    {
        names.space = collect(op(s)?.1.iter().map(name))?;
        rest = tail;
    }
    ensure!(names.space.len() <= 3, "at most 3 space variables");
    ensure!((1..=8).contains(&rest.len()), "expected 1 to 8 equations");
    let mut sides = vec![];
    for q in rest {
        let ("equation", [left, rate, initial]) = op(q)? else {
            bail!("expected a derivative, its value and initial data")
        };
        let (("d", [u, vs @ ..]), ("initial", initial)) = (op(left)?, op(initial)?) else {
            bail!("expected a derivative on the left and initial data on the right")
        };
        let (order, places) = names.derivative(vs)?;
        ensure!(
            places.is_empty() && (1..=8).contains(&order) && order == initial.len(),
            "expected a time derivative of order 1 to 8 with as many initial expressions"
        );
        names.unknowns.push((name(u)?, order));
        sides.push((initial, rate));
    }
    let unknowns = names.unknowns.iter().map(|(u, _)| u);
    ensure!(
        unknowns.chain(&names.space).collect::<Set<_>>().len()
            == names.unknowns.len() + names.space.len(),
        "each name can be used once"
    );
    let equations = collect(sides.into_iter().map(|(initial, rate)| {
        Ok(Equation {
            initial: names.terms(initial, Place::Initial)?,
            rate: names.term(rate, Place::Rate)?,
        })
    }))?;
    ensure!(groups.len() <= 8, "at most 8 groups of observations");
    let groups = collect(groups.iter().map(|g| {
        let ("at", mut rest) = op(g)? else {
            bail!("expected observations under at")
        };
        let (mut time, mut point) = (start, &[][..]);
        if let [t, tail @ ..] = rest
            && t[0] == "t"
        {
            let (_, [t]) = op(t)? else {
                bail!("expected one time")
            };
            (time, rest) = (t, tail);
        }
        if let [p, tail @ ..] = rest
            && p[0] == "point"
        {
            (point, rest) = (op(p)?.1, tail);
        }
        ensure!(
            point.len() == names.space.len(),
            "expected one coordinate for each space variable"
        );
        Ok(Group {
            time,
            point,
            observations: names.terms(rest, Place::Observation)?,
        })
    }))?;
    ensure!(
        groups.iter().map(|g| g.observations.len()).sum::<usize>() <= 16,
        "at most 16 observations"
    );
    let system = System {
        start,
        width: names.space.len() + 1,
        equations,
    };
    Ok((system, groups))
}

impl Term {
    fn defined(&self) -> Result<bool> {
        Ok(match self {
            Term::Constant(c) => fractions::eval(c)?.is_some(),
            Term::Symbol(_) => true,
            Term::Pow(a, _) => a.defined()?,
            Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => a.defined()? && b.defined()?,
        })
    }

    // The largest time order among the derivatives.
    fn time(&self) -> usize {
        match self {
            Term::Symbol(Symbol::Jet(_, time, _)) => *time,
            Term::Constant(_) | Term::Symbol(_) => 0,
            Term::Pow(a, _) => a.time(),
            Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => a.time().max(b.time()),
        }
    }

    fn lean(&self, place: Place, nodes: &mut usize) -> Result<String> {
        let mut child = |t: &Term| t.lean(place, nodes);
        Ok(match self {
            Term::Constant(c) => format!("(.const {}.eval)", fractions::term(c, 1, nodes)?),
            Term::Symbol(s) => match (s, place) {
                (Symbol::Time, _) => "(.atom .time)".into(),
                (Symbol::Space(j), Place::Initial) => format!("(.atom {j})"),
                (Symbol::Space(j), _) => format!("(.atom (.space {j}))"),
                (Symbol::Jet(i, time, places), Place::Rate) => {
                    format!("(.atom (.jet ⟨{i}, {time}, {places:?}⟩))")
                }
                (Symbol::Jet(i, time, places), _) => format!("(.atom ⟨{i}, {time}, {places:?}⟩)"),
            },
            Term::Add(a, b) => format!("(.add {} {})", child(a)?, child(b)?),
            Term::Sub(a, b) => format!("(.sub {} {})", child(a)?, child(b)?),
            Term::Mul(a, b) => format!("(.mul {} {})", child(a)?, child(b)?),
            Term::Pow(a, k) => format!("(.pow {} {k})", child(a)?),
        })
    }
}

fn list(xs: impl IntoIterator<Item = Result<String>>) -> Result<String> {
    Ok(format!("[{}]", collect(xs)?.join(", ")))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let (system, groups) = parse(e)?;
    let nodes = &mut 0;
    let equations = list(system.equations.iter().map(|q| {
        let initial = list(q.initial.iter().map(|t| t.lean(Place::Initial, nodes)))?;
        Ok(format!("⟨{initial}, {}⟩", q.rate.lean(Place::Rate, nodes)?))
    }))?;
    let stations = list(groups.iter().map(|g| {
        let mut scalar = |x| Ok(format!("{}.eval", fractions::term(x, 1, nodes)?));
        let (time, point) = (scalar(g.time)?, list(g.point.iter().map(scalar))?);
        let terms = g.observations.iter();
        let observations = list(terms.map(|t| t.lean(Place::Observation, nodes)))?;
        Ok(format!("⟨{time}, {point}, {observations}⟩"))
    }))?;
    let start = fractions::term(system.start, 1, nodes)?;
    Ok(format!(
        "(Evolution.solve {} {start}.eval {equations} {STEPS} {stations})",
        system.width - 1
    ))
}

// A second reading. It finds names by position in the question itself.
pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::fraction;
    let tagged = |v: &V, tag: &str| v[0] == tag;
    let ("evolution", [system, groups @ ..]) = op(e)? else {
        bail!("missing system")
    };
    let (_, parts) = op(system)?;
    let find = |tag| parts.iter().filter(move |v| tagged(v, tag));
    let space = match find("space").next() {
        Some(s) => &array(s)?[1..],
        None => &[],
    };
    let unknowns = find("equation").map(|q| &q[1][1]).collect::<Vec<_>>();
    let jet = |v: &V| -> Result<Option<String>> {
        let u = if tagged(v, "d") { &v[1] } else { v };
        let Some(i) = unknowns.iter().position(|w| *w == u) else {
            return Ok(None);
        };
        let (mut time, mut places) = (Z::zero(), vec![]);
        for w in array(v).unwrap_or_default().iter().skip(2) {
            if w == "t" {
                time += 1;
            } else if tagged(w, "t") {
                time += int(&w[1])?;
            } else {
                let j = space.iter().position(|s| s == w);
                places.push(j.context("unknown variable")?.to_string());
            }
        }
        Ok(Some(format!(
            "(Evolution.Jet.mk {i} {time} [{}])",
            places.join(", ")
        )))
    };
    fn named(v: &V) -> bool {
        match v {
            V::Array(xs) => xs.iter().skip(1).any(named),
            _ => v.is_string(),
        }
    }
    type Atom<'a> = &'a dyn Fn(&V) -> Result<Option<String>>;
    fn expression(v: &V, atom: Atom) -> Result<String> {
        if let Some(a) = atom(v)? {
            return Ok(format!("(Evolution.Expr.atom {a})"));
        }
        if !named(v)
            && let Ok(q) = reference::fraction(v)
        {
            return Ok(format!("(Evolution.Expr.const {q})"));
        }
        let (name, args) = op(v)?;
        let first = expression(args.first().context("missing operand")?, atom)?;
        Ok(match (name, args) {
            ("neg", [_]) => {
                format!("(Evolution.Expr.sub (Evolution.Expr.const (some 0)) {first})")
            }
            ("pow", [_, k]) => format!("(Evolution.Expr.pow {first} {})", int(k)?),
            ("add" | "sub" | "mul", [_, b]) => {
                format!("(Evolution.Expr.{name} {first} {})", expression(b, atom)?)
            }
            _ => bail!("unknown operation"),
        })
    }
    let coordinate = |v: &V| Ok(space.iter().position(|s| s == v).map(|j| j.to_string()));
    let symbol = |v: &V| -> Result<Option<String>> {
        if v == "t" {
            return Ok(Some("Evolution.Symbol.time".into()));
        }
        Ok(match coordinate(v)? {
            Some(j) => Some(format!("(Evolution.Symbol.space {j})")),
            None => jet(v)?.map(|d| format!("(Evolution.Symbol.jet {d})")),
        })
    };
    let equations = list(find("equation").map(|q| {
        let initial = array(&q[3])?.iter().skip(1);
        Ok(format!(
            "(Evolution.Equation.mk {} {})",
            list(initial.map(|p| expression(p, &coordinate)))?,
            expression(&q[2], &symbol)?
        ))
    }))?;
    let start = fraction(&find("start").next().context("missing start")?[1])?;
    let stations = list(groups.iter().map(|g| {
        let parts = &array(g)?[1..];
        let time = match parts.iter().find(|v| tagged(v, "t")) {
            Some(t) => fraction(&t[1])?,
            None => start.clone(),
        };
        let point = match parts.iter().find(|v| tagged(v, "point")) {
            Some(p) => reference::column(p, "point")?,
            None => "[]".into(),
        };
        let rest = parts
            .iter()
            .filter(|v| !tagged(v, "t") && !tagged(v, "point"));
        Ok(format!(
            "(Evolution.Station.mk {time} {point} {})",
            list(rest.map(|q| expression(q, &jet)))?
        ))
    }))?;
    Ok(format!(
        "(Evolution.reading {} {start} {equations} 16 {stations})",
        space.len()
    ))
}

/// Arithmetic for the solver. A manifest keeps formulas in place of values.
pub(crate) trait Number: Clone {
    type Names: Default;
    /// A constant of the question.
    fn constant(q: &Fraction) -> Result<Self>;
    fn power(q: &Fraction, n: usize) -> Result<Self>;
    fn is_zero(&self) -> bool;
    fn add(&self, b: &Self) -> Result<Self>;
    fn mul(&self, b: &Self) -> Result<Self>;
    /// Scale by a number that differentiation produces.
    fn times(&self, q: &Fraction) -> Result<Self>;
    /// A sum becomes a single factor, and so does every coefficient on request.
    fn name(self, _always: bool, _: &mut Self::Names) -> Self {
        self
    }
}

impl Number for Fraction {
    type Names = ();
    fn constant(q: &Fraction) -> Result<Self> {
        bounded(Some(q.clone()))
    }
    fn power(q: &Fraction, n: usize) -> Result<Self> {
        let n = n.try_into()?;
        bounded(Some(Fraction(q.0.pow(n), q.1.pow(n))))
    }
    fn is_zero(&self) -> bool {
        self.0.is_zero()
    }
    fn add(&self, b: &Self) -> Result<Self> {
        let n = &self.0 * &b.1 + &b.0 * &self.1;
        bounded(Fraction::new(n, &self.1 * &b.1))
    }
    fn mul(&self, b: &Self) -> Result<Self> {
        bounded(Fraction::new(&self.0 * &b.0, &self.1 * &b.1))
    }
    fn times(&self, q: &Fraction) -> Result<Self> {
        self.mul(q)
    }
}

fn bounded(q: Option<Fraction>) -> Result<Fraction> {
    q.filter(|q| q.0.bits() <= 8192 && q.1.bits() <= 8192)
        .context("evolution value too large")
}

fn whole(n: impl Into<Z>) -> Fraction {
    Fraction(n.into(), Z::one())
}

// Nonzero coefficients by exponent. Variable 0 is the time since the start.
type Poly<N> = Map<Vec<usize>, N>;

fn insert<N: Number>(p: &mut Poly<N>, k: Vec<usize>, c: N) -> Result<()> {
    let c = match p.remove(&k) {
        Some(b) => b.add(&c)?,
        None => c,
    };
    if !c.is_zero() {
        p.insert(k, c);
    }
    Ok(())
}

fn sum<N: Number>(a: &Poly<N>, b: &Poly<N>, sign: i64) -> Result<Poly<N>> {
    let mut out = a.clone();
    for (k, c) in b {
        insert(&mut out, k.clone(), c.times(&whole(sign))?)?;
    }
    Ok(out)
}

fn differentiate<N: Number>(p: &Poly<N>, j: usize) -> Result<Poly<N>> {
    let mut out = Poly::new();
    for (k, c) in p.iter().filter(|(k, _)| k[j] > 0) {
        let mut lower = k.clone();
        lower[j] -= 1;
        out.insert(lower, c.times(&whole(k[j]))?);
    }
    Ok(out)
}

fn evaluate<N: Number>(p: &Poly<N>, point: &[Fraction]) -> Result<N> {
    let mut out = N::constant(&whole(0))?;
    for (k, c) in p {
        let mut term = c.clone();
        for (x, &n) in point.iter().zip(k) {
            term = term.mul(&N::power(x, n)?)?;
        }
        out = out.add(&term)?;
    }
    Ok(out)
}

// Lean expands around a point, where every lower exponent can appear.
fn dense(keys: &[&[usize]]) -> usize {
    let Some(top) = keys.iter().filter_map(|k| k.first()).max() else {
        return usize::from(!keys.is_empty());
    };
    (0..=*top)
        .map(|i| {
            let rest = keys.iter().filter(|k| k[0] >= i).map(|k| &k[1..]);
            dense(&rest.collect::<Vec<_>>())
        })
        .sum()
}

// The size in Lean of each power of time.
fn sizes<N>(p: &Poly<N>) -> Vec<(usize, usize)> {
    let mut out: Map<usize, Vec<&[usize]>> = Map::new();
    for k in p.keys() {
        out.entry(k[0]).or_default().push(&k[1..]);
    }
    out.into_iter().map(|(t, ks)| (t, dense(&ks))).collect()
}

// The powers of time that a result needs, from the first to the last.
#[derive(Clone, Copy)]
struct Rows(usize, usize);

impl Rows {
    fn size<N>(self, p: &Poly<N>) -> usize {
        let rows = sizes(p).into_iter();
        rows.filter(|(t, _)| (self.0..=self.1).contains(t))
            .map(|(_, n)| n)
            .sum()
    }
}

struct Solver<'a, N: Number> {
    system: &'a System<'a>,
    start: N,
    // Exact in time below each order plus the number of steps taken.
    unknowns: Vec<Poly<N>>,
    names: RefCell<N::Names>,
    work: Cell<usize>,
    // The work needed for each number of steps.
    spent: Vec<usize>,
}

impl<'a, N: Number> Solver<'a, N> {
    fn new(system: &'a System) -> Result<Option<Self>> {
        for q in &system.equations {
            for t in q.initial.iter().chain([&q.rate]) {
                if !t.defined()? {
                    return Ok(None);
                }
            }
        }
        let Some(start) = fractions::eval(system.start)? else {
            return Ok(None);
        };
        let mut s = Solver {
            system,
            start: N::constant(&start)?,
            unknowns: vec![],
            names: Default::default(),
            work: Cell::new(0),
            spent: vec![],
        };
        for q in &system.equations {
            let (mut u, mut factorial) = (Poly::new(), Z::one());
            for (l, t) in q.initial.iter().enumerate() {
                factorial *= l.max(1);
                let p = s.eval(t, Rows(0, 0), &|a| s.symbol(&[], a))?;
                s.extend(&mut u, p, l, &factorial)?;
            }
            s.unknowns.push(u);
        }
        s.spent.push(s.work.get());
        Ok(Some(s))
    }

    // Add the coefficient of one power of time.
    fn extend(&self, u: &mut Poly<N>, p: Poly<N>, time: usize, divisor: &Z) -> Result<()> {
        let (scale, names) = (
            Fraction(Z::one(), divisor.clone()),
            &mut self.names.borrow_mut(),
        );
        for (mut k, c) in p {
            k[0] = time;
            u.insert(k, c.times(&scale)?.name(true, names));
        }
        Ok(())
    }

    fn charge(&self, n: usize) -> Result<()> {
        self.work.set(self.work.get().saturating_add(n));
        ensure!(
            self.work.get() <= WORK,
            "evolution system needs too much work"
        );
        Ok(())
    }

    fn constant(&self, c: N) -> Result<Poly<N>> {
        let mut out = Poly::new();
        insert(&mut out, vec![0; self.system.width], c)?;
        Ok(out)
    }

    fn variable(&self, j: usize) -> Result<Poly<N>> {
        let mut k = vec![0; self.system.width];
        k[j] = 1;
        Ok(Poly::from([(k, N::power(&whole(1), 0)?)]))
    }

    // Drop powers of time after the last row.
    fn product(&self, a: &Poly<N>, b: &Poly<N>, last: usize) -> Result<Poly<N>> {
        let right = sizes(b);
        for (i, m) in sizes(a) {
            let row = right.iter().filter(|(k, _)| i + k <= last).map(|(_, n)| n);
            self.charge(m * row.sum::<usize>())?;
        }
        let names = &mut self.names.borrow_mut();
        let mut named = |p: &Poly<N>| -> Vec<_> {
            let row = p
                .iter()
                .map(|(k, c)| (k.clone(), c.clone().name(false, names)));
            row.collect()
        };
        let (a, b) = (named(a), named(b));
        let mut out = Poly::new();
        for (j, c) in &a {
            for (k, d) in b.iter().filter(|(k, _)| j[0] + k[0] <= last) {
                let exponents = j.iter().zip(k).map(|(x, y)| x + y).collect();
                insert(&mut out, exponents, c.mul(d)?)?;
            }
        }
        Ok(out)
    }

    fn eval(
        &self,
        t: &Term,
        rows: Rows,
        atom: &dyn Fn(&Symbol) -> Result<Poly<N>>,
    ) -> Result<Poly<N>> {
        let child = |t: &Term| self.eval(t, rows, atom);
        // Every earlier power of time can contribute to a product.
        let full = |t: &Term| self.eval(t, Rows(0, rows.1), atom);
        let join = |a: &Term, b: &Term, sign| {
            let (a, b) = (child(a)?, child(b)?);
            self.charge(rows.size(&a) + rows.size(&b))?;
            sum(&a, &b, sign)
        };
        Ok(match t {
            Term::Constant(c) => {
                let c = fractions::eval(c)?.context("undefined constant")?;
                self.constant(N::constant(&c)?)?
            }
            Term::Symbol(s) => {
                let p = atom(s)?;
                if let Symbol::Jet(_, time, places) = s {
                    self.charge((time + places.len()) * rows.size(&p))?;
                }
                p
            }
            Term::Add(a, b) => join(a, b, 1)?,
            Term::Sub(a, b) => join(a, b, -1)?,
            Term::Mul(a, b) => self.product(&full(a)?, &full(b)?, rows.1)?,
            Term::Pow(a, k) => {
                let mut out = self.constant(N::power(&whole(1), 0)?)?;
                let base = full(a)?;
                for _ in 0..*k {
                    out = self.product(&base, &out, rows.1)?;
                }
                out
            }
        })
    }

    fn symbol(&self, unknowns: &[Poly<N>], s: &Symbol) -> Result<Poly<N>> {
        Ok(match s {
            Symbol::Time => sum(&self.constant(self.start.clone())?, &self.variable(0)?, 1)?,
            Symbol::Space(j) => self.variable(j + 1)?,
            Symbol::Jet(i, time, places) => {
                let mut p = unknowns[*i].clone();
                for j in std::iter::repeat_n(0, *time).chain(places.iter().map(|j| j + 1)) {
                    p = differentiate(&p, j)?;
                }
                p
            }
        })
    }

    fn rate(&self, unknowns: &[Poly<N>], i: usize, rows: Rows) -> Result<Poly<N>> {
        let t = &self.system.equations[i].rate;
        self.eval(t, rows, &|s| self.symbol(unknowns, s))
    }

    // Each step reads one more time coefficient from the right sides.
    fn advance(&mut self, steps: usize) -> Result<()> {
        while self.spent.len() <= steps {
            let r = self.spent.len() - 1;
            let mut next = self.unknowns.clone();
            for (i, u) in next.iter_mut().enumerate() {
                let order = self.system.equations[i].initial.len();
                let mut p = self.rate(&self.unknowns, i, Rows(r, r))?;
                p.retain(|k, _| k[0] == r);
                let rise = (r + 1..=r + order).map(Z::from).product();
                self.extend(u, p, r + order, &rise)?;
            }
            self.unknowns = next;
            self.spent.push(self.work.get());
        }
        Ok(())
    }

    // The solution within the steps for another time. It ends there exactly
    // when the remaining coefficients of the right sides vanish.
    fn ending(&mut self) -> Result<(Vec<Poly<N>>, Vec<N>)> {
        self.advance(STEPS)?;
        let mut unknowns = self.unknowns.clone();
        for (u, q) in unknowns.iter_mut().zip(&self.system.equations) {
            u.retain(|k, _| k[0] < q.initial.len() + STEPS);
        }
        let mut rest = vec![];
        for i in 0..unknowns.len() {
            let p = self.rate(&unknowns, i, Rows(0, usize::MAX))?.into_iter();
            rest.extend(p.filter(|(k, _)| k[0] >= STEPS).map(|(_, c)| c));
        }
        Ok((unknowns, rest))
    }
}

pub(crate) struct Observations<N: Number> {
    /// Each value, and whether it needs the conditions below.
    pub values: Vec<(Option<N>, bool)>,
    /// These all vanish when the solution ends within the steps.
    pub conditions: Vec<N>,
    pub names: N::Names,
}

pub(crate) fn observe<N: Number>(e: &V) -> Result<Observations<N>> {
    let (system, groups) = parse(e)?;
    let (mut values, mut conditions) = (vec![], vec![]);
    let Some(mut s) = Solver::<N>::new(&system)? else {
        return Ok(Observations {
            values,
            conditions,
            names: Default::default(),
        });
    };
    // Lean solves the system again for each group.
    let (mut ending, mut total) = (None, 0);
    for g in groups {
        let coordinates = [g.time].into_iter().chain(g.point).map(fractions::eval);
        let Some(mut point) = coordinates.collect::<Result<Option<Vec<_>>>>()? else {
            continue;
        };
        let start = fractions::eval(system.start)?.context("undefined start")?;
        point[0] = point[0].add(&Fraction(-start.0, start.1))?;
        let later = !point[0].0.is_zero();
        let (unknowns, work) = if later {
            if ending.is_none() {
                s.advance(STEPS)?;
                let before = s.work.get();
                let (unknowns, rest) = s.ending()?;
                conditions = rest;
                ending = Some((unknowns, s.spent[STEPS] + s.work.get() - before));
            }
            let (unknowns, work) = ending.as_ref().context("missing solution")?;
            (unknowns, *work)
        } else {
            let steps = g.observations.iter().map(Term::time).max().unwrap_or(0) + 1;
            s.advance(steps)?;
            (&s.unknowns, s.spent[steps])
        };
        total += work;
        ensure!(total <= WORK, "evolution system needs too much work");
        for t in &g.observations {
            let atom = |a: &Symbol| s.constant(evaluate(&s.symbol(unknowns, a)?, &point)?);
            let value = if t.defined()? {
                let p = s.eval(t, Rows(0, 0), &atom)?;
                Some(
                    p.into_values()
                        .next()
                        .map_or_else(|| N::constant(&whole(0)), Ok)?,
                )
            } else {
                None
            };
            values.push((value, later));
        }
    }
    Ok(Observations {
        values,
        conditions,
        names: s.names.into_inner(),
    })
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let found = observe::<Fraction>(e)?;
    let ends = found.conditions.is_empty();
    let values = found.values.into_iter().filter(|(_, later)| ends || !later);
    Ok(values.map(|(v, _)| v).collect())
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests;
