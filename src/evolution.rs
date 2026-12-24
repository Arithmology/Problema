//! Polynomial evolution systems. The solver keeps one sparse series for the
//! whole of space. Lean instead expands every unknown around each point.
use super::*;
use fractions::Fraction;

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
// Products of coefficients in all runs of the solver.
const WORK: usize = 1 << 20;

struct Equation<'a> {
    order: usize,
    rate: &'a V,
    initial: &'a [V],
}

struct System<'a> {
    start: &'a V,
    space: Vec<&'a str>,
    names: Vec<&'a str>,
    equations: Vec<Equation<'a>>,
}

struct Group<'a> {
    time: &'a V,
    point: &'a [V],
    observations: &'a [V],
}

enum Symbol {
    Time,
    Space(usize),
    Jet(usize, usize, Vec<usize>),
}

enum Term {
    Constant(V),
    Symbol(Symbol),
    Add(Box<Term>, Box<Term>),
    Sub(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Pow(Box<Term>, usize),
}

#[derive(Clone, Copy, PartialEq)]
enum Place {
    Initial,
    Rate,
    Observation,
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

// Time derivatives are counted and space variables keep their order.
fn derivative(vs: &[V], space: &[&str]) -> Result<(usize, Vec<usize>)> {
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
            let place = space.iter().position(|s| v == s);
            places.push(place.context("unknown variable of differentiation")?);
        }
    }
    ensure!(
        !vs.is_empty() && time <= 32 && places.len() <= 16,
        "expected 1 to 32 time and at most 16 space derivatives"
    );
    Ok((time, places))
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
    let (space, rest) = match rest {
        [s, rest @ ..] if s[0] == "space" => (collect(op(s)?.1.iter().map(name))?, rest),
        _ => (vec![], rest),
    };
    ensure!(space.len() <= 3, "at most 3 space variables");
    ensure!((1..=8).contains(&rest.len()), "expected 1 to 8 equations");
    let (mut names, mut equations) = (vec![], vec![]);
    for q in rest {
        let ("equation", [left, rate, initial]) = op(q)? else {
            bail!("expected a derivative, its value and initial data")
        };
        let (("d", [u, vs @ ..]), ("initial", initial)) = (op(left)?, op(initial)?) else {
            bail!("expected a derivative on the left and initial data on the right")
        };
        let (order, places) = derivative(vs, &space)?;
        ensure!(
            places.is_empty() && (1..=8).contains(&order) && order == initial.len(),
            "the left side is a time derivative of order 1 to 8 with one initial expression below it for each order"
        );
        names.push(name(u)?);
        equations.push(Equation {
            order,
            rate,
            initial,
        });
    }
    let distinct = names.iter().chain(&space).collect::<Set<_>>().len();
    ensure!(
        distinct == names.len() + space.len(),
        "each name can be used once"
    );
    ensure!(groups.len() <= 8, "at most 8 groups of observations");
    let groups = collect(groups.iter().map(|g| {
        let ("at", mut rest) = op(g)? else {
            bail!("expected observations under at")
        };
        let mut time = start;
        if let [t, tail @ ..] = rest
            && t[0] == "t"
        {
            let [_, t] = array(t)? else {
                bail!("expected one time")
            };
            (time, rest) = (t, tail);
        }
        let mut point = &[][..];
        if let [p, tail @ ..] = rest
            && p[0] == "point"
        {
            (point, rest) = (op(p)?.1, tail);
        }
        ensure!(
            point.len() == space.len(),
            "expected one coordinate for each space variable"
        );
        Ok(Group {
            time,
            point,
            observations: rest,
        })
    }))?;
    let total = groups.iter().map(|g| g.observations.len()).sum::<usize>();
    ensure!(total <= 16, "at most 16 observations");
    let system = System {
        start,
        space,
        names,
        equations,
    };
    Ok((system, groups))
}

// A tree without names and powers is one rational constant.
fn constant(e: &V) -> bool {
    match e {
        V::Array(xs) => {
            xs.first().is_some_and(|f| f != "pow") && xs.iter().skip(1).all(constant)
        }
        _ => !e.is_string(),
    }
}

impl System<'_> {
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
        let (u, time, places) = if e.is_array() {
            let ("d", [u, vs @ ..]) = op(e)? else {
                bail!("expected a derivative")
            };
            let (time, places) = derivative(vs, &self.space)?;
            (u, time, places)
        } else {
            (e, 0, vec![])
        };
        let i = self.names.iter().position(|s| u == s);
        let i = i.context("unknown name")?;
        ensure!(
            place != Place::Rate || time < self.equations[i].order,
            "a right side uses only lower time derivatives"
        );
        Ok(Symbol::Jet(i, time, places))
    }

    fn term(&self, e: &V, place: Place, nodes: &mut usize) -> Result<Term> {
        *nodes += 1;
        ensure!(*nodes <= 256, "evolution system above 256 nodes");
        if constant(e) {
            return Ok(Term::Constant(e.clone()));
        }
        if e.is_string() || e[0] == "d" {
            return Ok(Term::Symbol(self.symbol(e, place)?));
        }
        let mut child = |v| Ok::<_, anyhow::Error>(Box::new(self.term(v, place, nodes)?));
        Ok(match op(e)? {
            ("neg", [a]) => Term::Sub(Box::new(Term::Constant(j!(0))), child(a)?),
            ("add", [a, b]) => Term::Add(child(a)?, child(b)?),
            ("sub", [a, b]) => Term::Sub(child(a)?, child(b)?),
            ("mul", [a, b]) => Term::Mul(child(a)?, child(b)?),
            ("pow", [a, k]) => Term::Pow(child(a)?, count(k, 16)?),
            _ => bail!("expected a polynomial expression"),
        })
    }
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
            Term::Symbol(Symbol::Time) => "(.atom .time)".into(),
            Term::Symbol(Symbol::Space(j)) if place == Place::Initial => format!("(.atom {j})"),
            Term::Symbol(Symbol::Space(j)) => format!("(.atom (.space {j}))"),
            Term::Symbol(Symbol::Jet(i, time, places)) if place == Place::Rate => {
                format!("(.atom (.jet ⟨{i}, {time}, {places:?}⟩))")
            }
            Term::Symbol(Symbol::Jet(i, time, places)) => {
                format!("(.atom ⟨{i}, {time}, {places:?}⟩)")
            }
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
    let (mut nodes, mut size) = (0, 0);
    let mut lean = |e: &V, place| system.term(e, place, &mut nodes)?.lean(place, &mut size);
    let equations = list(system.equations.iter().map(|q| {
        let initial = list(q.initial.iter().map(|p| lean(p, Place::Initial)))?;
        Ok(format!("⟨{initial}, {}⟩", lean(q.rate, Place::Rate)?))
    }))?;
    let observations = collect(groups.iter().map(|g| {
        list(
            g.observations
                .iter()
                .map(|q| lean(q, Place::Observation)),
        )
    }))?;
    let mut scalar = |x| Ok(format!("{}.eval", fractions::term(x, 1, &mut size)?));
    let stations = list(groups.iter().zip(observations).map(|(g, qs)| {
        let (time, point) = (scalar(g.time)?, list(g.point.iter().map(&mut scalar))?);
        Ok(format!("⟨{time}, {point}, {qs}⟩"))
    }))?;
    Ok(format!(
        "(Evolution.solve {} {} {equations} {STEPS} {stations})",
        system.space.len(),
        scalar(system.start)?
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
        let rest = parts.iter().filter(|v| !tagged(v, "t") && !tagged(v, "point"));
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

/// Exact numbers for the solver. A manifest keeps the formula as well.
pub(crate) trait Number: Clone {
    fn exact(q: Fraction) -> Result<Self>;
    fn value(&self) -> &Fraction;
    fn add(&self, b: &Self) -> Result<Self>;
    fn mul(&self, b: &Self) -> Result<Self>;
}

impl Number for Fraction {
    fn exact(q: Fraction) -> Result<Self> {
        ensure!(
            q.0.bits() <= 8192 && q.1.bits() <= 8192,
            "evolution value too large"
        );
        Ok(q)
    }
    fn value(&self) -> &Fraction {
        self
    }
    fn add(&self, b: &Self) -> Result<Self> {
        let q = Fraction::new(&self.0 * &b.1 + &b.0 * &self.1, &self.1 * &b.1);
        Self::exact(q.context("invalid sum")?)
    }
    fn mul(&self, b: &Self) -> Result<Self> {
        let q = Fraction::new(&self.0 * &b.0, &self.1 * &b.1);
        Self::exact(q.context("invalid product")?)
    }
}

// Nonzero coefficients by exponent. Time after the start is variable 0.
type Poly<N> = Map<Vec<usize>, N>;

fn insert<N: Number>(p: &mut Poly<N>, k: Vec<usize>, c: N) -> Result<()> {
    let c = match p.remove(&k) {
        Some(b) => b.add(&c)?,
        None => c,
    };
    if !c.value().0.is_zero() {
        p.insert(k, c);
    }
    Ok(())
}

fn sum<N: Number>(a: &Poly<N>, b: &Poly<N>, sign: i64) -> Result<Poly<N>> {
    let (mut out, sign) = (a.clone(), exact(&j!(sign))?);
    for (k, c) in b {
        insert(&mut out, k.clone(), c.mul(&sign)?)?;
    }
    Ok(out)
}

fn exact<N: Number>(c: &V) -> Result<N> {
    N::exact(fractions::eval(c)?.context("undefined constant")?)
}

fn differentiate<N: Number>(p: &Poly<N>, j: usize) -> Result<Poly<N>> {
    let mut out = Poly::new();
    for (k, c) in p.iter().filter(|(k, _)| k[j] > 0) {
        let mut lower = k.clone();
        lower[j] -= 1;
        insert(&mut out, lower, c.mul(&exact(&j!(k[j]))?)?)?;
    }
    Ok(out)
}

fn evaluate<N: Number>(p: &Poly<N>, point: &[Fraction]) -> Result<N> {
    let mut out: N = exact(&j!(0))?;
    for (k, c) in p {
        let mut term = c.clone();
        for (x, &n) in point.iter().zip(k).filter(|(_, n)| **n > 0) {
            let n = n as u32;
            term = term.mul(&N::exact(Fraction(x.0.pow(n), x.1.pow(n)))?)?;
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

struct Solver<N> {
    start: N,
    // Time and the space variables.
    width: usize,
    // The unknowns, exact in time below their order plus the steps taken.
    unknowns: Vec<Poly<N>>,
    rates: Vec<(usize, Term)>,
    steps: usize,
    work: std::cell::Cell<usize>,
}

impl<N: Number> Solver<N> {
    fn new(system: &System, work: usize) -> Result<Option<Self>> {
        let Some(start) = fractions::eval(system.start)? else {
            return Ok(None);
        };
        let mut nodes = 0;
        let mut s = Solver {
            start: N::exact(start)?,
            width: system.space.len() + 1,
            unknowns: vec![],
            rates: vec![],
            steps: 0,
            work: work.into(),
        };
        for q in &system.equations {
            let (mut u, mut factorial) = (Poly::new(), Z::one());
            for (l, p) in q.initial.iter().enumerate() {
                let t = system.term(p, Place::Initial, &mut nodes)?;
                if !t.defined()? {
                    return Ok(None);
                }
                factorial *= l.max(1);
                let scale = N::exact(Fraction(Z::one(), factorial.clone()))?;
                for (mut k, c) in s.eval(&t, 0, &|a| s.symbol(a))? {
                    k[0] = l;
                    insert(&mut u, k, c.mul(&scale)?)?;
                }
            }
            let t = system.term(q.rate, Place::Rate, &mut nodes)?;
            if !t.defined()? {
                return Ok(None);
            }
            s.unknowns.push(u);
            s.rates.push((q.order, t));
        }
        Ok(Some(s))
    }

    fn constant(&self, c: N) -> Result<Poly<N>> {
        let mut out = Poly::new();
        insert(&mut out, vec![0; self.width], c)?;
        Ok(out)
    }

    fn variable(&self, j: usize) -> Result<Poly<N>> {
        let mut k = vec![0; self.width];
        k[j] = 1;
        Ok(Poly::from([(k, exact(&j!(1))?)]))
    }

    // Drop powers of time above the limit.
    fn product(&self, a: &Poly<N>, b: &Poly<N>, limit: usize) -> Result<Poly<N>> {
        let slices = |p: &Poly<N>| {
            let mut out: Map<usize, Vec<&[usize]>> = Map::new();
            for k in p.keys() {
                out.entry(k[0]).or_default().push(&k[1..]);
            }
            out.into_iter().map(|(t, ks)| (t, dense(&ks))).collect::<Vec<_>>()
        };
        let (x, y) = (slices(a), slices(b));
        let mut work = self.work.get();
        for (i, m) in x {
            work += y.iter().filter(|(k, _)| i + k <= limit).map(|(_, n)| m * n).sum::<usize>();
        }
        ensure!(work <= WORK, "evolution system needs too many products");
        self.work.set(work);
        let mut out = Poly::new();
        for (j, c) in a {
            for (k, d) in b.iter().filter(|(k, _)| j[0] + k[0] <= limit) {
                let exponents = j.iter().zip(k).map(|(x, y)| x + y).collect();
                insert(&mut out, exponents, c.mul(d)?)?;
            }
        }
        Ok(out)
    }

    fn eval(
        &self,
        t: &Term,
        limit: usize,
        atom: &impl Fn(&Symbol) -> Result<Poly<N>>,
    ) -> Result<Poly<N>> {
        let child = |t: &Term| self.eval(t, limit, atom);
        Ok(match t {
            Term::Constant(c) => self.constant(exact(c)?)?,
            Term::Symbol(s) => atom(s)?,
            Term::Add(a, b) => sum(&child(a)?, &child(b)?, 1)?,
            Term::Sub(a, b) => sum(&child(a)?, &child(b)?, -1)?,
            Term::Mul(a, b) => self.product(&child(a)?, &child(b)?, limit)?,
            Term::Pow(a, k) => {
                let (base, mut out) = (child(a)?, self.constant(exact(&j!(1))?)?);
                for _ in 0..*k {
                    out = self.product(&base, &out, limit)?;
                }
                out
            }
        })
    }

    fn symbol(&self, s: &Symbol) -> Result<Poly<N>> {
        Ok(match s {
            Symbol::Time => sum(&self.constant(self.start.clone())?, &self.variable(0)?, 1)?,
            Symbol::Space(j) => self.variable(j + 1)?,
            Symbol::Jet(i, time, places) => {
                let mut p = self.unknowns[*i].clone();
                for j in std::iter::repeat_n(0, *time).chain(places.iter().map(|j| j + 1)) {
                    p = differentiate(&p, j)?;
                }
                p
            }
        })
    }

    // Each step reads one more time coefficient from the right sides.
    fn advance(&mut self, steps: usize) -> Result<()> {
        while self.steps < steps {
            let r = self.steps;
            let rates = collect(
                self.rates
                    .iter()
                    .map(|(_, t)| self.eval(t, r, &|s| self.symbol(s))),
            )?;
            for (i, p) in rates.into_iter().enumerate() {
                let order = self.rates[i].0;
                let rise = (r + 1..=r + order).map(Z::from).product();
                let scale = N::exact(Fraction(Z::one(), rise))?;
                for (mut k, c) in p.into_iter().filter(|(k, _)| k[0] == r) {
                    k[0] += order;
                    insert(&mut self.unknowns[i], k, c.mul(&scale)?)?;
                }
            }
            self.steps += 1;
        }
        Ok(())
    }

    // The coefficients found so far already solve the system exactly.
    fn closes(&self) -> Result<bool> {
        for (i, (order, t)) in self.rates.iter().enumerate() {
            let left = self.symbol(&Symbol::Jet(i, *order, vec![]))?;
            let right = self.eval(t, usize::MAX, &|s| self.symbol(s))?;
            if !sum(&left, &right, -1)?.is_empty() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Solve again for each group, as Lean does, so that the work adds up.
pub(crate) fn observe<N: Number>(e: &V) -> Result<Vec<Option<N>>> {
    let (system, groups) = parse(e)?;
    let (mut out, mut nodes, mut work) = (vec![], 0, 0);
    for g in groups {
        let Some(mut s) = Solver::<N>::new(&system, work)? else {
            return Ok(vec![]);
        };
        let coordinates = [g.time].into_iter().chain(g.point).map(fractions::eval);
        let Some(mut point) = coordinates.collect::<Result<Option<Vec<_>>>>()? else {
            continue;
        };
        let start = s.start.value().clone();
        let elapsed = Fraction::new(&point[0].0 * &start.1 - &start.0 * &point[0].1, &point[0].1 * &start.1);
        point[0] = elapsed.context("invalid time")?;
        let terms = collect(
            g.observations
                .iter()
                .map(|q| system.term(q, Place::Observation, &mut nodes)),
        )?;
        if point[0].0.is_zero() {
            s.advance(terms.iter().map(Term::time).max().unwrap_or(0) + 1)?;
        } else {
            s.advance(STEPS)?;
            if !s.closes()? {
                continue;
            }
        }
        for t in &terms {
            out.push(if t.defined()? {
                let p = s.eval(t, 0, &|a| s.constant(evaluate(&s.symbol(a)?, &point)?))?;
                Some(p.into_values().next().map_or_else(|| exact(&j!(0)), Ok)?)
            } else {
                None
            });
        }
        work = s.work.get();
    }
    Ok(out)
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    observe(e)
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests;
