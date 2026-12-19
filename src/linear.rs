//! Untrusted sparse elimination. Only the independently checked change of
//! coordinates may be used in a certificate. All intermediate integers are exact.
use super::*;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Key {
    Constant,
    Parameter(u64),
    Quotient(usize),
    Variable(String),
}
use Key::*;
pub(crate) type Form = Map<Key, Z>;
pub(crate) type Cut = (Z, Form);
fn term(k: Key, n: Z) -> Form {
    if n.is_zero() {
        Form::new()
    } else {
        Form::from([(k, n)])
    }
}
fn var(x: &str) -> Key {
    Variable(x.to_owned())
}
fn add(mut a: Form, b: &Form) -> Form {
    for (k, v) in b {
        let n = a.entry(k.clone()).or_default();
        *n += v;
        if n.is_zero() {
            a.remove(k);
        }
    }
    a
}
fn scale(n: &Z, f: &Form) -> Result<Form> {
    if n.is_zero() {
        return Ok(Form::new());
    }
    f.iter()
        .map(|(k, c)| {
            let v = n * c;
            ensure!(v.bits() <= 512, "elimination coefficients too large");
            Ok((k.clone(), v))
        })
        .collect()
}
fn neg(f: &Form) -> Result<Form> {
    scale(&Z::from(-1), f)
}
fn sub(a: Form, b: &Form) -> Result<Form> {
    Ok(add(a, &neg(b)?))
}
fn substitute(f: &Form, rows: &Map<Key, Form>) -> Result<Form> {
    let mut result = Form::new();
    for (k, n) in f {
        let v = if let Some(row) = rows.get(k) {
            scale(n, row)?
        } else {
            term(k.clone(), n.clone())
        };
        result = add(result, &v);
    }
    Ok(result)
}
pub(crate) fn constant(f: &Form) -> Result<Z> {
    ensure!(
        f.keys().all(|k| *k == Constant),
        "expected fixed integer multipliers"
    );
    Ok(f.get(&Constant).cloned().unwrap_or_default())
}
pub(crate) fn affine(e: &V) -> Result<Form> {
    if let Some(i) = index(e) {
        return Ok(term(Parameter(i), Z::one()));
    }
    if e.is_number() {
        return Ok(term(Constant, Z::from(small(e)?)));
    }
    match op(e)? {
        ("var", [x]) => Ok(term(var(string(x)?), Z::one())),
        ("add", args) => args
            .iter()
            .try_fold(Form::new(), |a, x| Ok(add(a, &affine(x)?))),
        ("sub", [a, b]) => sub(affine(a)?, &affine(b)?),
        ("mul", args) => args.iter().try_fold(term(Constant, Z::one()), |a, x| {
            let b = affine(x)?;
            if let Ok(n) = constant(&a) {
                scale(&n, &b)
            } else {
                scale(&constant(&b)?, &a)
            }
        }),
        _ => bail!("expected an affine integer term"),
    }
}
pub(crate) fn bounds(e: &V) -> Result<Vec<Form>> {
    if let Some(b) = e.as_bool() {
        return Ok(if b {
            vec![]
        } else {
            vec![term(Constant, Z::one())]
        });
    }
    match op(e)? {
        ("and", children) => Ok(collect(children.iter().map(bounds))?
            .into_iter()
            .flatten()
            .collect()),
        ("eq", [a, b]) => {
            let f = sub(affine(a)?, &affine(b)?)?;
            Ok(vec![f.clone(), neg(&f)?])
        }
        (op @ ("le" | "lt" | "ge" | "gt"), [a, b]) => {
            let mut f = sub(affine(a)?, &affine(b)?)?;
            if op.starts_with('g') {
                f = neg(&f)?;
            }
            if op.ends_with('t') {
                f = add(f, &term(Constant, Z::one()));
            }
            Ok(vec![f])
        }
        _ => bail!("expected a conjunction of linear comparisons"),
    }
}

#[derive(Default)]
struct Constraints {
    free: Vec<Key>,
    equations: Vec<Form>,
    cuts: Vec<Form>,
}
impl Constraints {
    fn gather(&mut self, e: &V) -> Result<()> {
        match op(e) {
            Ok(("and", children)) => {
                for child in children {
                    self.gather(child)?
                }
            }
            Ok(("eq", [a, b])) => {
                let (a, b) = if b[0] == "mod" { (b, a) } else { (a, b) };
                if let Ok(("mod", [lhs, m])) = op(a) {
                    // The remainder range makes the hidden quotient unique.
                    let aux = var(&format!("@{}", self.free.len()));
                    self.free.push(aux.clone());
                    let eq = sub(affine(lhs)?, &affine(b)?)?;
                    self.equations.push(add(eq, &term(aux, -int(m)?)));
                    self.cuts
                        .extend(bounds(&j!(["and", ["le", 0, b], ["lt", b, m]]))?);
                } else {
                    self.equations.push(sub(affine(a)?, &affine(b)?)?);
                }
            }
            _ => self.cuts.extend(bounds(e)?),
        }
        Ok(())
    }
}

fn bezout(mut a: Z, mut b: Z) -> (Z, Z, Z) {
    let (mut x, mut y, mut s, mut t) = (Z::one(), Z::zero(), Z::zero(), Z::one());
    while !b.is_zero() {
        let (d, r) = a.div_mod_floor(&b);
        (a, b, x, y, s, t) = (b, r, s.clone(), t.clone(), x - &d * s, y - d * t);
    }
    if a.is_positive() {
        (a, x, y)
    } else {
        (-a, -x, -y)
    }
}

pub(crate) struct Line {
    pub origin: Map<String, Form>,
    pub step: Map<String, Z>,
    pub cuts: Vec<Cut>,
    pub quotients: Vec<(Form, Z)>,
}
#[derive(Default, Clone)]
pub(crate) struct Interval {
    pub lo: Option<Z>,
    pub hi: Option<Z>,
}
impl Interval {
    pub fn meet(&mut self, other: Self) {
        if let Some(l) = other.lo
            && self.lo.as_ref().is_none_or(|x| x < &l)
        {
            self.lo = Some(l)
        }
        if let Some(h) = other.hi
            && self.hi.as_ref().is_none_or(|x| x > &h)
        {
            self.hi = Some(h)
        }
    }
    pub fn cut(a: &Z, b: &Z) -> Self {
        if a.is_positive() {
            Self {
                lo: None,
                hi: Some(b.div_floor(a)),
            }
        } else if a.is_negative() {
            Self {
                lo: Some(-b.div_floor(&-a)),
                hi: None,
            }
        } else if b.is_negative() {
            Self {
                lo: Some(Z::one()),
                hi: Some(Z::zero()),
            }
        } else {
            Self::default()
        }
    }
    pub fn empty(&self) -> bool {
        matches!((&self.lo,&self.hi),(Some(l),Some(h)) if h<l)
    }
    pub fn first(&self) -> Option<Z> {
        if self.empty() {
            None
        } else {
            Some(
                self.lo
                    .clone()
                    .or_else(|| self.hi.clone())
                    .unwrap_or_default(),
            )
        }
    }
    pub fn contains(&self, k: &Z) -> bool {
        self.lo.as_ref().is_none_or(|x| x <= k) && self.hi.as_ref().is_none_or(|x| x >= k)
    }
    pub fn count(&self) -> V {
        match (&self.lo, &self.hi) {
            (Some(l), Some(h)) => value((h - l + Z::one()).max(Z::zero())),
            _ => j!("infinite"),
        }
    }
    pub fn shape(&self) -> &'static str {
        if self.empty() {
            "empty"
        } else if self.lo.is_none() || self.hi.is_none() {
            "unbounded"
        } else if self.lo == self.hi {
            "singleton"
        } else {
            "boundedMany"
        }
    }
}
pub(crate) fn optional(v: &Option<Z>) -> V {
    v.as_ref().map(value).unwrap_or_default()
}

impl Line {
    pub fn eliminate(p: &V) -> Result<Self> {
        let mut names = collect(
            array(&p["integers"])?
                .iter()
                .map(|v| Ok(string(v)?.to_owned())),
        )?;
        names.sort();
        let mut equations = Constraints {
            free: names.iter().map(|x| var(x)).collect(),
            ..Default::default()
        };
        equations.gather(&p["where"])?;
        let Constraints {
            mut free,
            equations,
            cuts,
        } = equations;
        ensure!(free.len() <= 24, "too many quotient variables");
        let mut rows: Map<_, _> = free
            .iter()
            .map(|v| (v.clone(), term(v.clone(), Z::one())))
            .collect();
        let mut quotients = vec![];
        for eq in &equations {
            let mut row = substitute(eq, &rows)?;
            let mut active = free.iter().filter(|x| row.contains_key(*x));
            let Some(pivot) = active.next().cloned() else {
                continue;
            };
            let mut a = row[&pivot].clone();
            for x in active {
                let b = &row[x];
                let (g, u, v) = bezout(a.clone(), b.clone());
                let changes = Map::from([
                    (
                        pivot.clone(),
                        add(term(pivot.clone(), u), &term(x.clone(), -b / &g)),
                    ),
                    (
                        x.clone(),
                        add(term(pivot.clone(), v), &term(x.clone(), &a / &g)),
                    ),
                ]);
                for r in rows.values_mut() {
                    *r = substitute(r, &changes)?;
                }
                a = g;
            }
            row.retain(|k, _| !free.contains(k));
            let rhs = scale(&-a.signum(), &row)?;
            let g = a.abs();
            let origin = if let Ok(c) = constant(&rhs) {
                term(Constant, c.div_floor(&g))
            } else if g.is_one() {
                rhs
            } else {
                let key = Quotient(quotients.len());
                quotients.push((rhs, g));
                term(key, Z::one())
            };
            let change = Map::from([(pivot.clone(), origin)]);
            for r in rows.values_mut() {
                *r = substitute(r, &change)?;
            }
            free.retain(|k| k != &pivot);
        }
        ensure!(
            free.len() <= 1,
            "more than one free integer after elimination"
        );
        let axis = free.first().cloned().unwrap_or_else(|| var(""));
        let mut line = Line {
            origin: Map::new(),
            step: Map::new(),
            cuts: vec![],
            quotients,
        };
        for name in names {
            let mut r = rows[&var(&name)].clone();
            line.step
                .insert(name.clone(), r.remove(&axis).unwrap_or_default());
            line.origin.insert(name, r);
        }
        for eq in &equations {
            let residual = substitute(eq, &rows)?;
            if !residual.is_empty() {
                ensure!(
                    !residual.contains_key(&axis),
                    "failed to eliminate equation"
                );
                line.cuts.push((Z::zero(), residual.clone()));
                line.cuts.push((Z::zero(), neg(&residual)?));
            }
        }
        for f in cuts {
            line.cuts.push(line.restrict(&f)?);
        }
        if free.is_empty() {
            line.cuts
                .extend([(Z::one(), Form::new()), (-Z::one(), Form::new())]);
        }
        Ok(line)
    }
    pub fn restrict(&self, f: &Form) -> Result<Cut> {
        let mut rest = Form::new();
        let mut slope = Z::zero();
        for (k, v) in f {
            if let Variable(x) = k {
                slope += v * &self.step[x];
                rest = add(rest, &scale(v, &self.origin[x])?);
            } else {
                rest.insert(k.clone(), rest.get(k).cloned().unwrap_or_default() + v);
            }
        }
        rest.retain(|_, v| !v.is_zero());
        Ok((slope, neg(&rest)?))
    }
    pub fn interval(&self) -> Result<Interval> {
        let mut region = Interval::default();
        for (a, b) in &self.cuts {
            region.meet(Interval::cut(a, &constant(b)?));
        }
        Ok(region)
    }
    pub fn point(&self, k: &Z) -> Result<V> {
        let mut row = j!({});
        for (x, f) in &self.origin {
            row[x] = value(constant(f)? + &self.step[x] * k);
        }
        Ok(row)
    }
    pub fn support(&self) -> Result<Option<V>> {
        self.interval()?.first().map(|k| self.point(&k)).transpose()
    }
    pub fn solve(&self, p: &V) -> Result<Option<V>> {
        let region = self.interval()?;
        let q = string(&p["ask"])?;
        let hit = self.support()?;
        Ok(Some(match q {
            "all" => {
                let mut step = j!({});
                for (x, n) in &self.step {
                    step[x] = value(n);
                }
                j!({"origin":self.point(&Z::zero())?,"step":step,"lower":optional(&region.lo),"upper":optional(&region.hi)})
            }
            "count" => region.count(),
            "prove" => {
                for f in bounds(&p["claim"])? {
                    let (a, b) = self.restrict(&f)?;
                    let mut search = region.clone();
                    search.meet(Interval::cut(&-a, &(-constant(&b)? - 1)));
                    if !search.empty() {
                        return Ok(None);
                    }
                }
                j!(true)
            }
            "classify" => j!(region.shape()),
            "unique" if region.shape() != "singleton" => return Ok(None),
            "one" | "unique" => return Ok(hit),
            _ => {
                let (a, _) = self.restrict(&affine(&p["cost"])?)?;
                if hit.is_none() || a.is_zero() {
                    return Ok(hit);
                }
                let k = if limits::endpoint(q == "min", a.is_negative()) {
                    region.lo
                } else {
                    region.hi
                };
                return k.map(|k| self.point(&k)).transpose();
            }
        }))
    }
}
