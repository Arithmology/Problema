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

// Nietslov's image reader names coordinates by single letters. Copies of a
// linear system, and systems expanded from a field extension, continue past
// the twelfth; x is the image and i is reserved.
const MORE: [&str; 12] = ["n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "y", "z"];
fn coord(i: usize) -> String {
    COORDS
        .iter()
        .chain(&MORE)
        .nth(i)
        .map_or_else(|| format!("u{i}"), |s| (*s).to_owned())
}

pub(super) fn linear(args: &[V], vars: &mut V) -> Result<Factors> {
    let n = fixed(&args[0])?;
    let Some(rows) = op(&args[1])?
        .1
        .iter()
        .map(coefficients)
        .collect::<Result<Option<Vec<_>>>>()?
    else {
        return Ok(Factors::default());
    };
    system(n, &rows, &args[2..], None, 1, vars)
}

// Which solution a copy of the equations describes.
#[derive(PartialEq)]
enum Solve {
    Unique,
    // Free coordinates zero.
    Particular,
    // Free coordinates set to these values.
    Specified(Vec<Fraction>),
    // No right side, free coordinate j one and the other free ones zero.
    Kernel(usize),
}

// Minors up to this order are written as signed products of entries.
// Larger ones name an integer table for Nietslov's det.
const WRITTEN: usize = 4;
// Nietslov expands every minor as text, and a few thousand exceed its
// limits. Stop counting before writing them.
const MINORS: usize = 4096;

// Every query is written from the original equations [A | b], with each
// row scaled to integers. The rank of the first k columns counts the orders
// whose minors do not all vanish, and Nietslov evaluates every minor. A
// column is free when it leaves that rank unchanged, the system is
// consistent when b does, and the solution is unique when, in addition, A
// has full column rank. A coordinate query solves its own copy of the
// equations, with free coordinates pinned by those indicators. The copy's
// right side carries the query's indicator, so the copy stays solvable when
// the query is undefined. Over an extension of degree `scale`, ranks over the
// base are `scale` times those over the extension.
fn system(
    n: usize,
    rows: &[Vec<Fraction>],
    queries: &[V],
    modulus: Option<&Z>,
    scale: usize,
    vars: &mut V,
) -> Result<Factors> {
    ensure!(n <= 24, "a manifest names at most 24 coordinates");
    let rows = integral(rows, n, modulus)?;
    let mut m = Minors::new(&rows, n, modulus);
    let index = |v: &V| -> Result<usize> {
        let i = fixed(v)?;
        ensure!(i < n, "linear system index out of range");
        Ok(i)
    };
    let per = |r: String| match scale {
        1 => format!("(x-({r}))"),
        d => format!("(x*{d}-({r}))"),
    };
    let particular = queries.iter().any(|q| q[0] == "particular");
    let mut copies: Vec<(Solve, Vec<String>)> = vec![];
    let mut residuals = vec![];
    for q in queries {
        let (gate, solve, i) = match string(&q[0])? {
            "rank" => {
                residuals.push(per(m.rank(n)?));
                continue;
            }
            "nullity" => {
                residuals.push(per(format!("{n}-{}", m.rank(n)?)));
                continue;
            }
            "consistent" => {
                residuals.push(format!("(x-{})", m.consistent()?));
                continue;
            }
            "determined" => {
                residuals.push(format!("(x-{})", m.unique()?));
                continue;
            }
            "isfree" => {
                residuals.push(format!("(x-{})", m.free(index(&q[1])?)?));
                continue;
            }
            // A unique solution is also the particular one.
            "solution" if particular => (m.unique()?, Solve::Particular, index(&q[1])?),
            "solution" => (m.unique()?, Solve::Unique, index(&q[1])?),
            "particular" => (m.consistent()?, Solve::Particular, index(&q[1])?),
            "specified" => {
                let Some(us) = coefficients(&q[2])? else {
                    continue;
                };
                ensure!(
                    us.len() == n,
                    "a specified assignment needs every coordinate"
                );
                (m.consistent()?, Solve::Specified(us), index(&q[1])?)
            }
            "kernel" => {
                let j = index(&q[1])?;
                (m.free(j)?, Solve::Kernel(j), index(&q[2])?)
            }
            _ => bail!("invalid linear system query"),
        };
        // An indicator that vanishes by the shape of the system leaves the
        // query undefined.
        if gate == "0" {
            continue;
        }
        let k = match copies.iter().position(|(s, _)| *s == solve) {
            Some(k) => k,
            None => {
                let xs = m.copy(&solve, copies.len(), vars)?;
                copies.push((solve, xs));
                copies.len() - 1
            }
        };
        residuals.push(format!("({gate}*(x-{})+1-{gate})", copies[k].1[i]));
    }
    m.finish(residuals)
}

// Squares of the minors of the integer rows [A | b], and indicators built
// from their sums, as named definitions.
struct Minors<'a> {
    rows: &'a [Vec<Z>],
    n: usize,
    modulus: Option<&'a Z>,
    definitions: serde_json::Map<String, V>,
    given: serde_json::Map<String, V>,
    sizes: Map<String, usize>,
    groups: Map<(usize, usize), Option<String>>,
    written: usize,
    equations: Vec<String>,
}

impl<'a> Minors<'a> {
    fn new(rows: &'a [Vec<Z>], n: usize, modulus: Option<&'a Z>) -> Self {
        Self {
            rows,
            n,
            modulus,
            definitions: Default::default(),
            given: Default::default(),
            sizes: Map::new(),
            groups: Map::new(),
            written: 0,
            equations: vec![],
        }
    }

    // The length of a text once every name is replaced by its value.
    fn size(&self, s: &str) -> usize {
        let words = s.split(|c: char| !c.is_ascii_alphanumeric());
        let (added, named) = words.fold((0, 0), |(a, n), w| match self.sizes.get(w) {
            Some(k) => (a + k + 2, n + w.len()),
            None => (a, n),
        });
        s.len() + added - named
    }

    fn define(&mut self, name: String, value: String) -> String {
        self.sizes.insert(name.clone(), self.size(&value));
        self.definitions
            .insert(name.clone(), j!({ "value": value }));
        name
    }

    // The minor on these rows and columns: a signed sum of products of
    // entries, or the determinant of an integer table. None when each
    // product in its expansion has a zero entry.
    fn minor(&mut self, rs: &[usize], cs: &[usize]) -> Result<Option<String>> {
        let rows = self.rows;
        let entry = |i: usize, j: usize| &rows[rs[i]][cs[j]];
        Ok(Some(if rs.is_empty() {
            "1".into()
        } else if rs.len() == 1 {
            let x = entry(0, 0);
            if x.is_zero() {
                return Ok(None);
            }
            let t = coefficient(&x.abs());
            if x.is_negative() {
                format!("(0-{t})")
            } else {
                t
            }
        } else if rs.len() <= WRITTEN {
            let mut terms = vec![];
            for (p, odd) in permutations(rs.len()) {
                let xs: Vec<&Z> = p.iter().enumerate().map(|(i, &j)| entry(i, j)).collect();
                if xs.iter().any(|x| x.is_zero()) {
                    continue;
                }
                let negative = xs.iter().filter(|x| x.is_negative()).count() % 2 == 1;
                terms.push((odd != negative, magnitude(&xs)));
            }
            if terms.is_empty() {
                return Ok(None);
            }
            format!("({})", signed(terms))
        } else {
            let mut table = vec![];
            for &r in rs {
                let row: Option<Vec<i64>> = cs.iter().map(|&c| rows[r][c].to_i64()).collect();
                table.push(row.context("minor entry exceeds a 64-bit table")?);
            }
            let name = format!("M{}", self.given.len());
            self.given.insert(name.clone(), j!({ "entries": table }));
            format!("det({name})")
        }))
    }

    // The square of the minor on these rows and columns, reduced modulo p
    // over a prime field.
    fn square(&mut self, rs: &[usize], cs: &[usize]) -> Result<Option<String>> {
        let det = match self.minor(rs, cs)? {
            None => return Ok(None),
            // A square needs no sign.
            Some(_) if rs.len() == 1 => coefficient(&self.rows[rs[0]][cs[0]].abs()),
            Some(det) => det,
        };
        Ok(Some(match self.modulus {
            None => format!("{det}^2"),
            Some(p) => format!("mod({det}^2,{p})"),
        }))
    }

    // Stop counting minors before writing too many of them.
    fn count(&mut self, minors: Option<usize>) -> Result<()> {
        self.written += minors
            .filter(|k| *k <= MINORS - self.written)
            .context("too many minors for a manifest")?;
        Ok(())
    }

    // The squares of the minors of order s whose last column is c and whose
    // other columns come before c among the first n.
    fn group(&mut self, c: usize, s: usize) -> Result<Option<String>> {
        if let Some(g) = self.groups.get(&(c, s)) {
            return Ok(g.clone());
        }
        let (m, before) = (self.rows.len(), c.min(self.n));
        let count = binomial(before, s - 1)
            .zip(binomial(m, s))
            .and_then(|(a, b)| a.checked_mul(b));
        self.count(count)?;
        let mut terms = vec![];
        for mut cs in subsets(before, s - 1) {
            cs.push(c);
            for rs in subsets(m, s) {
                terms.extend(self.square(&rs, &cs)?);
            }
        }
        let g = (!terms.is_empty()).then(|| self.define(format!("g{c}s{s}"), terms.join("+")));
        self.groups.insert((c, s), g.clone());
        Ok(g)
    }

    // The squares of the minors of order s among the first k columns.
    fn sigma(&mut self, k: usize, s: usize) -> Result<Option<String>> {
        let mut gs = vec![];
        for c in s - 1..k {
            gs.extend(self.group(c, s)?);
        }
        Ok((!gs.is_empty()).then(|| gs.join("+")))
    }

    // The rank of the first k columns: the number of orders whose minors
    // among them do not all vanish.
    fn rank(&mut self, k: usize) -> Result<String> {
        let name = format!("r{k}");
        if self.sizes.contains_key(&name) {
            return Ok(name);
        }
        let mut orders = vec![];
        for s in 1..=k.min(self.rows.len()) {
            // Every product of a larger minor contains one of these products.
            let Some(g) = self.sigma(k, s)? else {
                break;
            };
            orders.push(nonzero(&g));
        }
        Ok(if orders.is_empty() {
            "0".into()
        } else {
            self.define(name, orders.join("+"))
        })
    }

    // The sum over the sets S of s columns among the first k, and the sets R
    // of s+1 rows that contain row i, of det([A_S e_i][R])·det([A_S a_c][R]),
    // where a_c is column c and e_i the unit vector of row i. Expanding the
    // first determinant along e_i leaves the minor on the rows R without i.
    fn cross(&mut self, i: usize, c: usize, k: usize, s: usize) -> Result<Option<String>> {
        ensure!(i < self.rows.len(), "row index out of range");
        let others = self.rows.len() - 1;
        let count = binomial(k, s)
            .zip(binomial(others, s))
            .and_then(|(a, b)| a.checked_mul(b)?.checked_mul(2));
        self.count(count)?;
        let mut terms = vec![];
        for cs in subsets(k, s) {
            let mut wide = cs.clone();
            wide.push(c);
            for rs in subsets(others, s) {
                let rs: Vec<_> = rs.iter().map(|&r| r + usize::from(r >= i)).collect();
                // Row i sits at position p of R, counting from zero.
                let p = rs.iter().filter(|&&r| r < i).count();
                let mut full = rs.clone();
                full.insert(p, i);
                if let (Some(a), Some(b)) = (self.minor(&rs, &cs)?, self.minor(&full, &wide)?) {
                    let t = if a == "1" { b } else { format!("{a}*{b}") };
                    terms.push(((p + s) % 2 == 1, t));
                }
            }
        }
        Ok((!terms.is_empty()).then(|| signed(terms)))
    }

    // Column k is free when it leaves the rank of the columns before it
    // unchanged.
    fn free(&mut self, k: usize) -> Result<String> {
        let name = format!("f{k}");
        if self.sizes.contains_key(&name) {
            return Ok(name);
        }
        let step = format!("{}-{}", self.rank(k + 1)?, self.rank(k)?);
        Ok(self.define(name, zero(&step)))
    }

    // The system is consistent when its right side, column n, is free.
    fn consistent(&mut self) -> Result<String> {
        self.free(self.n)
    }

    // The solution is unique when A has a nonzero minor of order n and, with
    // more equations than unknowns, [A | b] has none of order n+1.
    fn unique(&mut self) -> Result<String> {
        let (m, n) = (self.rows.len(), self.n);
        if n == 0 {
            return self.consistent();
        }
        if self.sizes.contains_key("un") {
            return Ok("un".into());
        }
        if m < n {
            return Ok("0".into());
        }
        let Some(full) = self.group(n - 1, n)? else {
            return Ok("0".into());
        };
        let mut value = nonzero(&full);
        if m > n
            && let Some(more) = self.group(n, n + 1)?
        {
            value = format!("{value}*{}", zero(&more));
        }
        Ok(self.define("un".into(), value))
    }

    // A copy of the equations on letters of its own, with free coordinates
    // pinned as `solve` asks. Returns its coordinates in those letters.
    fn copy(&mut self, solve: &Solve, index: usize, vars: &mut V) -> Result<Vec<String>> {
        let n = self.n;
        ensure!(
            (index + 1) * n <= 24,
            "a manifest names at most 24 coordinates"
        );
        let letters: Vec<_> = (index * n..(index + 1) * n).map(coord).collect();
        let mut xs = vec![];
        for (k, c) in letters.iter().enumerate() {
            vars[c] = j!("rational");
            xs.push(match solve {
                Solve::Unique => c.clone(),
                Solve::Particular => format!("(1-{})*{c}", self.free(k)?),
                Solve::Specified(us) => {
                    let f = self.free(k)?;
                    format!("((1-{f})*{c}+{f}*{})", self.value(&us[k])?)
                }
                Solve::Kernel(j) if *j == k => {
                    let f = self.free(k)?;
                    format!("((1-{f})*{c}+{f})")
                }
                Solve::Kernel(_) => format!("(1-{})*{c}", self.free(k)?),
            });
        }
        let gate = match solve {
            Solve::Unique => Some(self.unique()?),
            Solve::Particular | Solve::Specified(_) => Some(self.consistent()?),
            Solve::Kernel(_) => None,
        };
        // Over the residues modulo p, each letter is one of 0, …, p-1 and
        // each equation holds up to a multiple of p.
        if let Some(p) = self.modulus {
            let top = p - Z::one();
            for c in &letters {
                self.equations.push(format!("{}=0", upto(c, &top)?));
            }
        } else if self.rows.is_empty() {
            // Nietslov needs every letter in an equation.
            let zeros = letters.iter().map(|c| format!("0*{c}")).collect();
            self.equations.push(format!("{}=0", sum(zeros)));
        }
        let rows = self.rows;
        for row in rows {
            let mut terms = vec![];
            for (k, a) in row[..n].iter().enumerate() {
                terms.push(if a.is_zero() {
                    (false, format!("0*{}", letters[k]))
                } else {
                    (a.is_negative(), times(&a.abs(), &xs[k]))
                });
            }
            let b = &row[n];
            if let Some(g) = &gate
                && !b.is_zero()
            {
                terms.push((!b.is_negative(), times(&b.abs(), g)));
            }
            let lhs = signed(terms);
            self.equations.push(match self.modulus {
                None => format!("{lhs}=0"),
                Some(p) => {
                    // The left side lies in -(p-1)..=reach, so its multiple
                    // of p is one of 0, p, …, (reach/p)·p.
                    let reach: Z = row[..n].iter().map(|a| a * (p - Z::one())).sum();
                    format!("{}=0", upto(&format!("({lhs})/{p}"), &(reach / p))?)
                }
            });
        }
        Ok(xs)
    }

    fn value(&self, u: &Fraction) -> Result<String> {
        Ok(match self.modulus {
            None => scalar(u),
            Some(p) => {
                ensure!(u.1.is_one(), "expected a residue");
                u.0.mod_floor(p).to_string()
            }
        })
    }

    fn finish(self, residuals: Vec<String>) -> Result<Factors> {
        // Keep the definitions and tables that the equations reach.
        let mut used = Set::new();
        let mut pending: Vec<String> = residuals.iter().chain(&self.equations).cloned().collect();
        while let Some(s) = pending.pop() {
            for w in s.split(|c: char| !c.is_ascii_alphanumeric()) {
                if used.insert(w.to_string())
                    && let Some(v) = self.definitions.get(w)
                {
                    pending.push(v["value"].as_str().unwrap_or_default().into());
                }
            }
        }
        // Nietslov bounds every expanded equation and all the text it
        // compiles.
        let product = self.size(&residuals.join("*")) + 2;
        let widest = (self.equations.iter().map(|e| self.size(e))).fold(product, usize::max);
        let total: usize = (self.sizes.iter())
            .filter(|(k, _)| used.contains(*k))
            .map(|(_, v)| v)
            .sum();
        ensure!(
            widest <= 1_900_000 && total <= 12_000_000,
            "minor declaration exceeds manifest limits"
        );
        let mut out = Factors::from(residuals);
        let reached = |(k, _): &(String, V)| used.contains(k);
        out.definitions = self.definitions.into_iter().filter(reached).collect();
        out.given = self.given.into_iter().filter(reached).collect();
        out.equations = self.equations;
        Ok(out)
    }
}

// Rows [b, a…] as integer rows [a…, b]. Over the rationals each row is
// scaled by the least common multiple of its denominators. Over a prime
// field each entry is its least residue.
fn integral(rows: &[Vec<Fraction>], n: usize, modulus: Option<&Z>) -> Result<Vec<Vec<Z>>> {
    let mut out = vec![];
    for row in rows {
        ensure!(
            row.len() == n + 1,
            "an equation needs a coefficient for every coordinate"
        );
        let d = row.iter().fold(Z::one(), |d, x| d.lcm(&x.1));
        let mut ints = vec![];
        for x in row[1..].iter().chain(&row[..1]) {
            ints.push(match modulus {
                None => &x.0 * (&d / &x.1),
                Some(p) => {
                    ensure!(x.1.is_one(), "expected a residue");
                    x.0.mod_floor(p)
                }
            });
        }
        out.push(ints);
    }
    Ok(out)
}

// A sum of signed terms. A leading minus subtracts from zero.
fn signed(terms: Vec<(bool, String)>) -> String {
    let mut out = String::new();
    for (negative, t) in terms {
        if negative {
            out += if out.is_empty() { "0-" } else { "-" };
        } else if !out.is_empty() {
            out.push('+');
        }
        out += &t;
    }
    if out.is_empty() { "0".into() } else { out }
}

// The product of the absolute values, leaving out ones.
fn magnitude(xs: &[&Z]) -> String {
    let factors: Vec<_> = (xs.iter())
        .filter(|x| !x.abs().is_one())
        .map(|x| coefficient(&x.abs()))
        .collect();
    if factors.is_empty() {
        "1".into()
    } else {
        factors.join("*")
    }
}

fn times(a: &Z, x: &str) -> String {
    if a.is_one() {
        x.into()
    } else {
        format!("{}*{x}", coefficient(a))
    }
}

// The k-element subsets of 0..n.
fn subsets(n: usize, k: usize) -> Vec<Vec<usize>> {
    if k == 0 {
        return vec![vec![]];
    }
    let mut out = vec![];
    for last in k - 1..n {
        for mut s in subsets(last, k - 1) {
            s.push(last);
            out.push(s);
        }
    }
    out
}

fn binomial(n: usize, k: usize) -> Option<usize> {
    if k > n {
        return Some(0);
    }
    (0..k).try_fold(1usize, |c, i| Some(c.checked_mul(n - i)? / (i + 1)))
}

// The permutations of 0..k, each with whether it is odd. Inserting the
// largest entry before j smaller ones adds j inversions.
fn permutations(k: usize) -> Vec<(Vec<usize>, bool)> {
    let mut out = vec![(vec![], false)];
    for i in 0..k {
        let mut next = vec![];
        for (p, odd) in out {
            for at in 0..=i {
                let mut q = p.clone();
                q.insert(at, i);
                next.push((q, odd != ((i - at) % 2 == 1)));
            }
        }
        out = next;
    }
    out
}

// The integers 0..=k as the roots of one polynomial.
fn upto(v: &str, k: &Z) -> Result<String> {
    let k = k.to_usize().context("modulus too large for a manifest")?;
    ensure!(k < 100_000, "modulus too large for a manifest");
    Ok(format!(
        "({})",
        (0..=k)
            .map(|m| format!("({v}-{m})"))
            .collect::<Vec<_>>()
            .join("*")
    ))
}

// A system over a field of degree d over its base becomes a system over the
// base with d coordinates per unknown: coordinate p of a·r^k is the entry for
// unknown (j, k) in equation (i, p). Queries name the reported coordinate.
pub(super) fn field(e: &V, vars: &mut V) -> Result<Factors> {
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
            return Ok(Factors::default());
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
    let modulus = match &f.base {
        Base::Rationals => None,
        Base::Modulo(p) => Some(p),
    };
    system(n * d, &rows, &queries, modulus, d, vars)
}

fn fraction(x: &Fraction) -> V {
    if x.1.is_one() {
        value(&x.0)
    } else {
        j!(["div", value(&x.0), value(&x.1)])
    }
}

// Every query is written from the generators and its test vector, the
// columns of one integer matrix A, each scaled by the common denominator of
// its entries. Scaling a column changes neither a span nor whether a vector
// lies in it. The generators span s dimensions when their minors of order s
// do not all vanish and those of order s+1 do. For that s, sums over the sets
// S of s generators, R' of s coordinates and R of s+1 coordinates give
//     Σ det(A[R', S])² · u·(w - Pw) = Σ det([A_S u][R])·det([A_S w][R]),
// where P projects onto the span. By Cauchy–Binet each side sums, over S, the
// Gram determinant of S and that of its Gram matrix bordered by u and w. The
// bordered one is the Gram determinant times u·(w - Pw) when S is a basis,
// and both vanish when it is not, so the sums choose no basis. With u = w a
// test vector this gives its squared distance, and with u a unit vector a
// coordinate of its residual. Basis vector k is the residual of the
// generator that raises the rank of the generators before it from k to k+1,
// over those generators.
pub(super) fn subspaces(e: &V) -> Result<Factors> {
    use crate::subspaces::{Row, span};
    let (n, vs, qs) = span(e)?;
    let m = vs.len();
    let mut columns = vec![];
    for v in vs {
        let Some(row) = Row::read(v, n)? else {
            return Ok(Factors::default());
        };
        columns.push(row);
    }
    // Each test vector once, after the generators. An undefined one leaves
    // its query without a value.
    let mut tested = vec![];
    for q in qs {
        let x = match string(&q[0])? {
            "dimension" | "independent" | "basis" => None,
            _ => Row::read(&q[1], n)?,
        };
        tested.push(x.map(|x| match columns[m..].iter().position(|c| *c == x) {
            Some(k) => m + k,
            None => {
                columns.push(x);
                columns.len() - 1
            }
        }));
    }
    let rows: Vec<Vec<Z>> = (0..n)
        .map(|r| columns.iter().map(|c| c.xs[r].clone()).collect())
        .collect();
    let scales: Vec<_> = columns[..m].iter().map(|c| c.den.clone()).collect();
    let mut g = Generators::new(&rows, m)?;
    let mut residuals = vec![];
    for (q, c) in qs.iter().zip(tested) {
        let tag = string(&q[0])?;
        let index = |v: &V| -> Result<usize> {
            let i = fixed(v)?;
            ensure!(i < n, "subspace index out of range");
            Ok(i)
        };
        residuals.push(match (tag, c) {
            ("dimension", _) => format!("(x-({}))", g.rank),
            ("independent", _) => format!("(x-{})", equals(&g.rank, m)),
            ("basis", _) => {
                let (k, i) = (fixed(&q[1])?, index(&q[2])?);
                ensure!(k < m, "subspace index out of range");
                let Some(d) = g.pivots(k, &scales)? else {
                    continue;
                };
                // No generator raises the rank from k when d vanishes.
                let t = g.basis(k, i)?;
                format!("(x*{d}-({}*{t}+{}))", nonzero(&d), zero(&d))
            }
            (_, None) => continue,
            (_, Some(c)) => {
                let x = &columns[c];
                let scale = coefficient(&x.den);
                match tag {
                    "contains" => match g.distance(c)?.as_str() {
                        "0" => "(x-1)".into(),
                        d => format!("(x-{})", zero(d)),
                    },
                    "perpendicular" => format!("(x-{})", g.perpendicular(c)),
                    "distancesq" => {
                        let d = match scale.as_str() {
                            "1" => g.gram.clone(),
                            s => product(&format!("{s}^2"), &g.gram),
                        };
                        format!("(x*{d}-{})", g.distance(c)?)
                    }
                    "residual" => {
                        let i = index(&q[2])?;
                        let d = product(&scale, &g.gram);
                        format!("(x*{d}-{})", g.residual(i, c)?)
                    }
                    "project" => {
                        let i = index(&q[2])?;
                        let d = product(&scale, &g.gram);
                        let mut terms = vec![(true, g.residual(i, c)?)];
                        let v = &x.xs[i];
                        if !v.is_zero() {
                            terms.insert(0, (v.is_negative(), times(&v.abs(), &g.gram)));
                        }
                        format!("(x*{d}-({}))", signed(terms))
                    }
                    _ => bail!("invalid subspace query"),
                }
            }
        });
    }
    g.minors.finish(residuals)
}

// The minors of the generators, the first m columns, and of the test
// vectors after them, each with the generators before it.
struct Generators<'a> {
    minors: Minors<'a>,
    m: usize,
    rank: String,
    // [rank = s] and the squares of the minors of order s, for each order s
    // that the generators can reach.
    orders: Vec<(String, String)>,
    // The squares of the generators' minors of order rank: by Cauchy–Binet,
    // the sum of the Gram determinants of the bases among them.
    gram: String,
}

impl<'a> Generators<'a> {
    fn new(rows: &'a [Vec<Z>], m: usize) -> Result<Self> {
        let mut minors = Minors::new(rows, m, None);
        let rank = minors.rank(m)?;
        // Nietslov charges every atom of an open group, so the indicators
        // are named groups of their own.
        let has = |minors: &mut Minors, s: usize| match equals(&rank, s) {
            t if t.len() == 1 => t,
            t => minors.define(format!("h{s}"), t),
        };
        let mut orders = vec![(has(&mut minors, 0), "1".to_string())];
        for s in 1..=m.min(rows.len()) {
            match minors.sigma(m, s)? {
                Some(g) => orders.push((has(&mut minors, s), g)),
                None => break,
            }
        }
        let gram = weigh(orders.iter().map(|(t, g)| (t.clone(), Some(g.clone()))));
        let gram = if gram.bytes().all(|c| c.is_ascii_digit()) {
            gram
        } else {
            minors.define("gm".into(), gram)
        };
        Ok(Self {
            minors,
            m,
            rank,
            orders,
            gram,
        })
    }

    // A named sum over the orders the generators can reach.
    fn over_orders(
        &mut self,
        name: String,
        mut term: impl FnMut(&mut Minors<'a>, usize) -> Result<Option<String>>,
    ) -> Result<String> {
        if self.minors.sizes.contains_key(&name) {
            return Ok(name);
        }
        let mut terms = vec![];
        for (s, (t, _)) in self.orders.iter().enumerate() {
            terms.push((t.clone(), term(&mut self.minors, s)?));
        }
        let value = weigh(terms.into_iter());
        Ok(if value == "0" {
            value
        } else {
            self.minors.define(name, value)
        })
    }

    // The squared distance of column c from the span, times gram and the
    // square of its scale.
    fn distance(&mut self, c: usize) -> Result<String> {
        self.over_orders(format!("d{c}"), |a, s| a.group(c, s + 1))
    }

    // Coordinate i of the residual of column c, times gram and its scale.
    fn residual(&mut self, i: usize, c: usize) -> Result<String> {
        let m = self.m;
        self.over_orders(format!("t{c}i{i}"), |a, s| a.cross(i, c, m, s))
    }

    // Whether column c is orthogonal to every generator.
    fn perpendicular(&self, c: usize) -> String {
        let rows = self.minors.rows;
        let mut dots = vec![];
        for j in 0..self.m {
            let mut terms = vec![];
            for row in rows {
                let (a, b) = (&row[j], &row[c]);
                if !a.is_zero() && !b.is_zero() {
                    terms.push((a.is_negative() != b.is_negative(), magnitude(&[a, b])));
                }
            }
            if !terms.is_empty() {
                dots.push(format!("({})^2", signed(terms)));
            }
        }
        if dots.is_empty() {
            "1".into()
        } else {
            zero(&sum(dots))
        }
    }

    // Generator j is basis vector k when it raises the rank of those before
    // it from k. The sum over such j of the squares of the minors of order k
    // of the generators before j, times the scale of j. None when no
    // generator can raise the rank from k.
    fn pivots(&mut self, k: usize, scales: &[Z]) -> Result<Option<String>> {
        let name = format!("b{k}");
        if self.minors.sizes.contains_key(&name) {
            return Ok(Some(name));
        }
        let mut terms = vec![];
        for (j, scale) in scales.iter().enumerate().skip(k) {
            let Some(pivot) = self.pivot(j, k)? else {
                continue;
            };
            let scale = coefficient(scale);
            let squares = match k {
                0 => Some(scale),
                _ => (self.minors.sigma(j, k)?).map(|g| format!("({g})*{scale}")),
            };
            terms.push((pivot, squares));
        }
        let value = weigh(terms.into_iter());
        Ok((value != "0").then(|| self.minors.define(name, value)))
    }

    // Coordinate i of basis vector k, times the matching term of pivots.
    fn basis(&mut self, k: usize, i: usize) -> Result<String> {
        let name = format!("b{k}i{i}");
        if self.minors.sizes.contains_key(&name) {
            return Ok(name);
        }
        let mut terms = vec![];
        for j in k..self.m {
            let Some(pivot) = self.pivot(j, k)? else {
                continue;
            };
            terms.push((pivot, self.minors.cross(i, j, j, k)?));
        }
        let value = weigh(terms.into_iter());
        Ok(if value == "0" {
            value
        } else {
            self.minors.define(name, value)
        })
    }

    // [the generators before j have rank k and generator j raises it].
    fn pivot(&mut self, j: usize, k: usize) -> Result<Option<String>> {
        let name = format!("p{j}k{k}");
        if self.minors.sizes.contains_key(&name) {
            return Ok(Some(name));
        }
        let before = self.minors.rank(j)?;
        let at = equals(&before, k);
        if at == "0" {
            return Ok(None);
        }
        let raises = format!("(1-{})", self.minors.free(j)?);
        Ok(Some(self.minors.define(name, product(&at, &raises))))
    }
}

// [a = s], where a is a closed expression or an integer.
fn equals(a: &str, s: usize) -> String {
    match a.parse::<usize>() {
        Ok(v) => u8::from(v == s).to_string(),
        Err(_) => zero(&format!("{a}-{s}")),
    }
}

// The sum of the weighted terms, leaving out the ones that vanish.
fn weigh(terms: impl Iterator<Item = (String, Option<String>)>) -> String {
    let mut out = vec![];
    for (weight, term) in terms {
        let Some(term) = term else { continue };
        match weight.as_str() {
            "0" => {}
            "1" => out.push(term),
            _ => out.push(format!("{weight}*({term})")),
        }
    }
    sum(out)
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
