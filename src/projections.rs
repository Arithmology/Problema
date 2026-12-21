//! Eliminate unbounded integer variables. Each difference bound can
//! depend affinely on the free coordinate. The candidate solver numbers
//! variables by binding depth and merges whole intervals after elimination.
use super::*;
use fractions::Fraction;
use linear::Interval;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined results for the projection onto integer t. Quantifiers range over all integers. Bound indices count outwards from zero. Axis is t, affine(a,b) is a*t+b and offset(i,a,b) adds bound(i) to it. Every formula scalar must be defined and slopes must be integral. Least, greatest and finite size apply to feasible t. Above and below give the nearest feasible integers on the indicated side including equality. Among keeps feasible entries. Possible and necessary return 1 for some or every t respectively, 0 otherwise.";
pub(crate) const OPERATORS: &[&str] = &[
    "projections",
    "exists",
    "forall",
    "bound",
    "axis",
    "affine",
    "offset",
    "least",
    "greatest",
    "size",
    "possible",
    "necessary",
    "above",
    "below",
    "among",
];

// Conservative clause and width bounds for every intermediate normal
// form, also checked on symbolic inputs. Negation distributes across the
// clauses. Eliminating k incident edges can add at most floor(k²/4) pairs.
struct Shape(Vec<usize>);

impl Shape {
    fn check(self) -> Result<Self> {
        ensure!(
            self.0.len() <= 32
                && self.0.iter().all(|w| *w <= 32)
                && self.0.iter().sum::<usize>() <= 64,
            "projection normal form too large"
        );
        Ok(self)
    }
    fn complement(self) -> Result<Self> {
        let n = self.0.iter().fold(1usize, |n, w| n.saturating_mul(*w));
        ensure!(n <= 32, "projection complement too large");
        Shape(vec![self.0.len(); n]).check()
    }
    fn project(mut self) -> Result<Self> {
        for w in &mut self.0 {
            *w = (*w).max(*w * *w / 4);
        }
        self.check()
    }
}

fn index_of(i: &V, binders: usize) -> Result<usize> {
    i.as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .filter(|n| *n < binders)
        .context("expected an in-scope integer binder index")
}

fn shape(p: &V, binders: usize, depth: usize, nodes: &mut usize) -> Result<Shape> {
    *nodes += 1;
    ensure!(depth <= 12 && *nodes <= 127, "projection formula too large");
    let child = |p, n: &mut usize| shape(p, binders, depth + 1, n);
    match op(p)? {
        ("and", [a, b]) => {
            let (Shape(u), Shape(v)) = (child(a, nodes)?, child(b, nodes)?);
            Shape(
                u.iter()
                    .flat_map(|x| v.iter().map(move |y| x + y))
                    .collect(),
            )
            .check()
        }
        ("or" | "implies", [a, b]) => {
            let mut left = child(a, nodes)?;
            if p[0] == "implies" {
                left = left.complement()?;
            }
            let right = child(b, nodes)?;
            left.0.extend(right.0);
            left.check()
        }
        ("not", [a]) => child(a, nodes)?.complement(),
        ("exists", [a]) => shape(a, binders + 1, depth + 1, nodes)?.project(),
        ("forall", [a]) => shape(a, binders + 1, depth + 1, nodes)?
            .complement()?
            .project()?
            .complement(),
        (cmp @ ("le" | "gt" | "ge" | "lt" | "eq" | "ne"), [a, b]) => {
            for t in [a, b] {
                match op(t) {
                    Ok(("axis", [])) => (),
                    Ok(("bound", [i])) => {
                        index_of(i, binders)?;
                    }
                    Ok(("affine", [m, c])) | Ok(("offset", [_, m, c])) => {
                        if t[0] == "offset" {
                            index_of(&t[1], binders)?;
                        }
                        fractions::term(m, 1, nodes)?;
                        fractions::term(c, 1, nodes)?;
                    }
                    _ => {
                        fractions::term(t, 1, nodes)?;
                    }
                }
            }
            Ok(match cmp {
                "eq" => Shape(vec![2]),
                "ne" => Shape(vec![1, 1]),
                _ => Shape(vec![1]),
            })
        }
        _ => bail!("invalid integer projection formula"),
    }
}

fn input(e: &V) -> Result<(&V, &[V])> {
    let ("projections", [p, qs @ ..]) = op(e)? else {
        bail!("expected a projection formula")
    };
    ensure!(qs.len() <= 16, "at most 16 projection queries");
    let mut nodes = 0;
    shape(p, 0, 1, &mut nodes)?;
    let mut slots = 0;
    for q in qs {
        match op(q)? {
            ("least" | "greatest" | "size" | "possible" | "necessary", []) => slots += 1,
            ("above" | "below", [v]) => {
                fractions::term(v, 1, &mut nodes)?;
                slots += 1;
            }
            ("among", [vs]) => {
                let ("values", xs) = op(vs)? else {
                    bail!("expected projection values")
                };
                slots += xs.len();
                for x in xs {
                    fractions::term(x, 1, &mut nodes)?;
                }
            }
            _ => bail!("invalid projection query"),
        }
    }
    ensure!(slots <= 64, "at most 64 projection results");
    Ok((p, qs))
}

fn scalar(t: &V) -> Result<String> {
    Ok(format!("{}.eval", fractions::term(t, 1, &mut 0)?))
}

fn term(t: &V) -> Result<String> {
    let args = match op(t) {
        Ok(("axis", [])) => "none (some 1) (some 0)".to_owned(),
        Ok(("bound", [i])) => format!("(some {}) (some 0) (some 0)", int(i)?),
        Ok(("offset", [i, a, b])) => format!("(some {}) {} {}", int(i)?, scalar(a)?, scalar(b)?),
        Ok(("affine", [a, b])) => format!("none {} {}", scalar(a)?, scalar(b)?),
        _ => format!("none (some 0) {}", scalar(t)?),
    };
    Ok(format!("(IntProjection.term {args})"))
}

fn formula(p: &V) -> Result<String> {
    let (name, args) = op(p)?;
    let ns = "IntProjection.Formula";
    Ok(match (name, args) {
        ("not" | "exists" | "forall", [a]) => {
            let unary = match name {
                "not" => "neg",
                "exists" => "ex",
                _ => "univ",
            };
            format!("({}.map {ns}.{unary})", formula(a)?)
        }
        (_, [a, b]) => {
            let (left, right, body) = match name {
                "and" => (formula(a)?, formula(b)?, format!("{ns}.conj u v")),
                "or" => (formula(a)?, formula(b)?, format!("{ns}.disj u v")),
                "implies" => (formula(a)?, formula(b)?, format!("{ns}.disj (.neg u) v")),
                "eq" | "ne" | "le" | "ge" | "lt" | "gt" => {
                    (term(a)?, term(b)?, format!("{ns}.cmp .{name} u v"))
                }
                _ => bail!("invalid projection operator"),
            };
            format!("({left}.bind (fun u => {right}.map (fun v => {body})))")
        }
        _ => bail!("invalid projection formula"),
    })
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let (p, qs) = input(e)?;
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            (k @ ("least" | "greatest" | "size" | "possible" | "necessary"), []) => format!(".{k}"),
            (k @ ("above" | "below"), [v]) => format!("(.{k} {})", scalar(v)?),
            ("among", [vs]) => {
                let xs = op(vs)?.1;
                format!("(.among {})", moments::terms(xs, xs.len(), &mut 0)?)
            }
            _ => bail!("invalid projection query"),
        })
    }))?;
    Ok(format!(
        "(IntProjection.solve {} [{}])",
        formula(p)?,
        queries.join(", ")
    ))
}

// Re-read the validated syntax using direct rational operations and
// primitive Option combinators for the independent quantified predicate.
pub(crate) fn reading(e: &V) -> Result<String> {
    fn argument(t: &V) -> Result<String> {
        let f = reference::fraction;
        let s = match t[0].as_str() {
            Some("axis") => "none (some 1) (some 0)".to_owned(),
            Some("affine") => format!("none {} {}", f(&t[1])?, f(&t[2])?),
            Some("offset") => format!("(some {}) {} {}", int(&t[1])?, f(&t[2])?, f(&t[3])?),
            Some("bound") => format!("(some {}) (some 0) (some 0)", int(&t[1])?),
            _ => format!("none (some 0) {}", f(t)?),
        };
        Ok(format!("(IntProjection.term {s})"))
    }
    fn read(p: &V) -> Result<String> {
        let ns = "IntProjection.Formula";
        let k = string(&p[0])?;
        let (a, b) = (&p[1], &p[2]);
        let cons = match k {
            "exists" => "ex",
            "forall" => "univ",
            "not" => "neg",
            "and" => "conj x y",
            "or" => "disj x y",
            "implies" => "disj (.neg x) y",
            "eq" | "ne" | "le" | "ge" | "lt" | "gt" => {
                return Ok(format!(
                    "(Option.bind {} (fun x => Option.map ({ns}.cmp .{k} x) {}))",
                    argument(a)?,
                    argument(b)?
                ));
            }
            _ => bail!("invalid projection predicate"),
        };
        if b.is_null() {
            Ok(format!("(Option.map {ns}.{cons} {})", read(a)?))
        } else {
            Ok(format!(
                "(Option.bind {} (fun x => Option.map (fun y => {ns}.{cons}) {}))",
                read(a)?,
                read(b)?
            ))
        }
    }
    let (p, qs) = input(e)?;
    let mut specs = vec![];
    for q in qs {
        specs.push(match string(&q[0])? {
            "least" => ".least".into(),
            "greatest" => ".greatest".into(),
            "size" => ".size".into(),
            "possible" => ".possible".into(),
            "necessary" => ".necessary".into(),
            "above" => format!("(.above {})", reference::fraction(&q[1])?),
            "below" => format!("(.below {})", reference::fraction(&q[1])?),
            "among" => format!("(.among {})", reference::column(&q[1], "values")?),
            _ => bail!("invalid projection query"),
        });
    }
    Ok(format!(
        "(IntProjection.reading {} [{}])",
        read(p)?,
        specs.join(", ")
    ))
}

struct Term {
    var: usize,
    slope: Z,
    intercept: Fraction,
}

fn actual(t: &V, depth: usize) -> Result<Option<Term>> {
    let bound = |v| Ok::<_, anyhow::Error>(depth - index_of(v, depth)?);
    let zero = j!(0);
    let one = j!(1);
    let (var, a, b) = match op(t) {
        Ok(("axis", [])) => (0, &one, &zero),
        Ok(("bound", [i])) => (bound(i)?, &zero, &zero),
        Ok(("offset", [i, a, b])) => (bound(i)?, a, b),
        Ok(("affine", [a, b])) => (0, a, b),
        _ => (0, &zero, t),
    };
    let (Some(Fraction(slope, d)), Some(intercept)) = (fractions::eval(a)?, fractions::eval(b)?)
    else {
        return Ok(None);
    };
    Ok(d.is_one().then_some(Term {
        var,
        slope,
        intercept,
    }))
}

// v[i] - v[j] <= a*t + b. Index zero denotes the constant zero.
#[derive(Clone)]
pub(crate) struct Edge {
    i: usize,
    j: usize,
    a: Z,
    b: Z,
}

impl Edge {
    fn le(u: &Term, v: &Term) -> Self {
        let (Fraction(m, n), Fraction(r, s)) = (&u.intercept, &v.intercept);
        Self {
            i: u.var,
            j: v.var,
            a: &v.slope - &u.slope,
            b: (r * n - m * s).div_floor(&(s * n)),
        }
    }
    fn flip(self) -> Self {
        Self {
            i: self.j,
            j: self.i,
            a: -self.a,
            b: -self.b - 1,
        }
    }
}

type Dnf = Vec<Vec<Edge>>;

fn and(lhs: Dnf, rhs: Dnf) -> Dnf {
    let mut out = vec![];
    for a in lhs {
        for b in &rhs {
            let mut clause = a.clone();
            clause.extend_from_slice(b);
            out.push(clause);
        }
    }
    out
}

fn negate(d: Dnf) -> Dnf {
    d.into_iter().fold(vec![vec![]], |acc, clause| {
        and(acc, clause.into_iter().map(|e| vec![e.flip()]).collect())
    })
}

fn remove(d: Dnf, k: usize) -> Dnf {
    d.into_iter()
        .map(|clause| {
            let (mut into, mut out, mut keep) = (vec![], vec![], vec![]);
            for e in clause {
                match (e.i == k, e.j == k) {
                    (true, false) => out.push(e),
                    (false, true) => into.push(e),
                    _ => keep.push(e),
                }
            }
            for u in &into {
                for v in &out {
                    keep.push(Edge {
                        i: u.i,
                        j: v.j,
                        a: &u.a + &v.a,
                        b: &u.b + &v.b,
                    });
                }
            }
            keep
        })
        .collect()
}

pub(crate) fn reduce(p: &V, depth: usize) -> Result<Option<Dnf>> {
    let result = match op(p)? {
        (k @ ("and" | "or" | "implies"), [a, b]) => {
            let (Some(mut u), Some(v)) = (reduce(a, depth)?, reduce(b, depth)?) else {
                return Ok(None);
            };
            if k == "and" {
                and(u, v)
            } else {
                if k == "implies" {
                    u = negate(u);
                }
                u.extend(v);
                u
            }
        }
        ("not", [a]) => return Ok(reduce(a, depth)?.map(negate)),
        ("exists", [a]) => return Ok(reduce(a, depth + 1)?.map(|d| remove(d, depth + 1))),
        ("forall", [a]) => {
            return Ok(reduce(a, depth + 1)?.map(|d| negate(remove(negate(d), depth + 1))));
        }
        (cmp, [a, b]) => {
            let (Some(u), Some(v)) = (actual(a, depth)?, actual(b, depth)?) else {
                return Ok(None);
            };
            let (le, ge) = (Edge::le(&u, &v), Edge::le(&v, &u));
            match cmp {
                "le" => vec![vec![le]],
                "ge" => vec![vec![ge]],
                "gt" => vec![vec![le.flip()]],
                "lt" => vec![vec![ge.flip()]],
                "eq" => vec![vec![le, ge]],
                "ne" => vec![vec![le.flip()], vec![ge.flip()]],
                _ => bail!("invalid comparison"),
            }
        }
        _ => bail!("invalid predicate"),
    };
    Ok(Some(result))
}

// Merge touching and overlapping projections in increasing order.
pub(crate) fn intervals(d: Dnf) -> Vec<Interval> {
    let mut parts = vec![];
    for clause in d {
        let mut band = Interval::default();
        for e in clause {
            band.meet(Interval::cut(&-e.a, &e.b));
        }
        if !band.empty() {
            parts.push(band);
        }
    }
    parts.sort_by(|x, y| x.lo.cmp(&y.lo));
    let mut result: Vec<Interval> = vec![];
    for band in parts {
        if let Some(last) = result.last_mut() {
            let Some(top) = &last.hi else { break };
            if band.lo.as_ref().is_none_or(|z| z <= &(top + 1)) {
                if band.hi.as_ref().is_none_or(|z| z > top) {
                    last.hi = band.hi;
                }
                continue;
            }
        }
        result.push(band);
    }
    result
}

fn endpoint(xs: &[Interval], below: bool, q: Option<Z>) -> Option<Z> {
    let mut iter = xs.iter().filter_map(|x| {
        let mut b = x.clone();
        if below {
            b.meet(Interval {
                lo: None,
                hi: q.clone(),
            });
        } else {
            b.meet(Interval {
                lo: q.clone(),
                hi: None,
            });
        }
        (!b.empty()).then_some(b)
    });
    if below {
        iter.next_back()?.hi
    } else {
        iter.next()?.lo
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (p, qs) = input(e)?;
    let Some(d) = reduce(p, 0)? else {
        return Ok(vec![]);
    };
    let xs = intervals(d);
    let mut out = vec![];
    for q in qs {
        let z = match op(q)? {
            ("least", []) => endpoint(&xs, false, None),
            ("greatest", []) => endpoint(&xs, true, None),
            ("possible", []) => Some(Z::from(!xs.is_empty())),
            ("necessary", []) => Some(Z::from(matches!(
                &xs[..],
                [Interval { lo: None, hi: None }]
            ))),
            ("size", []) => xs.iter().try_fold(Z::zero(), |n, b| {
                Some(n + b.hi.as_ref()? - b.lo.as_ref()? + 1)
            }),
            ("above" | "below", [v]) => fractions::eval(v)?.and_then(|Fraction(a, b)| {
                let below = q[0] == "below";
                endpoint(
                    &xs,
                    below,
                    Some(if below {
                        a.div_floor(&b)
                    } else {
                        a.div_ceil(&b)
                    }),
                )
            }),
            ("among", [vs]) => {
                for v in op(vs)?.1 {
                    out.push(
                        fractions::eval(v)?
                            .filter(|r| r.1.is_one() && xs.iter().any(|b| b.contains(&r.0))),
                    );
                }
                continue;
            }
            _ => bail!("invalid query"),
        };
        out.push(z.map(|n| Fraction(n, Z::one())));
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
