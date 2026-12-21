use super::*;

fn equal(a: usize, b: usize) -> String {
    format!("({a}-{b})^2")
}
fn bit(s: String) -> String {
    format!("(x-{s})")
}
fn member(i: usize, s: &[usize]) -> String {
    nonzero(&sum(s.iter().map(|&v| zero(&format!("{v}-{i}"))).collect()))
}
pub(super) fn groups(args: &[V]) -> Result<Vec<String>> {
    use crate::finitegroups::{identity, labels, table};
    let g = table(&args[0])?;
    let n = g.len();
    let unit = identity(&g);
    let id = |i: usize| {
        zero(&sum((0..n)
            .map(|a| format!("{}+{}", equal(g[i][a], a), equal(g[a][i], a)))
            .collect()))
    };
    let mut out = vec![];
    for q in &args[1..] {
        let tag = string(&q[0])?;
        if tag == "isgroup" {
            let mut tests = vec![format!("(1-({}))^2", sum((0..n).map(id).collect()))];
            for i in 0..n {
                for j in 0..n {
                    for k in 0..n {
                        tests.push(equal(g[g[i][j]][k], g[i][g[j][k]]))
                    }
                    for k in 0..j {
                        tests.push(zero(&format!("{}-{}", g[i][j], g[i][k])));
                        tests.push(zero(&format!("{}-{}", g[j][i], g[k][i])));
                    }
                }
            }
            out.push(bit(zero(&sum(tests))));
            continue;
        }
        let Some(e) = unit else { continue };
        match tag {
            "identity" => {
                for i in 0..n {
                    out.push(format!("((x-{i})^2+1-{})", id(i)))
                }
            }
            "abelian" | "center" => {
                let mut tests = vec![];
                for i in 0..n {
                    let err = sum((0..n).map(|j| equal(g[i][j], g[j][i])).collect());
                    if tag == "center" {
                        out.push(format!("((x-{i})^2+{err})"))
                    } else {
                        tests.push(err)
                    }
                }
                if tag == "abelian" {
                    out.push(bit(zero(&sum(tests))))
                }
            }
            "subgroup" | "generated" | "generatedsize" => {
                let Some(mut s) = labels(op(&q[1])?.1, n)? else {
                    continue;
                };
                if tag == "subgroup" {
                    let mut tests = vec![format!("(1-{})", member(e, &s))];
                    for &a in &s {
                        for &b in &s {
                            tests.push(format!("(1-{})", member(g[a][b], &s)))
                        }
                    }
                    out.push(bit(zero(&sum(tests))));
                } else {
                    // A shortest word in the generators visits at most n
                    // distinct vertices. Split it in the middle.
                    s.push(e);
                    let reachable = |steps: usize| {
                        let mut row = Set::from([e]);
                        for _ in 0..steps {
                            let mut next = Set::new();
                            for &i in &row {
                                for &j in &s {
                                    next.insert(g[i][j]);
                                }
                            }
                            row = next;
                        }
                        row
                    };
                    let (left, right) = (reachable(n / 2), reachable((n - 1) / 2));
                    let mut products = vec![];
                    for &a in &left {
                        for &b in &right {
                            products.push(g[a][b]);
                        }
                    }
                    if tag == "generatedsize" {
                        out.push(bit(format!(
                            "({})",
                            sum((0..n).map(|i| member(i, &products)).collect())
                        )))
                    } else {
                        for i in 0..n {
                            out.push(format!("((x-{i})^2+1-{})", member(i, &products)))
                        }
                    }
                }
            }
            _ => {
                let t = table(&q[1])?;
                let Some(u) = identity(&t) else { continue };
                let Some(f) = labels(op(&q[2])?.1, t.len())? else {
                    continue;
                };
                let mut tests = vec![equal(f[e], u)];
                for i in 0..n {
                    for j in 0..n {
                        tests.push(equal(f[g[i][j]], t[f[i]][f[j]]))
                    }
                }
                let err = sum(tests);
                if tag == "homomorphism" {
                    out.push(bit(zero(&err)))
                } else {
                    for (i, &v) in f.iter().enumerate() {
                        if tag == "kernel" {
                            out.push(format!("((x-{i})^2+{}+{err})", equal(v, u)))
                        } else {
                            out.push(format!("((x-{v})^2+{err})"))
                        }
                    }
                }
            }
        }
    }
    Ok(out)
}

fn axioms(
    n: usize,
    z: usize,
    u: usize,
    add: impl Fn(usize, usize) -> usize,
    mul: impl Fn(usize, usize) -> usize,
    field: bool,
) -> String {
    let mut tests = vec![];
    for a in 0..n {
        tests.extend([
            equal(add(a, z), a),
            equal(mul(a, u), a),
            equal(mul(u, a), a),
        ]);
        tests.push(format!(
            "(1-{})",
            member(z, &(0..n).map(|b| add(a, b)).collect::<Vec<_>>())
        ));
        if field && a != z {
            tests.push(format!(
                "(1-{})",
                member(u, &(0..n).map(|b| mul(a, b)).collect::<Vec<_>>())
            ))
        }
        for b in 0..n {
            tests.push(equal(add(a, b), add(b, a)));
            if field {
                tests.push(equal(mul(a, b), mul(b, a)))
            }
            for c in 0..n {
                tests.extend([
                    equal(add(add(a, b), c), add(a, add(b, c))),
                    equal(mul(mul(a, b), c), mul(a, mul(b, c))),
                    equal(mul(a, add(b, c)), add(mul(a, b), mul(a, c))),
                ]);
                if !field {
                    tests.push(equal(mul(add(a, b), c), add(mul(a, c), mul(b, c))))
                }
            }
        }
    }
    zero(&sum(tests))
}

pub(super) fn rings(e: &V) -> Result<Vec<String>> {
    let (r, qs) = crate::rings::data(e)?;
    let n = r.add.len();
    let ideal = (0..n).filter(|&i| r.ideal[i]).collect::<Vec<_>>();
    let reps = (0..n)
        .map(|i| ideal.iter().map(|&j| r.add[i][j]).fold(i, usize::min))
        .collect::<Vec<_>>();
    let mut out = vec![];
    for q in qs {
        let tag = string(&q[0])?;
        if matches!(tag, "isring" | "ideal") {
            let ring = axioms(
                n,
                r.zero,
                r.one,
                |a, b| r.add[a][b],
                |a, b| r.mul[a][b],
                false,
            );
            if tag == "isring" {
                out.push(bit(ring));
                continue;
            }
            let mut tests = vec![ring, member(r.zero, &ideal)];
            for &a in &ideal {
                for b in 0..n {
                    if r.ideal[b] {
                        tests.push(member(r.add[a][b], &ideal))
                    }
                    tests.extend([member(r.mul[a][b], &ideal), member(r.mul[b][a], &ideal)]);
                }
            }
            out.push(bit(format!("({})", tests.join("*"))));
            continue;
        }
        if !r.ring() || !r.two_sided() {
            continue;
        }
        if tag == "order" {
            out.push(bit(format!(
                "({})",
                sum((0..n).map(|i| zero(&format!("{i}-{}", reps[i]))).collect())
            )));
            continue;
        }
        for i in 0..n {
            let test = match tag {
                "coset" => {
                    let Some(v) = r.label(&q[1])? else { continue };
                    equal(reps[i], reps[v])
                }
                "units" => {
                    let choices = sum((0..n)
                        .map(|j| {
                            zero(&format!(
                                "{}+{}",
                                equal(reps[r.mul[i][j]], reps[r.one]),
                                equal(reps[r.mul[j][i]], reps[r.one])
                            ))
                        })
                        .collect());
                    format!("{}+{}", equal(i, reps[i]), zero(&choices))
                }
                _ => {
                    let (Some(a), Some(b)) = (r.eval(&q[1], i, 1)?, r.eval(&q[2], i, 1)?) else {
                        continue;
                    };
                    format!("{}+{}", equal(i, reps[i]), equal(reps[a], reps[b]))
                }
            };
            out.push(format!("((x-{i})^2+{test})"));
        }
    }
    Ok(out)
}

pub(super) fn fields(args: &[V]) -> Result<Vec<String>> {
    use crate::extensions::{Table, labels, mapping};
    let f = Table::parse(&args[0])?;
    let n = f.n;
    let valid = |f: &Table| axioms(f.n, 0, 1, |a, b| f.add(a, b), |a, b| f.mul(a, b), true);
    let mut out = vec![];
    for q in &args[1..] {
        let tag = string(&q[0])?;
        if tag == "isfield" {
            out.push(bit(valid(&f)));
            continue;
        }
        if !f.valid() {
            if tag != "value" {
                out.push(bit(valid(&f)))
            }
            continue;
        }
        match tag {
            "subfield" => {
                let s = labels(&q[1], "points", n, 8)?;
                let mut tests = vec![member(0, &s), member(1, &s)];
                for &a in &s {
                    for &b in &s {
                        tests.extend([member(f.add(a, b), &s), member(f.mul(a, b), &s)]);
                    }
                }
                out.push(bit(format!("({})", tests.join("*"))))
            }
            "embedding" => {
                let g = Table::parse(&q[1])?;
                let u = mapping(&q[2], g.n, n)?;
                let mut tests = vec![equal(u[0], 0), equal(u[1], 1)];
                for a in 0..g.n {
                    for b in 0..g.n {
                        if a != b {
                            tests.push(zero(&format!("{}-{}", u[a], u[b])))
                        }
                        tests.extend([
                            equal(u[g.add(a, b)], f.add(u[a], u[b])),
                            equal(u[g.mul(a, b)], f.mul(u[a], u[b])),
                        ]);
                    }
                }
                out.push(bit(format!("({}*{})", valid(&g), zero(&sum(tests)))))
            }
            _ => match op(&q[1]) {
                Ok((op @ ("fadd" | "fsub" | "fmul" | "fdiv"), [a, b])) => {
                    let (Some(a), Some(b)) = (f.eval(a, 2)?, f.eval(b, 2)?) else {
                        continue;
                    };
                    if op == "fdiv" && b == 0 {
                        continue;
                    }
                    for i in 0..n {
                        let test = match op {
                            "fadd" => equal(f.add(a, b), i),
                            "fsub" => equal(f.add(i, b), a),
                            "fmul" => equal(f.mul(a, b), i),
                            _ => equal(f.mul(i, b), a),
                        };
                        out.push(format!("((x-{i})^2+{test})"))
                    }
                }
                _ => {
                    if let Some(v) = f.eval(&q[1], 1)? {
                        out.push(format!("(x-{v})"))
                    }
                }
            },
        }
    }
    Ok(out)
}

struct World {
    n: usize,
    tables: Vec<Vec<String>>,
}
impl World {
    fn formula(&self, p: &V, env: &mut Vec<usize>) -> Result<String> {
        if let Some(b) = p.as_bool() {
            return Ok(usize::from(b).to_string());
        }
        let at = |x: &V| -> Result<usize> {
            if let Ok(("bound", [i])) = op(x) {
                Ok(env[env.len() - 1 - fixed(i)?])
            } else {
                fixed(x)
            }
        };
        Ok(match op(p)? {
            ("atom", [r, xs @ ..]) => {
                let mut i = 0;
                for x in xs {
                    i = i * self.n + at(x)?
                }
                self.tables[fixed(r)?][i].clone()
            }
            ("eq", [x, y]) => zero(&format!("{}-{}", at(x)?, at(y)?)),
            ("not", [x]) => format!("(1-{})", self.formula(x, env)?),
            (tag, [a, b]) => {
                let (x, y) = (self.formula(a, env)?, self.formula(b, env)?);
                match tag {
                    "and" => format!("({x}*{y})"),
                    "or" => format!("max({x},{y})"),
                    "implies" => format!("max(1-{x},{y})"),
                    _ => zero(&format!("({x})-({y})")),
                }
            }
            (tag, [x]) => {
                let mut terms = vec![];
                for i in 0..self.n {
                    env.push(i);
                    terms.push(self.formula(x, env)?);
                    env.pop();
                }
                if tag == "forall" {
                    zero(&format!("{}-({})", self.n, sum(terms)))
                } else {
                    nonzero(&sum(terms))
                }
            }
            _ => bail!("invalid logical formula"),
        })
    }
}

pub(super) fn theories(e: &V) -> Result<Vec<String>> {
    use crate::quantified::{Problem, hole};
    let p = Problem::new(e)?;
    let mut models = vec![];
    for code in 0..p.worlds {
        let mut world = World {
            n: p.n,
            tables: vec![],
        };
        let mut weight = p.worlds;
        for (_, cells) in &p.tables {
            let mut row = vec![];
            for v in *cells {
                if hole(v) {
                    weight /= 2;
                    row.push(((code / weight) % 2).to_string());
                } else {
                    let Some(x) = fractions::eval(v)? else {
                        return Ok(vec![]);
                    };
                    row.push(compare("gt", &lit(&x.0), "0"));
                }
            }
            world.tables.push(row);
        }
        let premises = collect(p.theory.iter().map(|t| world.formula(t, &mut vec![])))?;
        models.push((
            world,
            if premises.is_empty() {
                "1".into()
            } else {
                premises.join("*")
            },
        ));
    }
    let mut out = vec![];
    for q in p.queries {
        let tag = string(&q[0])?;
        let witness = matches!(tag, "witnesses" | "forced");
        let universal = matches!(tag, "entails" | "forced");
        for i in 0..if witness { p.n } else { 1 } {
            let mut terms = vec![];
            for (code, (w, condition)) in models.iter().enumerate() {
                let test = w.formula(&q[1], &mut if witness { vec![i] } else { vec![] })?;
                if tag == "models" {
                    out.push(format!("((x-{code})^2+1-{condition}*{test})"));
                    continue;
                }
                terms.push(if universal {
                    format!("{condition}*(1-{test})")
                } else {
                    format!("{condition}*{test}")
                })
            }
            if tag == "models" {
                continue;
            }
            let total = sum(terms);
            let v = if universal {
                zero(&total)
            } else if tag == "number" {
                format!("({total})")
            } else {
                nonzero(&total)
            };
            out.push(if witness {
                format!("((x-{i})^2+1-{v})")
            } else {
                bit(v)
            })
        }
    }
    Ok(out)
}
