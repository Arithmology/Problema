//! Arithmetic certificates for large intervals, rays, quadratic roots and
//! translated two-dimensional simplices. Lean checks the original predicate.
use super::*;
use linear::{Interval, Key, bounds};
use systems::numeral;

pub(crate) struct Plan {
    pub rule: V,
    pub witness: Option<V>,
    pub answer: V,
    pub proof: String,
}

fn interval(p: &V, name: &str) -> Result<Option<Plan>> {
    if p["where"] != true || !has(&p["domains"][name], "range") {
        return Ok(None);
    }
    let r = &p["domains"][name]["range"];
    let (a, b) = (int(&r[0])?, int(&r[1])?);
    let len = &b - &a + 1;
    if len <= Z::from(limits::STATES) {
        return Ok(None);
    }
    Ok(Some(Plan {
        rule: j!(["arithmetic", "interval", r]),
        witness: Some(j!({(name):r[0]})),
        answer: value(len),
        proof: format!("Arithmetic.interval {} {}", numeral(&a)?, numeral(&b)?),
    }))
}

fn ray(e: &V, name: &str) -> Result<Option<Plan>> {
    let key = Key::Variable(name.to_owned());
    let ("or", xs) = op(e)? else { return Ok(None) };
    // Restrict the entire disjunction to the linear fragment before using omega.
    let clauses = collect(xs.iter().map(bounds))?;
    for clause in clauses {
        let mut i = Interval::default();
        for f in clause {
            let at = |k| f.get(k).cloned().unwrap_or_default();
            i.meet(Interval::cut(&at(&key), &-at(&Key::Constant)));
        }
        let Some(k) = i.first() else { continue };
        let method = if i.hi.is_none() {
            "ray"
        } else if i.lo.is_none() {
            "reverseRay"
        } else {
            continue;
        };
        return Ok(Some(Plan {
            rule: j!(["arithmetic", method, value(&k)]),
            witness: Some(j!({(name):value(&k)})),
            answer: j!("infinite"),
            proof: format!(
                "Evidence.{method} {} (by intro x h; simp [feasible] <;> omega)",
                numeral(&k)?
            ),
        }));
    }
    Ok(None)
}

fn triangle(e: &V, x: &str, y: &str) -> Result<Option<Plan>> {
    let mut a = Interval::default();
    let mut b = Interval::default();
    let mut sum = Interval::default();
    let Some(fs) = bounds(e).ok() else {
        return Ok(None);
    };
    for f in fs {
        let at = |k| f.get(&k).cloned().unwrap_or_default();
        let (u, v) = (
            at(Key::Variable(x.to_owned())),
            at(Key::Variable(y.to_owned())),
        );
        let c = -at(Key::Constant);
        if u.is_negative() && v.is_zero() {
            a.meet(Interval::cut(&u, &c));
        } else if v.is_negative() && u.is_zero() {
            b.meet(Interval::cut(&v, &c));
        } else if u.is_positive() && u == v {
            sum.meet(Interval::cut(&u, &c));
        } else {
            return Ok(None);
        }
    }
    let (Some(a), Some(b), Some(c)) = (a.lo, b.lo, sum.hi) else {
        return Ok(None);
    };
    let width = (&c - &a - &b + Z::one()).max(Z::zero());
    let abc = format!("{} {} {}", numeral(&a)?, numeral(&b)?, numeral(&c)?);
    Ok(Some(Plan {
        rule: j!(["arithmetic", "triangle", value(&a), value(&b), value(&c)]),
        witness: (!width.is_zero()).then(|| j!({(x):value(&a),(y):value(&b)})),
        answer: value(&width * (&width + 1) / 2),
        proof: format!(
            "by\n  have exactRule : feasible = Arithmetic.region {abc} := by\n    funext z; apply propext; simp [feasible,Arithmetic.region] <;> omega\n  rw [exactRule]; exact Arithmetic.triangle {abc}"
        ),
    }))
}

// Coefficients in ascending degree. Decline products above degree two,
// even if later terms could cancel them. Keep intermediate bit sizes bounded.
fn polynomial(e: &V) -> Option<[Z; 3]> {
    if e.is_number() {
        return Some([int(e).ok()?, Z::zero(), Z::zero()]);
    }
    let (op, args) = op(e).ok()?;
    if op == "var" {
        return Some([Z::zero(), Z::one(), Z::zero()]);
    }
    let (head, rest) = args.split_first()?;
    let mut f = polynomial(head)?;
    for v in rest {
        let g = polynomial(v)?;
        f = match op {
            "add" => std::array::from_fn(|i| &f[i] + &g[i]),
            "sub" => std::array::from_fn(|i| &f[i] - &g[i]),
            "mul" => {
                let mut h: [Z; 3] = Default::default();
                for (i, u) in f.iter().enumerate() {
                    for (j, v) in g.iter().enumerate() {
                        if !u.is_zero() && !v.is_zero() {
                            *h.get_mut(i + j)? += u * v;
                        }
                    }
                }
                h
            }
            _ => return None,
        };
        if f.iter().any(|a| a.bits() > 240) {
            return None;
        }
    }
    Some(f)
}

// At most two integral roots for a nonzero leading coefficient.
fn quadratic_roots(a: &Z, b: &Z, c: &Z) -> (Z, Z, Set<Z>) {
    let d: Z = b * b - 4 * a * c;
    let k = d.clone().max(Z::zero()).sqrt();
    let mut roots = Set::new();
    if &k * &k == d {
        for t in [-&k, k.clone()] {
            let (x, r) = (t - b).div_rem(&(a * 2));
            if r.is_zero() {
                roots.insert(x);
            }
        }
    }
    (d, k, roots)
}

// Endpoints suffice for the eight scalar questions because a genuine
// quadratic has no interior roots. An identity denotes the whole line.
pub(crate) fn endpoints(e: &V) -> Result<(Z, Interval)> {
    let (a, b, c) = (int(&e[1])?, int(&e[2])?, int(&e[3])?);
    if a.is_zero() {
        let mut line = Interval::cut(&b, &-&c);
        line.meet(Interval::cut(&-&b, &c));
        return Ok((b.abs(), line));
    }
    let (_, k, xs) = quadratic_roots(&a, &b, &c);
    Ok((
        k,
        Interval {
            lo: Some(xs.first().cloned().unwrap_or_else(Z::one)),
            hi: Some(xs.last().cloned().unwrap_or_default()),
        },
    ))
}

fn quadratic(e: &V, name: &str) -> Result<Option<Plan>> {
    let ("eq", [left, right]) = op(e)? else {
        return Ok(None);
    };
    let Some([c, b, a]) = polynomial(&j!(["sub", left, right])) else {
        return Ok(None);
    };
    if a.is_zero() {
        return Ok(None);
    }
    let (d, k, roots) = quadratic_roots(&a, &b, &c);
    let xs = collect(roots.iter().map(numeral))?.join(", ");
    let abc = format!("{} {} {}", numeral(&a)?, numeral(&b)?, numeral(&c)?);
    let proof = format!(
        "by
  let xs : List Int := [{xs}]
  have eqv (x : Int) : x ∈ xs ↔ feasible x := by
    have polynomial : feasible x ↔ {} * x * x + {} * x + {} = 0 := by
      simp only [feasible,decide_eq_true_eq] <;> grind
    rw [polynomial, Arithmetic.completeSquare {abc} x (by decide)]
    change x ∈ xs ↔ square {} _
    rw [square_replay {} {} (by decide)]
    simp [xs,roots] <;> omega
  exact Domain.count ⟨feasible,xs,eqv,by decide⟩ _ rfl",
        numeral(&a)?,
        numeral(&b)?,
        numeral(&c)?,
        numeral(&d)?,
        numeral(&d)?,
        numeral(&k)?
    );
    Ok(Some(Plan {
        rule: j!([
            "arithmetic",
            "quadratic",
            value(a),
            value(b),
            value(c),
            value(k),
            roots.iter().map(value).collect::<Vec<_>>()
        ]),
        witness: roots.first().map(|x| j!({(name):value(x)})),
        answer: j!(roots.len()),
        proof,
    }))
}

pub(crate) fn plan(p: &V, m: &model::Model) -> Result<Option<Plan>> {
    if p["ask"] != "count" {
        return Ok(None);
    }
    let vars = m.vars.keys().map(String::as_str).collect::<Vec<_>>();
    let e = &p["where"];
    match (m.kind, vars.as_slice()) {
        (model::Kind::Finite, [name]) => interval(p, name),
        (model::Kind::System, [x, y]) => triangle(e, x, y),
        (model::Kind::System, [x]) if e[0] == "or" => ray(e, x),
        (model::Kind::System, [x]) if e[0] == "eq" => quadratic(e, x),
        _ => Ok(None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn equation(a: i32, b: i32, c: i32) -> V {
        let x = j!(["var", "x"]);
        j!({"integers":["x"],"where":["eq",["add",["mul",a,x,x],["mul",b,x],c],0],"ask":"count"})
    }

    #[test]
    fn roots_against_exhaustion() -> Result<()> {
        for a in -3..=3 {
            for b in -5..=5 {
                for c in -5..=5 {
                    let p = equation(a, b, c);
                    let got = quadratic(&p["where"], "x")?;
                    if a == 0 {
                        assert!(got.is_none());
                        continue;
                    }
                    // Beyond 15 the leading term dominates 5|x|+5.
                    let roots = (-15..=15)
                        .filter(|x| a * x * x + b * x + c == 0)
                        .collect::<Vec<_>>();
                    assert_eq!(got.unwrap().rule[6], j!(roots), "{p}");
                }
            }
        }
        Ok(())
    }

    #[test]
    fn arithmetic_replay_and_rejection() -> Result<()> {
        let (x, y) = (j!(["var", "x"]), j!(["var", "y"]));
        let triangle = |limit| j!({"integers":["x","y"],"where":["and",["gt",x,-3],["ge",y,3],["le",["mul",2,["add",x,y]],limit]],"ask":"count"});
        let m = 10i128.pow(30);
        let interval = j!({"domains":{"x":{"range":[-m,m]}},"where":true,"ask":"count"});
        let cases = [
            (equation(1, 0, 2), j!(0)),
            (equation(-2, 4, 0), j!(2)),
            (equation(1, 4, 4), j!(1)),
            (equation(4, 0, -1), j!(0)),
            (equation(2, -3, 1), j!(1)),
            (equation(1, 0, -3), j!(0)),
            (triangle(21), j!(55)),
            (triangle(1), j!(0)),
            (interval.clone(), value(2 * m + 1)),
            (
                j!({"integers":["x"],"where":["or",["eq",x,1],["gt",x,3]],"ask":"count"}),
                j!("infinite"),
            ),
            (
                j!({"integers":["x"],"where":["or",["lt",x,-3],["eq",x,1]],"ask":"count"}),
                j!("infinite"),
            ),
        ];
        let pairs = collect(cases.iter().map(|(p, expected)| {
            let b = generate::propose(p)?;
            assert_eq!(b["answer"], *expected, "{p}");
            assert_eq!(b["validity"][0], "arithmetic");
            Ok((p.clone(), b))
        }))?;
        for r in verify::batch(pairs, Check::default())? {
            assert!(has(&r.certificate["provenance"]["axioms"], "counted"));
        }
        let mut bad = generate::propose(&interval)?;
        bad["answer"] = j!(2);
        let case = verify::prepare(&interval, bad.clone(), Judgment::Validity, 0)?;
        crate::tests::reject_lean(&case.code, &case.targets);
        bad["validity"][2] = j!([0, 1]);
        assert!(verify::prepare(&interval, bad, Judgment::Validity, 0).is_err());
        let mut filtered = interval;
        filtered["where"] = j!(["ge", x, 0]);
        assert!(generate::propose(&filtered).is_err());
        Ok(())
    }
}
