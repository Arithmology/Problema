//! One rational unknown in ratios of affine quantities. Rust combines
//! solution sets by set algebra. Lean instead tests exceptional points.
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
    let s = format!("{}.space", formula(e)?);
    let xs = format!("{s}.exceptions.values");
    Ok((
        format!("{s}.outside = false ∧ {xs} ≠ [] ∧ {xs}.all (Fraction.upper {b}) = true"),
        format!("Ratio.Formula.criterion {} {b}", formula(e)?),
    ))
}

pub(crate) fn model(p: &V) -> Result<Model> {
    let q = string(&p["ask"])?;
    if q == "prove-le" {
        fields(p, &["where", "ask", "bound"])?;
    } else {
        fields(p, &["where", "ask"])?;
    }
    let mut defs = format!(
        "def expr := {}\ndef region := expr.space\n",
        formula(&p["where"])?
    );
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
    solve_tree(&e[1])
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
    let member = |w: &str| format!("by change expr.test {w} = true; decide +kernel");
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
            format!(
                "by\n  intro h\n  have bad : ¬ ({w} {sign} ([{terms}] : List Rat) ↔ expr.test {w} = true) := by decide +kernel\n  exact bad (h {w})"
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
