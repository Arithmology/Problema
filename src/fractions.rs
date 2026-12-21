//! Exact, partial rational arithmetic. The untrusted evaluator cancels gcds.
//! The compiled checker uses Lean's Rat and independently deduplicates values.
use super::*;
use model::{Kind, Model};
use std::cmp::Ordering;
use std::sync::{Arc, OnceLock};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Fraction(pub(crate) Z, pub(crate) Z);

impl Ord for Fraction {
    fn cmp(&self, rhs: &Self) -> Ordering {
        (&self.0 * &rhs.1).cmp(&(&rhs.0 * &self.1))
    }
}
impl PartialOrd for Fraction {
    fn partial_cmp(&self, rhs: &Self) -> Option<Ordering> {
        Some(self.cmp(rhs))
    }
}

impl Fraction {
    pub(crate) fn new(n: Z, d: Z) -> Option<Self> {
        if d.is_zero() {
            return None;
        }
        let g = n.gcd(&d) * d.signum();
        Some(Self(n / &g, d / g))
    }

    pub(crate) fn pair(&self) -> V {
        j!([value(&self.0), value(&self.1)])
    }

    pub(crate) fn read(row: &V) -> Result<Self> {
        let [n, d] = array(row)? else {
            bail!("expected a numerator and denominator")
        };
        let (n, d) = (int(n)?, int(d)?);
        ensure!(
            n.bits() <= 8192 && d.bits() <= 8192 && d.is_positive() && n.gcd(&d).is_one(),
            "expected a reduced fraction with positive denominator"
        );
        Ok(Self(n, d))
    }
}

pub(crate) fn witness(row: &V) -> Result<String> {
    let Fraction(n, d) = Fraction::read(row)?;
    Ok(format!("(Rat.mk' ({n} : Int) {d} (by decide) (by decide))"))
}

pub(crate) fn eval(e: &V) -> Result<Option<Fraction>> {
    if !e.is_array() {
        return Ok(Some(Fraction(int(e)?, Z::one())));
    }
    let (name, args) = op(e)?;
    if let ("when", [test, v]) = (name, args) {
        let (cmp, [a, b]) = op(test)? else {
            bail!("invalid comparison")
        };
        let (Some(x), Some(y)) = (eval(a)?, eval(b)?) else {
            return Ok(None);
        };
        let keep = match cmp {
            "eq" => x == y,
            "ne" => x != y,
            "lt" => x < y,
            "le" => x <= y,
            "gt" => x > y,
            "ge" => x >= y,
            _ => bail!("invalid comparison"),
        };
        return if keep { eval(v) } else { Ok(None) };
    }
    let Some(x) = eval(&e[1])? else {
        return Ok(None);
    };
    if name == "neg" {
        return Ok(Some(Fraction(-x.0, x.1)));
    }
    if name == "abs" {
        return Ok(Some(Fraction(x.0.abs(), x.1)));
    }
    let Some(y) = eval(&e[2])? else {
        return Ok(None);
    };
    Ok(match name {
        "add" => Fraction::new(&x.0 * &y.1 + &y.0 * &x.1, x.1 * y.1),
        "sub" => Fraction::new(&x.0 * &y.1 - &y.0 * &x.1, x.1 * y.1),
        "mul" => Fraction::new(x.0 * y.0, x.1 * y.1),
        "div" => Fraction::new(x.0 * y.1, x.1 * y.0),
        "min" => Some(x.min(y)),
        "max" => Some(x.max(y)),
        _ => bail!("invalid rational operator"),
    })
}

pub(crate) fn finite(e: &V) -> bool {
    fragments::find(e).is_some()
        || matches!(
            e[0].as_str(),
            Some("values" | "probabilities" | "moments" | "regression")
        )
}

pub(crate) fn values(e: &V) -> Result<Vec<Fraction>> {
    let raw = if let Some(f) = fragments::find(e) {
        (f.values)(e)?
    } else if e[0] == "probabilities" {
        probability::values(e)?
    } else if e[0] == "moments" {
        moments::values(e)?
    } else if e[0] == "regression" {
        regression::values(e)?
    } else {
        collect(op(e)?.1.iter().map(eval))?
    };
    Ok(distinct(raw))
}

fn distinct(raw: Vec<Option<Fraction>>) -> Vec<Fraction> {
    let mut seen = Set::new();
    let mut xs = Vec::new();
    for q in raw.into_iter().rev().flatten() {
        if seen.insert(q.clone()) {
            xs.push(q);
        }
    }
    xs.reverse();
    xs
}

pub(crate) fn term(e: &V, depth: usize, n: &mut usize) -> Result<String> {
    *n += 1;
    ensure!(depth <= 12 && *n <= 127, "rational expression too large");
    if !e.is_array() {
        integer(e)?;
        return Ok(format!("(Fraction.Term.int {})", number(e)?));
    }
    let mut child = |v| term(v, depth + 1, n);
    Ok(match op(e)? {
        (op @ ("neg" | "abs"), [a]) => format!("(Fraction.Term.{op} {})", child(a)?),
        (op @ ("add" | "sub" | "mul" | "div" | "min" | "max"), [a, b]) => {
            format!("(Fraction.Term.{op} {} {})", child(a)?, child(b)?)
        }
        ("when", [t, v]) => {
            let (cmp @ ("eq" | "ne" | "lt" | "le" | "gt" | "ge"), [a, b]) = op(t)? else {
                bail!("invalid rational guard")
            };
            format!(
                "(Fraction.Term.guard .{cmp} {} {} {})",
                child(a)?,
                child(b)?,
                child(v)?
            )
        }
        _ => bail!("invalid rational expression"),
    })
}

fn raw(e: &V) -> Result<String> {
    if let Some(f) = fragments::find(e) {
        return (f.raw)(e);
    }
    if e[0] == "probabilities" {
        return probability::raw(e);
    }
    if e[0] == "moments" {
        return moments::raw(e);
    }
    if e[0] == "regression" {
        return regression::raw(e);
    }
    let ("values", xs) = op(e)? else {
        bail!("expected rational values")
    };
    ensure!(xs.len() <= 64, "at most 64 candidate values");
    let mut n = 0;
    let ts = collect(xs.iter().map(|x| term(x, 1, &mut n)))?.join(", ");
    Ok(format!(
        "(([{ts}] : List Fraction.Term).map Fraction.Term.eval)"
    ))
}

pub(crate) fn bound(p: &V) -> Result<String> {
    Ok(format!("{}.eval", term(&p["bound"], 1, &mut 0)?))
}

pub(crate) fn criterion(e: &V, b: &str) -> Result<(String, String)> {
    let xs = raw(e)?;
    let ys = format!("(Fraction.domain {xs}).values");
    Ok((
        format!("{ys} ≠ [] ∧ {ys}.all (Fraction.upper {b}) = true"),
        format!("Fraction.criterion {xs} {b}"),
    ))
}

// A grid varies the question while keeping the same finite domain. Only
// successful preparation is shared, never a submission or a proof result.
pub(crate) struct Prepared {
    expression: V,
    symbolic: bool,
    raw: String,
    distribution: Option<estimation::Table>,
    values: OnceLock<Vec<Fraction>>,
}

impl Prepared {
    pub fn values(&self) -> Result<&[Fraction]> {
        if let Some(xs) = self.values.get() {
            return Ok(xs);
        }
        let xs = match &self.distribution {
            Some(table) => distinct(estimation::answers(&self.expression, table)?),
            None => values(&self.expression)?,
        };
        Ok(self.values.get_or_init(|| xs))
    }
}

pub(crate) fn model(p: &V, symbolic: bool, cached: &mut Option<Arc<Prepared>>) -> Result<Model> {
    let q = string(&p["ask"])?;
    if q == "prove-le" {
        fields(p, &["where", "ask", "bound"])?;
    } else {
        fields(p, &["where", "ask"])?;
    }
    let e = &p["where"];
    if cached
        .as_ref()
        .is_none_or(|prev| prev.symbolic != symbolic || prev.expression != *e)
    {
        let raw = raw(e)?;
        let distribution = if symbolic {
            None
        } else if e[0] == "estimation" {
            Some(estimation::table(&e[1], &mut 0)?)
        } else {
            if let Some(check) = fragments::find(e).and_then(|f| f.check_size) {
                check(e)?;
            }
            None
        };
        *cached = Some(Arc::new(Prepared {
            expression: e.clone(),
            symbolic,
            raw,
            distribution,
            values: OnceLock::new(),
        }));
    }
    let raw = &cached.as_ref().unwrap().raw;
    let mut defs = format!("def solutions := Fraction.domain {raw}\n");
    let (query, stmt) = match q {
        "one" | "unique" | "all" | "count" => {
            (format!(".{q}"), format!("(Ask.{q} solutions.holds)"))
        }
        "classify" => (
            ".classify".into(),
            "(Domain.classify solutions.holds)".into(),
        ),
        "min" | "max" => {
            defs += "def score := Fraction.rank solutions.values\n";
            let sign = if q == "min" { "" } else { "-" };
            defs += &format!("def cost (x : Rat) := {sign}score x\n");
            (
                format!("(.{q} score)"),
                "(Ask.optimize solutions.holds cost)".into(),
            )
        }
        "prove-le" => {
            defs += &format!("def claim := Fraction.upper {}\n", bound(p)?);
            (
                "(.prove (fun x => claim x = true))".into(),
                "(Ask.prove (∀ x, solutions.holds x → claim x = true))".into(),
            )
        }
        _ => bail!("unknown rational question"),
    };
    defs += &format!("def compiled := Meaning.mk (X := Rat) none solutions.holds {query}\n");
    Ok(Model {
        kind: Kind::Rational,
        rational: cached.clone(),
        defs,
        stmt,
        sets: None,
        vars: Map::new(),
        axes: vec![],
        volume: op(&p["where"])?.1.len().max(1),
    })
}
