use super::*;
use linear::{Form, Key, Line};
use model::Model;

pub(crate) const OPTIONS: &str =
    "set_option maxHeartbeats 1500000\nset_option linter.unusedSimpArgs false\n";
pub(crate) fn numeral(n: &Z) -> Result<String> {
    ensure!(n.bits() <= 512, "reduction integer too large");
    Ok(format!("({n} : Int)"))
}

fn linear(f: &Form) -> Result<String> {
    if f.is_empty() {
        return Ok("(0 : Int)".into());
    }
    let mut terms = vec![];
    for (key, n) in f {
        let c = numeral(n)?;
        terms.push(match key {
            Key::Constant => c,
            Key::Parameter(i) => format!("{c} * _p{i}"),
            Key::Quotient(i) => format!("{c} * quot{i}"),
            _ => bail!("unbound variable in reduced form"),
        });
    }
    Ok(format!("({})", terms.join(" + ")))
}
fn mapping(origin: &Map<String, String>, step: &Map<String, Z>) -> Result<String> {
    Ok(point(collect(origin.iter().map(|(x, a)| {
        Ok(format!("({a} + {} * _k)", numeral(&step[x])?))
    }))?))
}
fn fold(xs: Vec<String>, op: &str) -> String {
    xs.into_iter()
        .rev()
        .reduce(|b, a| format!("({op} {a} {b})"))
        .unwrap_or_else(|| "Expr.free".into())
}
pub(crate) fn reduce(p: &V, m: &mut Model) -> Result<Line> {
    let line = Line::eliminate(p)?;
    let mut defs = format!("{OPTIONS}{}", m.defs);
    let mut simp="region, Expr.holds, feasible, make, indexOf, Bool.and_eq_true, decide_eq_true_eq, true_iff, iff_true, Bool.false_eq_true, true_and, and_true, false_and, and_false, iff_false, false_iff, eq_self".to_owned();
    for (i, (f, d)) in line.quotients.iter().enumerate() {
        defs += &format!("def quot{i} := {} / {}\n", linear(f)?, numeral(d)?);
        simp += &format!(", quot{i}");
    }
    let origin: Map<_, _> = line
        .origin
        .iter()
        .map(|(x, f)| Ok((x.clone(), linear(f)?)))
        .collect::<Result<_>>()?;
    let cuts = collect(
        line.cuts
            .iter()
            .map(|(a, b)| Ok(format!("(Expr.le {} {})", numeral(a)?, linear(b)?))),
    )?;
    let region = fold(cuts, "Expr.meet");
    let row = m.row();
    let make = mapping(&origin, &line.step)?;
    let mut inverse = "0".to_string();
    if let Some((x, n)) = line
        .step
        .iter()
        .filter(|(_, v)| !v.is_zero())
        .min_by_key(|(_, v)| v.abs())
    {
        let (mut a, mut b) = (&m.vars[x].1, &origin[x]);
        if n.is_negative() {
            std::mem::swap(&mut a, &mut b);
        }
        inverse = format!("({a} - {b}) / {}", numeral(&n.abs())?);
    }
    defs+=&format!("def region := {region}
def make (_k : Int) : {row} := {make}
def indexOf (_row : {row}) : Int := {inverse}
def changeOfVars : Reduction region.holds feasible := ⟨make, indexOf, (by intro k; simp only [feasible, Bool.and_eq_true, decide_eq_true_eq] <;> simp only [{simp}] <;> omega), (by intro r h; (repeat' apply Prod.ext); all_goals simp only [{simp}] at * <;> omega)⟩
");
    m.defs = defs;
    Ok(line)
}

pub(crate) fn decision(p: &V, m: &mut Model) -> Result<String> {
    let line = reduce(p, m)?;
    let body = match string(&p["ask"])? {
        "min" | "max" => {
            let (mut slope, _) = line.restrict(&linear::affine(&p["cost"])?)?;
            if p["ask"] == "max" {
                slope = -slope;
            }
            let (f, method) = if slope.is_positive() {
                ("id", "region.minimum")
            } else if slope.is_negative() {
                ("(fun x => -x)", "region.maximum")
            } else {
                ("(fun _ => 0)", "region.choose.constant")
            };
            format!(
                "changeOfVars.optimum cost {f} (by intro x y; change cost (make x) ≤ cost (make y) ↔ _; simp only [cost, objective, make, id] <;> omega) {method}"
            )
        }
        "prove" => {
            let mut cuts = collect(
                linear::bounds(&p["claim"])?
                    .iter()
                    .map(|f| line.restrict(f)),
            )?;
            if cuts.is_empty() {
                cuts.push((Z::zero(), Form::new()));
            }
            let checks = collect(cuts.iter().map(|(a, b)| {
                Ok(format!(
                    "(region.checkBound {} {})",
                    numeral(a)?,
                    linear(b)?
                ))
            }))?;
            format!(
                "Expr.universal changeOfVars claim {} (by intro k; change _ ↔ claim (make k); simp [claim] <;> (try simp only [make]) <;> omega)",
                fold(checks, "Expr.checkBoth")
            )
        }
        "one" => "changeOfVars.one region.choose".into(),
        "unique" => "changeOfVars.unique region.single".into(),
        "count" => "changeOfVars.count region.count".into(),
        "classify" => "(changeOfVars.count region.count).shape".into(),
        "all" => "changeOfVars.all".into(),
        _ => bail!("invalid system question"),
    };
    Ok(format!("({body})"))
}
pub(crate) fn image(m: &Model, a: &V) -> Result<(String, String)> {
    fields(a, &["origin", "step", "lower", "upper"])?;
    let names = m.vars.keys().map(String::as_str).collect::<Vec<_>>();
    fields(&a["origin"], &names)?;
    fields(&a["step"], &names)?;
    let mut origin = Map::new();
    let mut step = Map::new();
    for x in names {
        origin.insert(x.to_owned(), numeral(&int(&a["origin"][x])?)?);
        step.insert(x.to_owned(), int(&a["step"][x])?);
    }
    let endpoint = |n: &V| -> Result<String> {
        if n.is_null() {
            Ok("none".into())
        } else {
            Ok(format!("some {}", numeral(&int(n)?)?))
        }
    };
    let band = format!(
        "(⟨{}, {}⟩ : Band)",
        endpoint(&a["lower"])?,
        endpoint(&a["upper"])?
    );
    let f = format!("(fun _k : Int => {})", mapping(&origin, &step)?);
    Ok((
        format!("(Reduction.image {band}.has {f})"),
        format!("Expr.image_band changeOfVars {band} {f} rfl rfl"),
    ))
}
