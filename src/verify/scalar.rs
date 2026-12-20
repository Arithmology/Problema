use super::*;

fn endpoint(v: &V) -> Result<String> {
    if v.is_null() {
        Ok("none".into())
    } else {
        Ok(format!("some {}", number(v)?))
    }
}
fn bands(xs: &[V], spans: bool) -> Result<String> {
    ensure!(xs.len() <= 32, "too many intervals");
    let terms = collect(xs.iter().map(|x| {
        let pair = if spans {
            let ("span", pair) = op(x)? else {
                bail!("expected span")
            };
            pair
        } else {
            array(x)?
        };
        let [l, h] = pair else {
            bail!("invalid endpoints")
        };
        Ok(format!("⟨{}, {}⟩", endpoint(l)?, endpoint(h)?))
    }))?;
    Ok(format!("([{}] : List Band)", terms.join(", ")))
}
fn normal_form(e: &V) -> Result<V> {
    if unions::active(e) {
        Ok(unions::normal(&unions::runs(e)?))
    } else {
        Ok(generate::scalar_region(e)?.0)
    }
}
fn reduction(e: &V, normal: &V) -> Result<String> {
    if unions::active(e) {
        return Ok(format!(
            "Region.replay {} {} (by decide)",
            model::scalar(e)?,
            bands(array(normal)?, false)?
        ));
    }
    if e[0] == "power" {
        let [k, plus, minus] = array(normal)? else {
            bail!("invalid power certificate")
        };
        let k = small(k)?;
        ensure!(
            k >= 0
                && (k <= 1 || small(&e[1])?.abs() <= 100)
                && plus.is_boolean()
                && minus.is_boolean(),
            "invalid power certificate"
        );
        return Ok(format!(
            "Power.replay {} {k} {plus} {minus} (by decide) (by decide) (by decide)",
            model::power_args(e)?
        ));
    }
    if e[0] == "quadratic" {
        let args = model::quadratic_args(e)?;
        let k = number(normal)?;
        return Ok(format!(
            "Quadratic.replay {args} {k} (square_replay (Quadratic.disc {args}) {k} (by decide))"
        ));
    }
    if e[0] == "square" {
        return Ok(format!(
            "square_replay {} {} (by decide)",
            number(&e[1])?,
            number(normal)?
        ));
    }
    let [l, h] = array(normal)? else {
        bail!("invalid band")
    };
    Ok(format!(
        "Expr.replay {} ⟨{}, {}⟩ (by decide)",
        model::scalar(e)?,
        endpoint(l)?,
        endpoint(h)?
    ))
}
fn derive(r: &str, steps: &str, change: &str) -> String {
    let simp = if r.starts_with("Region") {
        if r.contains("([] : List Band)") {
            "Region.inside"
        } else {
            "Region.inside, Band.has"
        }
    } else if r.starts_with("Expr") {
        "Band.has"
    } else if r.starts_with("Power") {
        "Power.reduced"
    } else if r.starts_with("Quadratic") {
        "Quadratic.reduced"
    } else {
        "roots"
    };
    let proof = steps.replace('\n', "\n  ");
    format!(
        "by\n  {change}rw [{r}]\n  {proof}\n  all_goals (try simp [{simp}] at *)\n  all_goals omega"
    )
}
pub(crate) fn power_replay(e: &V) -> Result<String> {
    reduction(e, &generate::scalar_region(e)?.0)
}
pub(super) fn power_member(e: &V, w: &str) -> Result<String> {
    Ok(derive(
        &power_replay(e)?,
        "",
        &format!("change power {} {w}\n  ", model::power_args(e)?),
    ))
}
pub(super) fn empty(e: &V) -> Result<String> {
    Ok(derive(
        &reduction(e, &normal_form(e)?)?,
        "rintro ⟨x, hx⟩",
        &format!("change ¬ ∃ x, {} x\n  ", model::predicate(e)?),
    ))
}
fn answer(q: &str, a: &V) -> Result<String> {
    Ok(match q {
        "one" | "unique" | "min" | "max" => number(a)?,
        "all" => match op(a)? {
            ("union", xs) => format!("(Region.inside {})", bands(xs, true)?),
            ("span", [l, h]) => {
                let lo = if l.is_null() {
                    "True".into()
                } else {
                    format!("{} ≤ _x", number(l)?)
                };
                let hi = if h.is_null() {
                    "True".into()
                } else {
                    format!("_x ≤ {}", number(h)?)
                };
                format!("(fun _x : Int => {lo} ∧ {hi})")
            }
            ("set", xs) if xs.len() <= 32 => {
                let mut terms = collect(xs.iter().map(|x| Ok(format!("_x = {}", number(x)?))))?;
                terms.push("False".into());
                format!("(fun _x : Int => {})", terms.join(" ∨ "))
            }
            _ => bail!("invalid set answer"),
        },
        "count" if a != "infinite" => {
            let n = int(a)?;
            ensure!(
                n >= Z::zero() && n <= Z::from(128 * 10i128.pow(30) + 1),
                "invalid count"
            );
            format!("(some {n} : Option Nat)")
        }
        _ => common_answer(q, a)?,
    })
}
pub(super) fn proofs(p: &V, b: &V, only: Judgment) -> Result<Proofs> {
    let q = string(&p["ask"])?;
    let r = reduction(&p["where"], &b["normal"])?;
    let mut proofs = Proofs::default();
    if let Some(reason) = b.get("refutation") {
        let steps = match (q, op(reason)?) {
            ("one", ("empty", [])) => "rintro ⟨x,hx⟩".into(),
            ("min" | "max" | "unique", ("empty", [])) => "rintro ⟨x,hx,_⟩".into(),
            ("unique", ("two", [x, y])) => {
                format!("apply Evidence.two {} {}", number(x)?, number(y)?)
            }
            ("min" | "max", ("improve", [a])) => {
                let (op, sign) = if q == "min" {
                    ("min", "-")
                } else {
                    ("max", "+")
                };
                format!(
                    "apply Evidence.no_optimum\nintro x hx\nrefine ⟨{op} {} (x {sign} 1), ?_⟩",
                    number(a)?
                )
            }
            ("min" | "max", ("improve", [])) => format!(
                "apply Evidence.no_optimum\nintro x hx\nrefine ⟨x {} 1, ?_⟩",
                if q == "min" { "-" } else { "+" }
            ),
            ("prove-le", ("counterexample", [x])) => {
                format!("intro h\nhave bad := h {}", number(x)?)
            }
            _ => bail!("invalid refutation rule"),
        };
        proofs.coherence = derive(&r, &steps, "");
        return Ok(proofs);
    }
    if only != Validity {
        let steps = match (q, op(&b["coherence"])?) {
            ("classify" | "count" | "all", ("total", [])) => String::new(),
            ("one", ("exists", [x])) => format!("refine ⟨{}, ?_⟩", number(x)?),
            ("unique", ("unique", [x])) | ("min" | "max", ("optimum", [x])) => {
                format!("refine ⟨{}, ?_, fun y hy => ?_⟩", number(x)?)
            }
            ("prove-le", ("upper", [])) => "intro x hx".into(),
            _ => bail!("invalid coherence rule"),
        };
        proofs.coherence = if steps.is_empty() {
            "by\n  exact True.intro".into()
        } else {
            derive(&r, &steps, "")
        };
    }
    if only == Coherence {
        return Ok(proofs);
    }
    let a = &b["answer"];
    proofs.answer = answer(q, a)?;
    let steps = if let Some(x) = b.get("counterexample") {
        ensure!(q == "all", "only set comparisons take a counterexample");
        format!("intro h\nhave bad := h {}", number(x)?)
    } else {
        match (q, op(&b["validity"])?) {
            ("one" | "unique", ("member", [])) => format!("dsimp only [Ask.{q}]"),
            ("all", ("extensional", [])) => "intro x".into(),
            ("min" | "max", ("optimal", [])) => "refine ⟨?_, fun y hy => ?_⟩".into(),
            ("prove-le", ("upper", [])) => "intro x hx".into(),
            ("classify", ("empty", [])) if a == "empty" => "rintro ⟨x,hx⟩".into(),
            ("classify", ("unique", [x])) if a == "singleton" => {
                format!("refine ⟨{}, ?_, fun y hy => ?_⟩", number(x)?)
            }
            ("classify", ("bounded", [x, y])) if a == "boundedMany" => {
                let (l, h) = (number(x)?, number(y)?);
                format!("refine ⟨⟨{l}, {h}, ?_⟩, ⟨{l}, {h}, fun z hz => ?_⟩⟩")
            }
            ("classify", ("escape", [x, d])) if a == "unbounded" => {
                unbounded(x, d, "escape", "reverseEscape")?
            }
            ("count", ("segments", [])) if unions::active(&p["where"]) => {
                let t = model::scalar(&p["where"])?;
                let xs = bands(array(&b["normal"])?, false)?;
                proofs.validity = format!(
                    "by\n  rw [{r}]\n  exact Region.counted {xs} (Region.ordered_replay {t} {xs} (by decide)) {} (by decide)",
                    proofs.answer
                );
                return Ok(proofs);
            }
            ("count", ("ray", [x, d])) if a == "infinite" => unbounded(x, d, "ray", "reverseRay")?,
            ("count", ("enumerate", [x])) if a.is_number() => format!(
                "apply Evidence.enumerate {} {}\nintro y",
                number(x)?,
                int(a)?
            ),
            ("count", ("pair", [x, y])) if a == 2 => format!(
                "apply Evidence.pair {} {} (by decide)\nintro z",
                number(x)?,
                number(y)?
            ),
            _ => bail!("invalid validity rule"),
        }
    };
    proofs.validity = derive(&r, &steps, "");
    Ok(proofs)
}
fn unbounded(x: &V, d: &V, fwd: &str, rev: &str) -> Result<String> {
    let lemma = match d.as_i64() {
        Some(1) => fwd,
        Some(-1) => rev,
        _ => bail!("invalid direction"),
    };
    Ok(format!("apply Evidence.{lemma} {}\nintro y hy", number(x)?))
}
