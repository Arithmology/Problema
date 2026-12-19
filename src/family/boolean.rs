//! Extend a Boolean model by definitions. Prepending instead of appending
//! keeps the old bit indices stable. Projection is the inverse on solutions.
use super::*;

pub(super) struct Recipe {
    pub problem: V,
    links: Vec<String>,
}

fn predicate(e: &V, vars: &[V]) -> Result<String> {
    Ok(format!(
        "(fun _row : Logic.Bits {} => let _env := Logic.fill {} _row Logic.blank; {})",
        vars.len(),
        vars.len(),
        reference::proposition(e, vars)?
    ))
}

// Encode a finite product without introducing invalid bit patterns.
// The order within each pair determines which value is selected by true.
fn translate(e: &V, domains: &V) -> Result<V> {
    if e.is_boolean() {
        return Ok(e.clone());
    }
    let (name, args) = op(e)?;
    match (name, args) {
        ("var", [x]) => {
            let pair = &domains[string(x)?];
            Ok(if pair[1] == true {
                e.clone()
            } else {
                j!(["not", e])
            })
        }
        ("eq" | "ne", [v, literal]) if v[0] == "var" => {
            let pair = &domains[string(&v[1])?];
            ensure!(
                literal == &pair[0] || literal == &pair[1],
                "expected a value from the declared pair"
            );
            Ok(if (name == "eq") == (*literal == pair[1]) {
                v.clone()
            } else {
                j!(["not", v])
            })
        }
        ("le" | "ge" | "lt" | "gt", _) => Ok(e.clone()),
        ("and" | "or" | "implies" | "not" | "if", _) => {
            let mut out = vec![j!(name)];
            for x in args {
                out.push(translate(x, domains)?);
            }
            Ok(V::Array(out))
        }
        _ => bail!("unsupported two-choice test"),
    }
}

fn encode(p: &V, binding: &Map<String, V>) -> Result<(V, String)> {
    let domains = &p["domains"];
    let keys = sorted(domains)?;
    ensure!(!keys.is_empty(), "expected at least one pair");
    let mut codec = String::new();
    for &k in keys.iter().rev() {
        let [a, b] = array(&domains[k])? else {
            bail!("encoding requires two choices per coordinate")
        };
        let pair = format!(
            "{} {} (by decide)",
            reference::atom(a)?,
            reference::atom(b)?
        );
        codec = if codec.is_empty() {
            format!("(Logic.Code.last {pair})")
        } else {
            format!("(Logic.Code.prepend {pair} {codec})")
        };
    }
    let mut out = j!({"booleans":keys,"where":translate(&p["where"],domains)?,"ask":p["ask"]});
    if has(p, "claim") {
        out["claim"] = translate(&p["claim"], domains)?;
    }
    if has(p, "cost") {
        let cost = &p["cost"];
        let terms = if cost[0] == "add" {
            &array(cost)?[1..]
        } else {
            std::slice::from_ref(cost)
        };
        ensure!(
            terms.len() == keys.len(),
            "expected one conditional weight per axis"
        );
        let mut ws = vec![j!("weights")];
        for (&key, term) in keys.iter().zip(terms) {
            let ("if", [test, weight, zero]) = op(term)? else {
                bail!("expected conditional weight")
            };
            ensure!(
                *zero == 0 && translate(test, domains)? == j!(["var", key]),
                "weights must follow sorted axes and charge the second choice"
            );
            ws.push(weight.clone());
        }
        out["cost"] = V::Array(ws);
    }
    let target = instantiate(&out, binding, &mut Set::new())?;
    Model::new(&target, true)?;
    let rule = predicate(&target["where"], array(&out["booleans"])?)?;
    let src = Binders::new(binding.len()).call("seed");
    Ok((
        out,
        format!(
            "(Logic.Code.link {codec} {src}.rule (fun x => {rule} x = true) (by intro y; simp +decide [seed, Logic.Code.last, Logic.Code.prepend, Logic.fill, Logic.put] <;> grind))"
        ),
    ))
}

pub(super) fn derive(seed: &V, steps: &V, binding: &Map<String, V>) -> Result<Recipe> {
    let steps = array(steps)?;
    ensure!(
        (1..=12).contains(&steps.len()),
        "expected 1 to 12 Boolean designs"
    );
    let resolve = |v: &V| instantiate(v, binding, &mut Set::new());
    let mut p = seed.clone();
    Model::new(&resolve(&p)?, true)?;
    let mut links = vec![];
    for step in steps {
        if has(&p, "domains") {
            ensure!(
                step == &j!(["encode"]),
                "start a two-choice design with encode"
            );
            let (target, link) = encode(&p, binding)?;
            p = target;
            links.push(link);
            continue;
        }
        let ("define", [name, term]) = op(step)? else {
            bail!("expected a Boolean definition")
        };
        let prev = resolve(&p)?;
        variable(string(name)?)?;
        if has(&prev, "sets") {
            let layout = logic::sets::Layout::new(&prev)?;
            let expr = resolve(term)?;
            let shape = layout.shape(&expr)?;
            links.push(layout.definition(&prev["where"], &expr)?);
            p["sets"]["variables"]
                .as_array_mut()
                .context("missing set declarations")?
                .insert(0, layout.declaration(name, &shape));
            p["where"] = j!(["and", p["where"], ["eq", ["var", name], term]]);
            if p["cost"][0] == "weights" {
                p["cost"].as_array_mut().unwrap().insert(1, j!(0));
            }
            Model::new(&resolve(&p)?, true)?;
            continue;
        }
        let vars = array(&prev["booleans"])?;
        let mut test = prev.clone();
        test["where"] = resolve(term)?;
        Model::new(&test, true)?;
        links.push(format!(
            "(Logic.define {} {})",
            predicate(&prev["where"], vars)?,
            predicate(&test["where"], vars)?
        ));
        p["booleans"]
            .as_array_mut()
            .context("missing bit declarations")?
            .insert(0, name.clone());
        p["where"] = j!(["and", p["where"], ["iff", ["var", name], term]]);
        if has(&p, "cost") {
            p["cost"]
                .as_array_mut()
                .context("missing weights")?
                .insert(1, j!(0));
        }
        Model::new(&resolve(&p)?, true)?;
    }
    ensure!(
        serde_json::to_vec(&p)?.len() <= limits::BYTES,
        "expanded problem too large"
    );
    Ok(Recipe { problem: p, links })
}

impl Recipe {
    pub(super) fn proof(
        &self,
        seed: &V,
        p: &V,
        binding: &Map<String, V>,
        binders: &Binders,
    ) -> Result<(String, String)> {
        let text = language::wording(seed)?;
        let decoded = language::decode_wording(&text, true)?;
        ensure!(&decoded == seed, "seed changed in readback");
        let base = instantiate(&decoded, binding, &mut Set::new())?;
        let bind = &binders.bind;
        let (src, dst) = (binders.call("seed"), binders.call("reference"));
        let mut code = reference::meaning(&base)?.replacen(
            "def reference :=",
            &format!("def seed{bind} :="),
            1,
        );
        let q = string(&base["ask"])?;
        ensure!(p["ask"] == q, "question changed");
        let (promise, finish) = match q {
            "min" | "max" | "prove" => {
                let (method, arg, params) = if q == "prove" {
                    ("asserts", "", "y")
                } else {
                    ("costs", " v", "y v")
                };
                let promise = format!(
                    "∃ f g, {src}.question = .{q} f ∧ {dst}.question = .{q} g ∧ ∀ {params}, {src}.question.{method} (_link.inverse y){arg} ↔ {dst}.question.{method} y{arg}"
                );
                let proof = if has(seed, "sets") {
                    format!(
                        "simp only [seed, reference, Question.{method}, link, Reduction.comp, Reduction.symm, Sets.define, Sets.Codec.link, Sets.Codec.left] <;> first | rfl | simp [Sets.dot, Sets.entries, List.ofFn_succ]"
                    )
                } else if has(seed, "domains") {
                    format!(
                        "simp +decide [seed, reference, Question.{method}, link, Reduction.comp, Logic.define, Logic.Code.link, Logic.Code.last, Logic.Code.prepend, Logic.fill, Logic.put, Int.add_assoc] <;> grind"
                    )
                } else {
                    format!(
                        "simp [seed, reference, Question.{method}, link, Logic.define, Reduction.comp, Logic.fill, Logic.put]"
                    )
                };
                (
                    promise,
                    format!("  refine ⟨link, _, _, rfl, rfl, ?_⟩\n  intro {params}\n  {proof}\n"),
                )
            }
            _ => {
                let role = if q == "classify" { "classifySize" } else { q };
                let source = if has(seed, "domains") { q } else { role };
                (
                    format!("{src}.question = .{source} ∧ {dst}.question = .{role}"),
                    "  exact ⟨link,rfl,rfl⟩\n".to_owned(),
                )
            }
        };
        let term = self
            .links
            .iter()
            .cloned()
            .reduce(|l, r| format!("(Reduction.comp {l} {r})"))
            .context("empty recipe")?;
        code += &format!(
            "set_option linter.unusedSimpArgs false in\ntheorem designed{bind} :
    ∃ _link : Reduction {src}.feasible {dst}.feasible, {promise} := by
  let link : Reduction {src}.feasible {dst}.feasible := {term}
{finish}"
        );
        Ok((code, text))
    }
}
