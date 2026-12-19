//! Coordinate changes have to preserve both inverse laws and the question.
use super::*;

type Coordinates = Map<String, V>;
pub(super) struct Recipe {
    pub problem: V,
    forward: Coordinates,
    inverse: Coordinates,
}

fn substitute(e: &V, mapping: &Coordinates) -> Result<V> {
    let Some(xs) = e.as_array() else {
        return Ok(e.clone());
    };
    if e[0] == "var" && xs.len() == 2 {
        return mapping
            .get(string(&e[1])?)
            .cloned()
            .context("unknown coordinate");
    }
    Ok(V::Array(collect(
        xs.iter().map(|x| substitute(x, mapping)),
    )?))
}
fn identity(vars: &model::Vars) -> Coordinates {
    vars.keys().map(|k| (k.clone(), j!(["var", k]))).collect()
}
pub(super) fn derive(seed: &V, steps: &V, binding: &Map<String, V>) -> Result<Recipe> {
    let steps = array(steps)?;
    ensure!(
        has(seed, "integers") && (1..=12).contains(&steps.len()),
        "expected 1 to 12 integer coordinate changes"
    );
    let resolve = |v: &V| instantiate(v, binding, &mut Set::new());
    let base = Model::new(&resolve(seed)?, true)?;
    let mut p = seed.clone();
    let mut forward = identity(&base.vars);
    let mut inverse = forward.clone();
    for step in steps {
        let (op, [x, term]) = op(step)? else {
            bail!("invalid design step")
        };
        let name = string(x)?;
        ensure!(identifier(name), "invalid coordinate");
        let others = forward
            .keys()
            .filter(|k| *k != name)
            .cloned()
            .collect::<Vec<_>>();
        expression(&resolve(term)?, &model::projections(&others), Ty::Int)?;
        let value = substitute(term, &forward)?;
        match op {
            "define" if !forward.contains_key(name) => {
                p["integers"]
                    .as_array_mut()
                    .context("missing integers")?
                    .push(x.clone());
                p["where"] = j!(["and", p["where"], ["eq", ["var", x], term]]);
                forward.insert(name.to_owned(), value);
            }
            "reflect" | "shift" if forward.contains_key(name) => {
                let mut undo: Coordinates = forward
                    .keys()
                    .map(|k| (k.clone(), j!(["var", k])))
                    .collect();
                let (up, down) = if op == "shift" {
                    (
                        j!(["add", forward[name], value]),
                        j!(["sub", undo[name], term]),
                    )
                } else {
                    (
                        j!(["sub", value, forward[name]]),
                        j!(["sub", term, undo[name]]),
                    )
                };
                forward.insert(name.to_owned(), up);
                undo.insert(name.to_owned(), down);
                for k in ["where", "claim", "cost"] {
                    if has(&p, k) {
                        p[k] = substitute(&p[k], &undo)?;
                    }
                }
                for v in inverse.values_mut() {
                    *v = substitute(v, &undo)?;
                }
            }
            _ => bail!("invalid coordinate change"),
        }
        let current = Model::new(&resolve(&p)?, true)?;
        for (map, vars) in [(&forward, &base.vars), (&inverse, &current.vars)] {
            for e in map.values() {
                expression(&resolve(e)?, vars, Ty::Int)?;
            }
        }
    }
    ensure!(
        serde_json::to_vec(&p)?.len() <= limits::BYTES,
        "expanded problem too large"
    );
    Ok(Recipe {
        problem: p,
        forward,
        inverse,
    })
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
        let resolve = |v: &V| instantiate(v, binding, &mut Set::new());
        let base = resolve(&decoded)?;
        let bind = &binders.bind;
        let (src, dst) = (binders.call("seed"), binders.call("reference"));
        let mut local = String::new();
        let q = string(&base["ask"])?;
        ensure!(p["ask"] == q, "question changed");
        let mut values = vec![];
        for (name, func, spec, map) in [
            ("before", "up", &base, &self.forward),
            ("after", "down", p, &self.inverse),
        ] {
            let m = Model::new(spec, true)?;
            let row = vec!["Int"; m.vars.len()].join(" × ");
            let test = expression(&spec["where"], &m.vars, Ty::Bool)?;
            let terms = collect(
                map.values()
                    .map(|e| expression(&resolve(e)?, &m.vars, Ty::Int)),
            )?;
            local += &format!(
                "  let {name} (_row : {row}) : Prop := {test} = true\n  let {func} (_row : {row}) := {}\n",
                point(terms)
            );
            match q {
                "min" | "max" => values.push(expression(&spec["cost"], &m.vars, Ty::Int)?),
                "prove" => values.push(format!(
                    "{} = true",
                    expression(&spec["claim"], &m.vars, Ty::Bool)?
                )),
                _ => {}
            }
        }
        let (promise, finish) = if let [a, b] = values.as_slice() {
            let rel = if q == "prove" { "↔" } else { "=" };
            (
                format!(
                    "{src}.question = .{q} (fun _row => {a}) ∧ {dst}.question = .{q} (fun _row => {b}) ∧ ∀ r, (let _row := r; {a}) {rel} (let _row := _link.forward r; {b})"
                ),
                "  refine ⟨link, rfl, rfl, ?_⟩
  intro r
  simp only [link, Bool.and_eq_true, decide_eq_true_eq] <;> (try simp only [up]) <;> omega
",
            )
        } else {
            let ask = if q == "classify" { "classifySize" } else { q };
            (
                format!("{src}.question = .{ask} ∧ {dst}.question = .{ask}"),
                "  exact ⟨link, rfl, rfl⟩\n",
            )
        };
        let mut code = reference::meaning(&base)?.replacen(
            "def reference :=",
            &format!("def seed{bind} :="),
            1,
        );
        code+=&format!("theorem designed{bind} :
    ∃ _link : Reduction {src}.feasible {dst}.feasible, {promise} := by
{local}  let link : Reduction before after := ⟨up, down, by
    intro x
    simp only [before, after, Bool.and_eq_true, decide_eq_true_eq]
    simp only [up, down, Prod.ext_iff, and_true, true_and, true_iff, iff_true, Bool.false_eq_true, and_false, false_and, iff_false, false_iff] <;> omega, by
    intro y h
    simp only [after, Bool.and_eq_true, decide_eq_true_eq] at h
    (repeat' apply Prod.ext)
    all_goals simp only [up, down] <;> omega⟩
{finish}");
        Ok((code, text))
    }
}
