//! Parameterized generation. Concrete grids and symbolic proofs share only
//! the grammar. An all-integer proof never enumerates the requested grid.
use super::*;
use model::{Kind, Model, Ty, expression};
mod boolean;
mod design;

const GRID_LIMIT: usize = 512;

struct Template {
    params: Vec<(String, Vec<V>)>,
    binding: Map<String, V>,
    questions: Vec<V>,
}
fn templates(f: &V, symbolic: bool) -> Result<Template> {
    external(f)?;
    let mut keys = vec!["parameters", "questions", "where"];
    for k in ["domains", "integers", "booleans", "sets"] {
        if has(f, k) {
            keys.push(k);
        }
    }
    ensure!(keys.len() <= 4, "mixed domain languages");
    if has(f, "steps") {
        ensure!(
            keys.len() == 4 && !array(&f["steps"])?.is_empty(),
            "invalid steps"
        );
        keys.push("steps");
    }
    fields(f, &keys)?;
    let qs = array(&f["questions"])?;
    ensure!(
        !qs.is_empty() && (!symbolic || qs.len() <= 64),
        "invalid question count"
    );
    let mut params = vec![];
    let mut size = qs.len();
    let names = sorted(&f["parameters"])?;
    ensure!(names.len() <= 8, "too many parameters");
    let binding = names
        .into_iter()
        .enumerate()
        .map(|(i, name)| (name.to_owned(), param(i)))
        .collect();
    for (name, vs) in obj(&f["parameters"])? {
        let vs = array(vs)?;
        ensure!(identifier(name) && !vs.is_empty(), "invalid parameter");
        for v in vs {
            small(v)?;
        }
        size = size.saturating_mul(vs.len());
        params.push((name.clone(), vs.to_vec()));
    }
    ensure!(
        symbolic || size <= GRID_LIMIT,
        "at most {GRID_LIMIT} instantiations per grid"
    );
    let mut questions = vec![];
    for q in qs {
        let mut p = j!({});
        for key in ["where", "domains", "integers", "booleans", "sets"] {
            ensure!(!has(q, key), "duplicate template field");
            if let Some(v) = f.get(key) {
                p[key] = v.clone();
            }
        }
        for (k, v) in obj(q)? {
            p[k] = v.clone();
        }
        questions.push(p);
    }
    Ok(Template {
        params,
        binding,
        questions,
    })
}

fn visit(v: &V, bind: &mut impl FnMut(&str) -> Result<V>) -> Result<V> {
    Ok(match v {
        V::Object(o) => {
            let mut out = j!({});
            for (k, x) in o {
                out[k] = visit(x, bind)?;
            }
            out
        }
        V::Array(xs) => V::Array(collect(xs.iter().map(|x| visit(x, bind)))?),
        V::String(s) if s.starts_with('$') => bind(&s[1..])?,
        _ => v.clone(),
    })
}
fn instantiate(v: &V, values: &Map<String, V>, used: &mut Set<String>) -> Result<V> {
    visit(v, &mut |name| {
        used.insert(name.to_owned());
        values
            .get(name)
            .cloned()
            .with_context(|| format!("unbound parameter {name}"))
    })
}

/// Instantiate a bounded grid of questions. Use `certify` for verified results.
pub fn expand(f: &V) -> Result<Vec<V>> {
    grid(f, |p, _| Ok(p))
}

pub(crate) fn grid<T>(f: &V, mut visit: impl FnMut(V, Model) -> Result<T>) -> Result<Vec<T>> {
    let Template {
        params,
        binding,
        mut questions,
    } = templates(f, false)?;
    if let Some(steps) = f.get("steps") {
        for q in &mut questions {
            *q = if !has(q, "integers") {
                boolean::derive(q, steps, &binding)?.problem
            } else {
                design::derive(q, steps, &binding)?.problem
            };
        }
    }
    let mut used = Set::new();
    let mut out = vec![];
    let mut cached = None;
    for row in cartesian(&params) {
        let values = obj(&row)?.clone().into_iter().collect();
        for q in &questions {
            let p = instantiate(q, &values, &mut used)?;
            let m = Model::compile(&p, false, &mut cached)?;
            out.push(visit(p, m)?);
        }
    }
    ensure!(used.len() == params.len(), "unused parameter");
    Ok(out)
}

/// Produce one independent mathematical declaration per concrete question, in grid order.
pub fn manifests(f: &V) -> Result<Vec<V>> {
    collect(expand(f)?.iter().map(manifest::declaration))
}

/// Stream ordinary grids for one question of a one-parameter family.
/// Substitute consecutive integers starting at `start` instead of the sample
/// parameter list. Each grid can be expanded, exported or certified independently.
pub fn series(f: &V, ask: &str, start: i128, count: u64) -> Result<impl Iterator<Item = V>> {
    let template = templates(f, false)?;
    let [(name, _)] = template.params.as_slice() else {
        bail!("series requires exactly one parameter")
    };
    let mut matches = array(&f["questions"])?.iter().filter(|q| q["ask"] == ask);
    let q = matches.next().context("missing series question")?;
    ensure!(matches.next().is_none(), "ambiguous series question");
    ensure!(count > 0, "series count must be positive");
    small(&value(start))?;
    let end = start + i128::from(count);
    small(&value(end - 1))?;

    let mut base = f.clone();
    base["questions"] = j!([q]);
    let name = name.clone();
    Ok((0..count).step_by(GRID_LIMIT).map(move |offset| {
        let first = start + i128::from(offset);
        let stop = end.min(first + GRID_LIMIT as i128);
        let mut grid = base.clone();
        grid["parameters"][&name] = V::Array((first..stop).map(value).collect());
        grid
    }))
}

fn evaluator(p: &V, mut m: Model) -> Result<String> {
    let q = string(&p["ask"])?;
    let method = match (q, m.kind) {
        ("one", _) => "choose",
        ("unique", _) => "single",
        ("all", _) => "enumerate",
        ("count", _) => "cardinality",
        ("min" | "max", Kind::Finite | Kind::Rational) => "optimum cost",
        ("prove-le", Kind::Rational) => "checkAll claim",
        ("min", _) => "minimum",
        ("max", _) => "maximum",
        ("classify", _) => "shape",
        ("prove", _) => "checkAll claim",
        _ => "",
    };
    let (hit, answer) = match m.kind {
        Kind::Logic => {
            let answer = match q {
                "min" | "max" => "solutions.optimum cost".into(),
                "prove" => format!(
                    "solutions.checkAll (fun x => assertion (Logic.fill {} x Logic.blank))",
                    m.axes.len()
                ),
                "classify" => "solutions.cardinality.shape".into(),
                _ => format!("solutions.{method}"),
            };
            ("solutions.choose".into(), format!("({answer})"))
        }
        Kind::System => (
            "(changeOfVars.one region.choose)".into(),
            systems::decision(p, &mut m)?,
        ),
        Kind::Finite | Kind::Rational => {
            ("solutions.choose".into(), format!("(solutions.{method})"))
        }
        Kind::Ratio => {
            let action = if q == "prove-le" {
                "upper bound"
            } else {
                method
            };
            (
                "(by change Decision (Ask.one expr.holds); rw [expr.exact]; exact region.choose)"
                    .into(),
                format!("(by rw [expr.exact]; exact region.{action})"),
            )
        }
        Kind::Scalar => {
            let e = &p["where"];
            let (space, eq) = if unions::active(e) {
                let t = model::scalar(e)?;
                (format!("{t}.space"), format!("Region.exact {t}"))
            } else if e[0] == "power" {
                let args = model::power_args(e)?;
                (format!("Power.space {args}"), format!("Power.exact {args}"))
            } else if e[0] == "quadratic" {
                let args = model::quadratic_args(e)?;
                (
                    format!("Quadratic.space {args}"),
                    format!("Quadratic.exact {args}"),
                )
            } else if e[0] == "square" {
                let n = number(&e[1])?;
                (
                    format!("IntSpace.squares {n}"),
                    format!("IntSpace.squares_exact {n}"),
                )
            } else {
                let t = model::scalar(e)?;
                (
                    format!("IntSpace.band {t}.norm"),
                    format!("IntSpace.band_exact {t}"),
                )
            };
            m.defs += &format!("def region := {space}\n");
            let hit = format!(
                "(by change Decision (Ask.one {}); rw [{eq}]; exact region.choose)",
                model::predicate(e)?
            );
            let method = if q == "prove-le" {
                let b = number(&p["bound"])?;
                if unions::active(e) {
                    format!("region.upper {b}")
                } else {
                    format!("IntSpace.upper {b} region")
                }
            } else {
                format!("region.{method}")
            };
            (hit, format!("(by rw [{eq}]; exact {method})"))
        }
    };
    let local = m
        .defs
        .lines()
        .filter_map(|s| s.strip_prefix("def "))
        .map(|d| format!("  let {d}\n"))
        .collect::<String>();
    Ok(format!(
        "{local}  Evaluation.mk compiled {} {hit} {answer}\n",
        m.stmt
    ))
}

struct Binders {
    args: String,
    bind: String,
}
impl Binders {
    fn new(n: usize) -> Self {
        let args = (0..n)
            .map(|i| format!("_p{i}"))
            .collect::<Vec<_>>()
            .join(" ");
        let bind = if n == 0 {
            String::new()
        } else {
            format!(" ({args} : Int)")
        };
        Self { args, bind }
    }
    fn call(&self, name: &str) -> String {
        if self.args.is_empty() {
            name.into()
        } else {
            format!("({name} {})", self.args)
        }
    }
}

fn declarations(
    seed: &V,
    steps: Option<&V>,
    binding: &Map<String, V>,
    used: &mut Set<String>,
    i: usize,
) -> Result<(String, V, Vec<String>)> {
    let (bits, recipe) = match steps {
        Some(s) if has(seed, "integers") => (None, Some(design::derive(seed, s, binding)?)),
        Some(s) => (Some(boolean::derive(seed, s, binding)?), None),
        None => (None, None),
    };
    let raw = bits
        .as_ref()
        .map(|b| &b.problem)
        .or_else(|| recipe.as_ref().map(|r| &r.problem))
        .unwrap_or(seed);
    let p = instantiate(raw, binding, used)?;
    let m = Model::new(&p, true)?;
    let text = language::wording(raw)?;
    let decoded = language::decode_wording(&text, true)?;
    ensure!(&decoded == raw, "wording changes the family");
    // Resolve decoded parameter names by sorted position, independently
    // of the binding values used to construct the program.
    let reference = visit(&decoded, &mut |name| {
        Ok(param(
            binding
                .keys()
                .position(|k| k == name)
                .context("unbound reference parameter")?,
        ))
    })?;
    Model::new(&reference, true)?;
    let binders = Binders::new(binding.len());
    let bind = &binders.bind;
    let call = |s| binders.call(s);
    // Prevent elaboration of the decision theorems from executing
    // the whole truth table. The definition remains available for #eval.
    let seal = if m.kind == Kind::Logic {
        "attribute [local irreducible] evaluate\n"
    } else {
        ""
    };
    let fidelity = verify::fidelity_proof(&m, &p);
    let (eval, reading) = (call("evaluate"), call("reference"));
    let ns = format!("Family{i}");
    let mut code = format!("namespace {ns}\n");
    if m.kind == Kind::Logic {
        code += logic::OPTIONS;
    }
    if m.kind == Kind::System {
        code += systems::OPTIONS;
    }
    if let Some(f) = fragments::find(&p["where"]) {
        code += f.options;
    }
    code += &reference::meaning(&reference)?.replacen(
        "def reference :=",
        &format!("def reference{bind} :="),
        1,
    );
    code += &format!("def evaluate{bind} :=\n{}", evaluator(&p, m)?);
    let (faithful, coverage, resolved, verified) = (
        call("faithful"),
        call("coverage"),
        call("resolved"),
        call("verified"),
    );
    code += &format!(
        "theorem faithful{bind} : Faithful {reading} {eval}.compiled {eval}.target :=
  {fidelity}
{seal}theorem coverage{bind} : Coverage {eval}.compiled.feasible {eval}.support.value :=
  {eval}.support.coverage
theorem resolved{bind} : Resolved {eval}.target {eval}.answer.value :=
  {eval}.answer.checked
theorem verified{bind} :
    Coverage {reading}.feasible {eval}.support.value ∧
    Resolved {reading}.problem {eval}.answer.value :=
  family_checked {faithful} {coverage} {resolved}
theorem covered{bind} :
    ({eval}.support.value.isSome ∧ {eval}.answer.value.isSome) ↔
    ((∃ x, {reading}.feasible x) ∧ {reading}.problem.coherent) :=
  covered_iff {verified}
"
    );
    let mut targets = vec!["faithful", "coverage", "resolved", "verified", "covered"];
    let design = match (bits, recipe) {
        (Some(r), _) => Some(r.proof(seed, &p, binding, &binders)?),
        (_, Some(r)) => Some(r.proof(seed, &p, binding, &binders)?),
        _ => None,
    };
    let statement = if let Some((extra, original)) = design {
        code += &extra;
        targets.push("designed");
        j!({"seed":original,"generated":text})
    } else {
        j!(text)
    };
    if p["ask"] == "prove-le" {
        let e = &p["where"];
        let rational = fractions::finite(e) || e[0] == "ratios";
        let b = if rational {
            fractions::bound(&p)?
        } else {
            number(&p["bound"])?
        };
        let (criterion, theorem) = if e[0] == "ratios" {
            ratios::criterion(e, &b)?
        } else if rational {
            fractions::criterion(e, &b)?
        } else if unions::active(e) {
            let t = model::scalar(e)?;
            (
                format!("∃ h, {t}.space.maximum.value = some h ∧ h ≤ {b}"),
                format!("Region.upper {t} {b}"),
            )
        } else if e[0] == "power" {
            let args = model::power_args(e)?;
            let xs = format!("(Power.finite {args}).values");
            (
                format!(
                    "¬ ({} = 0 ∧ {} = 1) ∧ {xs} ≠ [] ∧ {xs}.all (fun x => decide (x ≤ {b})) = true",
                    number(&e[1])?,
                    number(&e[2])?
                ),
                format!("Power.upper {args} {b}"),
            )
        } else if e[0] == "quadratic" {
            let args = model::quadratic_args(e)?;
            let xs = format!("(Quadratic.finite {args}).values");
            (
                format!(
                    "¬ ({} = 0 ∧ {} = 0 ∧ {} = 0) ∧ {xs} ≠ [] ∧ {xs}.all (fun x => decide (x ≤ {b})) = true",
                    number(&e[1])?,
                    number(&e[2])?,
                    number(&e[3])?
                ),
                format!("Quadratic.upper {args} {b}"),
            )
        } else if e[0] == "square" {
            let n = number(&e[1])?;
            (
                format!("IntSpace.root {n} * IntSpace.root {n} = {n} ∧ IntSpace.root {n} ≤ {b}"),
                format!("IntSpace.square_upper {n} {b}"),
            )
        } else {
            let t = model::scalar(e)?;
            (
                format!("∃ h, {t}.norm.hi = some h ∧ {t}.norm.has h ∧ h ≤ {b}"),
                format!("IntSpace.band_upper {t} {b}"),
            )
        };
        code += &format!(
            "theorem criterion{bind} :
    ({eval}.support.value.isSome ∧ {eval}.answer.value.isSome) ↔
    {criterion} := by
  rw [{}, {faithful}.transfer, {faithful}.agree]
  exact {theorem}
",
            call("covered")
        );
        targets.push("criterion");
    }
    code += &format!("end {ns}\n");
    Ok((
        code,
        statement,
        targets.into_iter().map(|k| format!("{ns}.{k}")).collect(),
    ))
}

/// Prove every question for every integer parameter, even outside the grid.
pub fn prove(f: &V, expected: Option<&V>, emit: Option<&Path>) -> Result<V> {
    let Template {
        binding, questions, ..
    } = templates(f, true)?;
    let mut source = replay::HEADER.to_owned();
    let mut statements = vec![];
    let mut targets = vec![];
    let mut used = Set::new();
    for (i, q) in questions.iter().enumerate() {
        let (code, text, names) = declarations(q, f.get("steps"), &binding, &mut used, i)?;
        source += &code;
        statements.push(text);
        targets.extend(names);
    }
    ensure!(used.len() == binding.len(), "unused parameter");
    let actual = j!({"parameters":binding.keys().collect::<Vec<_>>(),"scope":"all integers","statements":statements,"provenance":replay::check(&source,&targets)?});
    ensure!(
        serde_json::to_vec(&actual)?.len() < limits::BYTES,
        "family certificate too large"
    );
    if let Some(old) = expected {
        ensure!(old == &actual, "family certificate mismatch");
    }
    replay::emit(emit, source, &targets)?;
    Ok(actual)
}

/// The entire grid succeeds or no certificates are returned.
pub fn certify(f: &V, expected: Option<&V>, require_coverage: bool) -> Result<Vec<V>> {
    if expected.is_some() || has(f, "steps") {
        prove(f, expected, None)?;
    }
    let mut work = 0;
    let mut batch = vec![];
    let mut results = vec![];
    let mut finish = |batch: &mut [verify::Case]| -> Result<()> {
        results.extend(
            verify::release(
                batch,
                Check {
                    require_coverage,
                    ..Check::default()
                },
            )?
            .into_iter()
            .map(|x| x.certificate),
        );
        Ok(())
    };
    grid(f, |p, m| {
        external(&p)?;
        let size = m.volume;
        if limits::flush(batch.len(), work, size) {
            finish(&mut batch)?;
            batch.clear();
            work = 0;
        }
        let candidate = generate::candidate(&p, &m)?;
        batch.push(verify::prepare_model(
            &p,
            m,
            candidate,
            Judgment::All,
            batch.len(),
        )?);
        work += size;
        Ok(())
    })?;
    finish(&mut batch)?;
    Ok(results)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reversed_parameter_binding() -> Result<()> {
        let f = j!({"parameters":{"a":[1],"b":[1]},"where":["le","$a","$b"],"questions":[{"ask":"count"}]});
        let mut t = templates(&f, true)?;
        t.binding.insert("a".into(), param(1));
        t.binding.insert("b".into(), param(0));
        let (code, _, names) = declarations(&t.questions[0], None, &t.binding, &mut Set::new(), 0)?;
        crate::tests::reject_lean(&code, &names);
        Ok(())
    }
    #[test]
    fn encoding_must_preserve_source_cost() -> Result<()> {
        let f = read("examples/encoded.json")?;
        let t = templates(&f, true)?;
        let (source, _, names) = declarations(
            &t.questions[2],
            Some(&f["steps"]),
            &t.binding,
            &mut Set::new(),
            0,
        )?;
        let (before, seed) = source.split_once("def seed").unwrap();
        let wrong = seed.replacen("Int.negSucc 1", "Int.negSucc 2", 1);
        assert_ne!(wrong, seed);
        crate::tests::reject_lean(&format!("{before}def seed{wrong}"), &names);
        Ok(())
    }

    #[test]
    fn altered_design_objective() -> Result<()> {
        let f = read("examples/design.json")?;
        let t = templates(&f, true)?;
        let seed = &t.questions[1];
        let (code, _, names) =
            declarations(seed, Some(&f["steps"]), &t.binding, &mut Set::new(), 0)?;
        let (evaluation, _) = code.split_once("def seed").unwrap();
        let recipe = design::derive(seed, &f["steps"], &t.binding)?;
        let mut p = instantiate(&recipe.problem, &t.binding, &mut Set::new())?;
        p["cost"] = j!(["var", "z"]);
        let (bad, _) = recipe.proof(seed, &p, &t.binding, &Binders::new(1))?;
        crate::tests::reject_lean(&format!("{evaluation}{bad}end Family0\n"), &names);
        Ok(())
    }
}
