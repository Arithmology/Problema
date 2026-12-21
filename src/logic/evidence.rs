use super::*;
use diagram::Diagram;
use verify::Proofs;

pub(crate) fn support(p: &V) -> Result<Option<V>> {
    if let Some(w) = sets::reform::support(p)? {
        return Ok(Some(w));
    }
    let d = Diagram::build(p)?;
    Ok(d.row(d.root, false))
}
pub(crate) fn propose(p: &V) -> Result<V> {
    if let Some(b) = sets::reform::propose(p)? {
        return Ok(b);
    }
    propose_diagram(p)
}
pub(crate) fn propose_diagram(p: &V) -> Result<V> {
    let mut d = Diagram::build(p)?;
    let count = d.solve()?;
    let hit = d.row(d.root, false);
    let coverage = match &hit {
        Some(x) => j!({"status":"inhabited","witness":x}),
        None => j!({"status":"empty"}),
    };
    let mut b = j!({"problem":p,"coverage":coverage});
    let q = string(&p["ask"])?;
    if (matches!(q, "one" | "min" | "max") && hit.is_none()) || (q == "unique" && !count.is_one()) {
        b["refutation"] = j!(["diagram"]);
        return Ok(b);
    }
    let ans = match q {
        "one" | "unique" => hit.unwrap(),
        "min" | "max" => d.row(d.root, true).unwrap(),
        "all" => d.answer(),
        "count" => value(count),
        "classify" => j!(if count.is_zero() {
            "empty"
        } else if count.is_one() {
            "singleton"
        } else {
            "boundedMany"
        }),
        "prove" => {
            if let Some(row) = d.row(d.violation.unwrap(), false) {
                b["refutation"] = j!(["counterexample", row]);
                return Ok(b);
            }
            j!(true)
        }
        _ => bail!("unsupported question"),
    };
    b["answer"] = ans;
    b["coherence"] = j!(["diagram"]);
    b["validity"] = j!(["diagram"]);
    Ok(b)
}

// Reconstruct the submitted answer independently. Only existing children
// may be referenced. A row is accepted exactly when its path ends at 1.
fn submitted(p: &V, m: &mut Model, a: &V) -> Result<String> {
    fields(a, &["root", "nodes"])?;
    let vars = if let Some(l) = &m.sets {
        &l.labels[..]
    } else {
        array(&p["booleans"])?
    };
    let nodes = array(&a["nodes"])?;
    let id = |v: &V, limit: usize| {
        v.as_u64()
            .filter(|&i| i < limit as u64)
            .context("invalid child or root")
    };
    let mut levels = vec![vars.len(), vars.len()];
    let mut seen = Set::new();
    m.defs += "def answer0 := Logic.const false\ndef answer1 := Logic.const true\n";
    for (i, node) in nodes.iter().enumerate() {
        let [v, l, h] = array(node)? else {
            bail!("invalid decision node")
        };
        let j = vars
            .iter()
            .position(|k| k == v)
            .context("unknown diagram variable")?;
        let (l, h) = (id(l, i + 2)?, id(h, i + 2)?);
        ensure!(
            j < levels[l as usize] && j < levels[h as usize] && l != h && seen.insert((j, l, h)),
            "expected reduced ordered nodes"
        );
        levels.push(j);
        m.defs += &format!(
            "def answer{} := Logic.fork {} answer{l} answer{h}\n",
            i + 2,
            vars.len() - 1 - j
        );
    }
    let root = id(&a["root"], nodes.len() + 2)?;
    let mut live = Set::from([root]);
    for (i, node) in nodes.iter().enumerate().rev() {
        ensure!(live.contains(&(i as u64 + 2)), "unused diagram node");
        live.extend([node[1].as_u64().unwrap(), node[2].as_u64().unwrap()]);
    }
    Ok(format!("(Logic.holds {} answer{root})", vars.len()))
}

pub(crate) fn proofs(p: &V, b: &V, m: &mut Model, only: Judgment) -> Result<Proofs> {
    let q = string(&p["ask"])?;
    let n = m.axes.len();
    let mut result = Proofs::default();
    if only == Judgment::Coverage && b["coverage"]["status"] == "inhabited" {
        return Ok(result);
    }
    if only != Judgment::Coverage
        && let Some(proof) = sets::reform::proofs(p, b, m, only)?
    {
        return Ok(proof);
    }
    let mut diagram = Diagram::certified(p)?;
    diagram.solve()?;
    m.defs += &diagram.code;
    if only == Judgment::Coverage {
        return Ok(result);
    }
    if let Some(reason) = b.get("refutation") {
        result.coherence = match (q, op(reason)?) {
            ("one", ("diagram", [])) => "Logic.empty tally".into(),
            ("unique", ("diagram", [])) => "Logic.notSingle tally (by decide)".into(),
            ("min" | "max", ("diagram", [])) => {
                "fun ⟨x, hx, _⟩ => Logic.empty tally ⟨x, hx⟩".into()
            }
            ("prove", ("counterexample", [x])) => {
                format!("fun h => Bool.false_ne_true (h {} rfl)", m.witness(x)?)
            }
            _ => bail!("invalid refutation"),
        };
        return Ok(result);
    }
    let optimal = |x: &V| -> Result<String> {
        let row = m.witness(x)?;
        Ok(format!("Logic.optimum lower {row} rfl rfl"))
    };
    if only != Judgment::Validity {
        ensure!(b["coherence"] == j!(["diagram"]), "invalid coherence rule");
        result.coherence = match q {
            "one" => format!(
                "⟨{}, rfl⟩",
                m.witness(&diagram.row(diagram.root, false).context("no model")?)?
            ),
            "unique" => "solutions.unique_iff.mpr (Logic.total tally)".into(),
            "min" | "max" => {
                let x = diagram.row(diagram.root, true).context("no optimum")?;
                format!("⟨{}, {}⟩", m.witness(&x)?, optimal(&x)?)
            }
            "prove" => "Logic.implies violations".into(),
            _ => "True.intro".into(),
        };
    }
    if only == Judgment::Coherence {
        return Ok(result);
    }
    ensure!(
        !has(b, "counterexample") && b["validity"] == j!(["diagram"]),
        "invalid validity rule"
    );
    let a = &b["answer"];
    (result.answer, result.validity) = match q {
        "one" | "unique" => (m.witness(a)?, "rfl".into()),
        "count" => (
            verify::common_answer(q, a)?,
            "solutions.count _ (Logic.total tally)".into(),
        ),
        "all" => (
            submitted(p, m, a)?,
            format!("Logic.all {n} (reduced.trans rfl)"),
        ),
        "min" | "max" => (m.witness(a)?, optimal(a)?),
        "prove" => (
            verify::common_answer(q, a)?,
            "Logic.implies violations".into(),
        ),
        "classify" => (
            verify::common_answer(q, a)?,
            "Logic.shape tally _ rfl".into(),
        ),
        _ => bail!("unknown role"),
    };
    Ok(result)
}
