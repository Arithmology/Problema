//! Propositional problems. The public order fixes both bit positions and
//! weights. The primary translation lowers expressions to conditional gates.
use super::*;
use model::{Kind, Model, Ty};
mod diagram;
mod evidence;
mod schedule;
pub(crate) mod sets;
pub(crate) use diagram::DiagramLimit;
pub(crate) use evidence::{proofs, propose, propose_diagram, support};

type Id = usize;
enum Gate {
    Literal(bool),
    Bit(usize),
    Guard(String, Option<bool>),
    If(Id, Id, Id),
}

struct Program {
    names: Vec<String>,
    gates: Vec<Gate>,
    root: Id,
    violation: Option<Id>,
    claim: Option<Id>,
}
impl Program {
    fn push(&mut self, gate: Gate) -> Id {
        let id = self.gates.len();
        self.gates.push(gate);
        id
    }
    fn expression(&mut self, e: &V, depth: usize) -> Result<Id> {
        ensure!(
            depth <= 20 && self.gates.len() <= 2048,
            "Boolean formula too large"
        );
        if let Some(b) = e.as_bool() {
            return Ok(usize::from(b));
        }
        let (op, args) = op(e)?;
        if let ("var", [v]) = (op, args) {
            let i = self
                .names
                .iter()
                .rev()
                .position(|k| v == k)
                .context("unknown Boolean variable")?;
            return Ok(self.push(Gate::Bit(i)));
        }
        if let ("le" | "lt" | "ge" | "gt", [a, b]) = (op, args) {
            return self.guard(e, op, a, b);
        }
        let xs = collect(args.iter().map(|x| self.expression(x, depth + 1)))?;
        self.connect(op, xs)
    }
    fn guard(&mut self, e: &V, op: &str, a: &V, b: &V) -> Result<Id> {
        integer(a)?;
        integer(b)?;
        let sign = match op {
            "le" => "≤",
            "lt" => "<",
            "ge" => "≥",
            _ => ">",
        };
        let test = format!("decide ({} {sign} {})", number(a)?, number(b)?);
        let result = if index(a).is_some() || index(b).is_some() {
            None
        } else {
            Some(generate::evaluate(e, &V::Null)? == true)
        };
        Ok(self.push(Gate::Guard(test, result)))
    }
    fn connect(&mut self, op: &str, xs: Vec<Id>) -> Result<Id> {
        let mut mux = |x, y, z| self.push(Gate::If(x, y, z));
        Ok(match (op, xs.as_slice()) {
            ("not", [x]) => mux(*x, 0, 1),
            ("if", [x, y, z]) => mux(*x, *y, *z),
            ("implies", [a, b]) => mux(*a, *b, 1),
            ("eq" | "iff" | "ne" | "xor", [a, b]) => {
                let neg = mux(*b, 0, 1);
                if matches!(op, "eq" | "iff") {
                    mux(*a, *b, neg)
                } else {
                    mux(*a, neg, *b)
                }
            }
            ("and" | "or", [_, _, ..]) => xs
                .into_iter()
                .rev()
                .reduce(|b, a| {
                    if op == "and" {
                        mux(a, b, 0)
                    } else {
                        mux(a, 1, b)
                    }
                })
                .unwrap(),
            _ => bail!("invalid propositional expression"),
        })
    }
    fn new(p: &V) -> Result<Self> {
        if has(p, "sets") {
            let pr = sets::Layout::new(p)?.program(p)?;
            ensure!(pr.gates.len() <= 8192, "set circuit too large");
            return Ok(pr);
        }
        let vs = array(&p["booleans"])?;
        ensure!(vs.len() <= 128, "at most 128 Boolean variables");
        let mut names = vec![];
        for v in vs {
            let name = string(v)?;
            variable(name)?;
            ensure!(
                !names.iter().any(|k| k == name),
                "duplicate Boolean variable"
            );
            names.push(name.to_owned());
        }
        let mut program = Self {
            names,
            gates: vec![Gate::Literal(false), Gate::Literal(true)],
            root: 0,
            claim: None,
            violation: None,
        };
        program.root = program.expression(&p["where"], 1)?;
        if has(p, "claim") {
            let q = program.expression(&p["claim"], 1)?;
            program.claim = Some(q);
            let no = program.push(Gate::If(q, 0, 1));
            program.violation = Some(program.push(Gate::If(program.root, no, 0)));
        }
        ensure!(program.gates.len() <= 2048, "too many gates");
        Ok(program)
    }
}

pub(super) fn weights(p: &V) -> Result<Vec<V>> {
    if has(p, "sets") {
        return sets::Layout::new(p)?.weights(p);
    }
    let ("weights", xs) = op(&p["cost"])? else {
        bail!("expected weights")
    };
    ensure!(
        xs.len() == array(&p["booleans"])?.len(),
        "one weight per bit"
    );
    for x in xs {
        integer(x)?;
    }
    Ok(xs.to_vec())
}

pub(super) const OPTIONS: &str = "set_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n";

fn layout(p: &V) -> Result<Option<sets::Layout>> {
    has(p, "sets").then(|| sets::Layout::new(p)).transpose()
}

pub(super) fn model(p: &V) -> Result<Model> {
    let q = string(&p["ask"])?;
    let mut keys = vec![
        if has(p, "sets") { "sets" } else { "booleans" },
        "where",
        "ask",
    ];
    match q {
        "min" | "max" => keys.push("cost"),
        "prove" => keys.push("claim"),
        "one" | "unique" | "all" | "count" | "classify" => (),
        _ => bail!("invalid Boolean question"),
    }
    fields(p, &keys)?;
    let program = Program::new(p)?;
    let n = program.names.len();
    let mut defs = String::from(OPTIONS);
    for (i, gate) in program.gates.iter().enumerate() {
        let term = match gate {
            Gate::Literal(b) => format!("Logic.const {b}"),
            Gate::Guard(e, _) => format!("Logic.const ({e})"),
            Gate::Bit(j) => format!("fun e => e {j}"),
            Gate::If(x, y, z) => format!("Logic.mux _g{x} _g{y} _g{z}"),
        };
        defs += &format!("def _g{i} : Logic.Test := {term}\n");
    }
    defs += &format!(
        "def rule := _g{}\ndef feasible := Logic.holds {n} rule\ndef solutions := Logic.space {n} rule\n",
        program.root
    );
    let (query, stmt) = match q {
        "min" | "max" => {
            let ws = collect(weights(p)?.iter().map(number))?.join(", ");
            defs += &format!(
                "def weights : List Int := [{ws}]\ndef objective := Logic.score {n} weights\ndef cost (x : Logic.Bits {n}) := Logic.signed {} (objective x)\n",
                q == "max"
            );
            (
                format!("(.{q} objective)"),
                "(Ask.optimize feasible cost)".to_owned(),
            )
        }
        "prove" => {
            defs += &format!(
                "def assertion := _g{}\ndef claim := Logic.holds {n} assertion\n",
                program.claim.unwrap()
            );
            (
                "(.prove claim)".into(),
                "(Ask.prove (∀ x, feasible x → claim x))".into(),
            )
        }
        "classify" => (".classifySize".into(), "(classifySize feasible)".into()),
        _ => (format!(".{q}"), format!("(Ask.{q} feasible)")),
    };
    defs += &format!("def compiled := Meaning.mk (X := Logic.Bits {n}) none feasible {query}\n");
    let vars = program
        .names
        .iter()
        .enumerate()
        .map(|(i, k)| (k.clone(), (Ty::Bool, i.to_string())))
        .collect();
    let axes = program.names.into_iter().map(|k| (k, vec![])).collect();
    Ok(Model {
        kind: Kind::Logic,
        rational: None,
        sets: layout(p)?,
        vars,
        defs,
        stmt,
        axes,
        volume: 1,
    })
}

pub(super) fn witness(m: &Model, row: &V) -> Result<String> {
    fields(
        row,
        &m.axes.iter().map(|(k, _)| k.as_str()).collect::<Vec<_>>(),
    )?;
    let mut terms = collect(m.axes.iter().map(|(k, _)| {
        Ok(row[k]
            .as_bool()
            .context("expected Boolean coordinate")?
            .to_string())
    }))?;
    terms.push("()".into());
    Ok(format!("({} : Logic.Bits {})", point(terms), m.axes.len()))
}

// A rule/claim difference is a satisfying assignment of an exclusive-or.
// A linear cost difference has a nonzero extremum if it differs anywhere.
pub(super) fn distinguish(a: &V, b: &V) -> Result<Vec<V>> {
    let domain = if has(a, "sets") { "sets" } else { "booleans" };
    ensure!(a[domain] == b[domain], "different declarations");
    let mut p = j!({(domain):a[domain],"where":["xor",a["where"],b["where"]],"ask":"one"});
    if let Some(row) = support(&p)? {
        return Ok(vec![row]);
    }
    if has(a, "claim") {
        p["where"] = j!(["and", a["where"], ["xor", a["claim"], b["claim"]]]);
        return Ok(support(&p)?.into_iter().collect());
    }
    let mut rows = vec![];
    if has(a, "cost") {
        p["where"] = a["where"].clone();
        let mut ws = vec![j!("weights")];
        for (x, y) in weights(a)?.iter().zip(weights(b)?.iter()) {
            ws.push(value(int(x)? - int(y)?));
        }
        p["cost"] = if let Some(l) = layout(a)? {
            l.group(&ws[1..])
        } else {
            V::Array(ws)
        };
        for role in ["min", "max"] {
            p["ask"] = j!(role);
            let mut d = diagram::Diagram::build(&p)?;
            d.solve()?;
            rows.extend(d.row(d.root, true));
        }
    }
    Ok(rows)
}
#[cfg(test)]
mod tests;

// Reuse the primary circuit, before diagram construction or search. Each
// conditional has exactly one value for each input assignment.
pub(crate) fn manifest_space(p: &V) -> Result<manifest::Space> {
    let pr = Program::new(p)?;
    let mut s = if matches!(
        p["ask"].as_str(),
        Some("count" | "classify" | "min" | "max")
    ) && let Some(layout) = layout(p)?
        && let Some(space) = layout.declaration_space(p)
    {
        space
    } else {
        selector_space(&pr)?
    };
    if has(p, "cost") {
        s.cost = manifest::sum(
            weights(p)?
                .iter()
                .enumerate()
                .map(|(i, w)| format!("({w})*b{i}"))
                .collect(),
        );
    }
    Ok(s)
}
fn selector_space(pr: &Program) -> Result<manifest::Space> {
    let mut s = manifest::Space::default();
    for i in 0..pr.names.len() {
        s.range(&format!("b{i}"), 0, 1)
    }
    let mut gates = vec![];
    let mut shared = Map::new();
    let mut nodes: Vec<String> = vec![];
    for (i, g) in pr.gates.iter().enumerate() {
        let node = match g {
            Gate::Literal(b) | Gate::Guard(_, Some(b)) => u8::from(*b).to_string(),
            Gate::Bit(k) => format!("b{}", pr.names.len() - 1 - k),
            Gate::Guard(_, None) => bail!("unbound Boolean guard"),
            Gate::If(x, y, z) => {
                let (x, y, z) = (&nodes[*x], &nodes[*y], &nodes[*z]);
                match (x.as_str(), y.as_str(), z.as_str()) {
                    ("0", _, _) => z.clone(),
                    ("1", _, _) => y.clone(),
                    (_, "1", "0") => x.clone(),
                    _ if y == z => y.clone(),
                    _ => shared
                        .entry((x.clone(), y.clone(), z.clone()))
                        .or_insert_with_key(|args| {
                            let name = format!("g{i}");
                            gates.push((name.clone(), args.clone()));
                            name
                        })
                        .clone(),
                }
            }
        };
        nodes.push(node);
    }
    // Always retain free input bits, even when the query does not use them.
    // Only the functional auxiliaries can disappear without changing counts.
    let output = &nodes[pr.violation.unwrap_or(pr.root)];
    let mut live = Set::from([output.clone()]);
    for (name, (x, y, z)) in gates.into_iter().rev() {
        if live.remove(&name) {
            s.gates.push((name, format!("{z}+{x}*({y}-{z})")));
            live.extend([x, y, z]);
        }
    }
    s.gates.reverse();
    s.tests.push(format!("{output}=1"));
    Ok(s)
}
