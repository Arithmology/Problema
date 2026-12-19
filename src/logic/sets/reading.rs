//! Interpret the parsed wording directly as functions on finite grids.
//! This path never uses gate numbers or diagram nodes.
use super::*;

fn field(i: usize) -> String {
    format!("_sets{}.1", ".2".repeat(i))
}
fn fin(i: usize) -> String {
    format!("⟨{i}, by decide⟩")
}

impl Layout {
    pub fn schema(&self) -> String {
        let shapes = self
            .vars
            .iter()
            .map(|v| {
                let (m, n) = self.dims(&v.shape);
                format!("({m},{n})")
            })
            .collect::<Vec<_>>();
        format!("[{}]", shapes.join(","))
    }
    // Each index in the reference carries a proof about the literal
    // universe list. A compiler indexing mistake cannot relabel a member.
    fn locate(&self, axis: &str, x: &V) -> Result<String> {
        let values = &self.universes[axis];
        let index = values
            .iter()
            .position(|v| v == x)
            .context("unknown member")?;
        let xs = collect(values.iter().map(reference::atom))?.join(",");
        Ok(format!(
            "(Sets.locate [{xs}] {} {} rfl)",
            reference::atom(x)?,
            fin(index)
        ))
    }
    fn indices(&self, axes: &Shape, x: &[V]) -> Result<(String, String)> {
        Ok((
            self.locate(&axes.0, &x[0])?,
            match &axes.1 {
                Some(b) => self.locate(b, &x[1])?,
                None => "(0 : Fin 1)".to_owned(),
            },
        ))
    }
    fn arcs(&self, a: &V) -> Result<(String, String, String)> {
        let ("arcs", [es, vs, pairs @ ..]) = op(a)? else {
            bail!("expected arcs")
        };
        let (e, v) = (string(es)?, string(vs)?);
        let edges = collect(pairs.iter().map(|p| {
            let ("pair", [s, t]) = op(p)? else {
                bail!("expected pair")
            };
            Ok(format!("({},{})", self.locate(v, s)?, self.locate(v, t)?))
        }))?
        .join(",");
        let n = self.universes[v].len();
        Ok((
            format!("(([{edges}] : List (Fin {n} × Fin {n})).get)"),
            e.to_owned(),
            v.to_owned(),
        ))
    }

    fn term(&self, e: &V) -> Result<(String, Shape)> {
        let (op, args) = op(e)?;
        Ok(match (op, args) {
            ("var", [x]) => {
                let i = self
                    .vars
                    .iter()
                    .position(|v| x == &v.name)
                    .context("unknown table")?;
                (field(i), self.vars[i].shape.clone())
            }
            ("set" | "relation" | "empty" | "full", _) => {
                let arity = match op {
                    "set" => 1,
                    "relation" => 2,
                    _ => args.len(),
                };
                let axes = self.axes(&args[..arity])?;
                let (m, n) = self.dims(&axes);
                let body = match op {
                    "empty" | "full" => (op == "full").to_string(),
                    _ => {
                        let pairs = collect(args[arity..].iter().map(|v| {
                            let x = if arity == 1 {
                                std::slice::from_ref(v)
                            } else {
                                wire::op(v)?.1
                            };
                            let (i, j) = self.indices(&axes, x)?;
                            Ok(format!("({i}.val,{j}.val)"))
                        }))?
                        .join(",");
                        format!("decide ((_i.val,_j.val) ∈ ([{pairs}] : List (Nat × Nat)))")
                    }
                };
                (
                    format!("(fun (_i : Fin {m}) (_j : Fin {n}) => {body})"),
                    axes,
                )
            }
            ("union" | "intersection" | "difference" | "product" | "compose", [x, y]) => {
                let (a, t) = self.term(x)?;
                let (b, u) = self.term(y)?;
                let (f, shape) = match op {
                    "product" => ("product", Shape(t.0, Some(u.0))),
                    "compose" => ("compose", Shape(t.0, u.1)),
                    "intersection" => ("inter", t),
                    "difference" => ("diff", t),
                    _ => ("union", t),
                };
                (format!("(Sets.{f} {a} {b})"), shape)
            }
            ("complement" | "inverse" | "project", [x]) => {
                let (a, t) = self.term(x)?;
                let (f, shape) = match op {
                    "project" => ("project", Shape(t.0, None)),
                    "inverse" => (
                        "inverse",
                        Shape(t.1.context("expected relation")?, Some(t.0)),
                    ),
                    _ => ("compl", t),
                };
                (format!("(Sets.{f} {a})"), shape)
            }
            ("crossing", [side, arcs]) => {
                let (a, e, _) = self.arcs(arcs)?;
                (
                    format!("(Network.crossing {} {a})", self.term(side)?.0),
                    Shape(e, None),
                )
            }
            ("paths", [x]) => {
                let (g, shape) = self.term(x)?;
                (format!("(Graph.paths {g})"), shape)
            }
            ("row", [x, key]) => {
                let (a, t) = self.term(x)?;
                (
                    format!("(Sets.row {a} {})", self.locate(&t.0, key)?),
                    Shape(t.1.context("expected relation")?, None),
                )
            }
            _ => bail!("invalid set reading"),
        })
    }

    fn predicate(&self, e: &V) -> Result<String> {
        if e.is_boolean() {
            return Ok(e.to_string());
        }
        let (op, args) = op(e)?;
        Ok(match (op, args) {
            ("flow", [f, a, s, t] | [f, a, s, t, _]) => {
                let (a, _, v) = self.arcs(a)?;
                let q = match args.get(4) {
                    Some(q) => format!("(some {})", reference::atom(q)?),
                    None => "none".into(),
                };
                format!(
                    "(Network.flow {} {a} {} {} {q})",
                    self.term(f)?.0,
                    self.locate(&v, s)?,
                    self.locate(&v, t)?
                )
            }
            ("cut", [side, s, t]) => {
                let (side, v) = self.term(side)?;
                format!(
                    "(Network.cut {side} {} {})",
                    self.locate(&v.0, s)?,
                    self.locate(&v.0, t)?
                )
            }
            ("matching", [r]) => format!("(Network.matching {})", self.term(r)?.0),
            ("path", [a, g]) => {
                format!("(Graph.path {} {})", self.term(a)?.0, self.term(g)?.0)
            }
            ("connected" | "acyclic" | "tree", [g]) => {
                format!("(Graph.{op} {})", self.term(g)?.0)
            }
            ("permutation", [x]) => format!("(Arrangement.check {} (fun _ => 1))", self.term(x)?.0),
            ("arrange", [x, counts @ ..]) => {
                let q = collect(counts.iter().map(reference::atom))?.join(",");
                format!(
                    "(Arrangement.check {} ([{q}] : List Int).get)",
                    self.term(x)?.0
                )
            }
            ("function", [x]) => format!("(Coloring.total {})", self.term(x)?.0),
            ("coloring", [x, g]) => {
                format!("(Coloring.check {} {})", self.term(x)?.0, self.term(g)?.0)
            }
            ("member", [x, entry @ ..]) => {
                let (term, t) = self.term(x)?;
                let (i, j) = self.indices(&t, entry)?;
                format!("({term} {i} {j})")
            }
            ("eq" | "ne" | "subset" | "disjoint", [x, y]) => {
                let f = if matches!(op, "ne" | "eq") {
                    "equal"
                } else {
                    op
                };
                let test = format!("(Sets.{f} {} {})", self.term(x)?.0, self.term(y)?.0);
                if op == "ne" {
                    format!("(bif {test} then false else true)")
                } else {
                    test
                }
            }
            ("exactly" | "atleast" | "atmost", [x, k]) => {
                let sign = match op {
                    "exactly" => "=",
                    "atleast" => "≥",
                    _ => "≤",
                };
                format!(
                    "(Sets.checkSize (fun t => decide (Int.ofNat t {sign} {})) (Sets.entries {}) 0)",
                    reference::atom(k)?,
                    self.term(x)?.0
                )
            }
            ("le" | "gt" | "ge" | "lt", _) => reference::proposition(e, &[])?,
            _ => reference::connect(op, collect(args.iter().map(|x| self.predicate(x)))?)?,
        })
    }
    pub fn definition(&self, rule: &V, term: &V) -> Result<String> {
        let (f, shape) = self.term(term)?;
        let (m, n) = self.dims(&shape);
        Ok(format!(
            "(Sets.define {} {m} {n} (fun _sets => {}) (fun _sets => {f}))",
            self.schema(),
            self.predicate(rule)?
        ))
    }

    fn objective(&self, cost: &V) -> Result<String> {
        let (name, args) = op(cost)?;
        let mut entries = "[]".to_owned();
        let mut coefficients = "[]".to_owned();
        for (i, v) in self.vars.iter().enumerate().rev() {
            let w = if name == "size" {
                let selected = args[0][1] == v.name;
                format!("List.replicate {} {}", v.len, i32::from(selected))
            } else if args[i].is_array() {
                format!(
                    "[{}]",
                    collect(op(&args[i])?.1.iter().map(reference::atom))?.join(",")
                )
            } else {
                format!("List.replicate {} {}", v.len, reference::atom(&args[i])?)
            };
            entries = format!("(Sets.entries {} ++ {entries})", field(i));
            coefficients = format!("({w} ++ {coefficients})");
        }
        Ok(format!("Sets.dot {entries} {coefficients}"))
    }
}

pub(crate) fn meaning(p: &V) -> Result<String> {
    named(p, "reference")
}

pub(super) fn named(p: &V, name: &str) -> Result<String> {
    let layout = Layout::new(p)?;
    let n = layout.labels.len();
    let bind = format!(
        "fun _row => let _sets := (Sets.layout {}).decode _row; ",
        layout.schema()
    );
    let q = string(&p["ask"])?;
    let role = match q {
        "min" | "max" => format!("(.{q} ({bind}{}))", layout.objective(&p["cost"])?),
        "prove" => format!("(.prove ({bind}{} = true))", layout.predicate(&p["claim"])?),
        "classify" => ".classifySize".into(),
        _ => format!(".{q}"),
    };
    Ok(format!(
        "def {name} := Meaning.mk (X := Logic.Bits {n}) none ({bind}{} = true) {role}\n",
        layout.predicate(&p["where"])?
    ))
}
