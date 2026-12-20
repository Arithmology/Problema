//! Candidate search is untrusted. Each proposed factor must match the corresponding
//! predicate on *both* grids in Lean. No numeric answer is a proof rule.
use super::*;
use verify::Proofs;

fn choose(n: usize, k: usize) -> Z {
    let k = k.min(n - k);
    (1..=k).fold(Z::one(), |v, i| v * (n - k + i) / i)
}

fn rooks(m: usize, n: usize) -> Z {
    // Count by number of assigned workers, independently of Lean's row recursion.
    let mut term = Z::one();
    let mut total = term.clone();
    for i in 0..m.min(n) {
        term = term * (m - i) * (n - i) / (i + 1);
        total += &term;
    }
    total
}

fn dags(n: usize) -> Z {
    // Inclusion-exclusion over all nonempty sets of sources.
    let mut table = vec![Z::one()];
    for v in 1..=n {
        let mut total = Z::zero();
        for s in 1..=v {
            let term: Z = (choose(v, s) * &table[v - s]) << (s * (v - s));
            if s % 2 == 1 {
                total += term
            } else {
                total -= term
            }
        }
        table.push(total);
    }
    table.pop().unwrap()
}

struct Factor {
    formula: V,
    term: String,
    steps: Vec<&'static str>,
    count: Z,
    witness: V,
    variable: V,
    predicate: V,
}

impl Layout {
    // Each recognized atom must refer to this entire variable. Restricting
    // eligibility, adding cross-terms, or changing the role requires new evidence.
    fn factor(&self, slot: &Slot, expr: &V, compact: bool) -> Option<Factor> {
        let (m, n) = self.dims(&slot.shape);
        let x = j!(["var", slot.name]);
        let (base, guard) = match op(expr).ok()? {
            ("and", [a, b]) => (a, Some(b)),
            _ => (expr, None),
        };
        let (name, [arg, tail @ ..]) = op(base).ok()? else {
            return None;
        };
        if *arg != x {
            return None;
        }
        let mut variable = self.declaration(&j!(slot.name), &slot.shape);
        let mut predicate = base.clone();
        let mut witness = vec![];
        let mut steps = vec![];
        let rows = &self.universes[&slot.shape.0];
        let (term, count, formula) = match (name, tail, guard) {
            ("exactly", [v], None) if slot.shape.1.is_none() => {
                let k = usize::try_from(v.as_u64()?).ok()?;
                if k > m {
                    return None;
                }
                witness = rows[..k].to_vec();
                steps.push("choose");
                (
                    format!("Counting.sets {m} {k} (by decide)"),
                    choose(m, k),
                    j!(["choose", m, k]),
                )
            }
            ("arrange" | "permutation", _, None) if n > 0 => {
                let cols = &self.universes[slot.shape.1.as_ref()?];
                let quotas = if name == "permutation" {
                    vec![1; n]
                } else {
                    tail.iter()
                        .map(|v| usize::try_from(v.as_u64()?).ok())
                        .collect::<Option<Vec<_>>>()?
                };
                if quotas.len() != n
                    || quotas.iter().any(|&v| v > m)
                    || quotas.iter().sum::<usize>() != m
                {
                    return None;
                }
                let mut count = Z::one();
                let mut offset = 0;
                for (j, &k) in quotas.iter().enumerate() {
                    count *= choose(m - offset, k);
                    witness.extend(rows[offset..offset + k].iter().map(|v| j!([v, cols[j]])));
                    offset += k;
                }
                if compact && n == 2 {
                    let k = quotas[0];
                    variable = j!([slot.name, slot.shape.0]);
                    predicate = j!(["exactly", x, k]);
                    steps.extend(["positions", "choose"]);
                    (
                        format!("Counting.binary {m} {k} (by decide)"),
                        count,
                        j!(["choose", m, k]),
                    )
                } else {
                    if name == "permutation" {
                        predicate = V::Array(
                            [j!("arrange"), x]
                                .into_iter()
                                .chain(quotas.iter().map(|k| j!(k)))
                                .collect(),
                        );
                        steps.push("quotas");
                    }
                    steps.push("interleave");
                    let qs = j!(quotas);
                    (
                        format!(
                            "Counting.words {m} {n} (({qs} : List Nat).get) (by decide) (by decide)"
                        ),
                        count,
                        j!(["interleave", quotas]),
                    )
                }
            }
            ("matching" | "acyclic", [], bound) => {
                let graph = name == "acyclic";
                let fun = if graph { "acyclic" } else { "matching" };
                let dims = if graph {
                    m.to_string()
                } else {
                    format!("{m} {n}")
                };
                let term = if let Some(test) = bound {
                    let ("atmost", [row, v]) = op(test).ok()? else {
                        return None;
                    };
                    let ("row", [table, key]) = op(row).ok()? else {
                        return None;
                    };
                    let i = rows.iter().position(|r| r == key)?;
                    if table != arg || small(v).ok()? < (if graph { m as i128 - 1 } else { 1 }) {
                        return None;
                    }
                    steps.push("drop-row-bound");
                    let b = number(v).ok()?;
                    format!("Counting.{fun}Bound {dims} ⟨{i},by decide⟩ {b} (by decide)")
                } else {
                    format!("Counting.{fun} {dims}")
                };
                steps.push(if graph {
                    "first-source"
                } else {
                    "partial-matching"
                });
                (
                    term,
                    if graph { dags(m) } else { rooks(m, n) },
                    if graph {
                        j!(["acyclic", m])
                    } else {
                        j!(["matching", m, n])
                    },
                )
            }
            _ => return None,
        };
        Some(Factor {
            formula,
            term,
            steps,
            count,
            witness: V::Array(witness),
            variable,
            predicate,
        })
    }
}

pub(crate) struct Plan {
    pub normal: V,
    pub formula: V,
    pub steps: Vec<&'static str>,
    count: Z,
    witness: V,
    rows: Option<Vec<V>>,
    counter: Option<V>,
    price: Option<Z>,
    universal: Option<String>,
    term: String,
}

impl Plan {
    fn build(p: &V, layout: &Layout, compact: bool) -> Option<Self> {
        let vars = &layout.vars;
        let terms = if vars.len() == 1 {
            std::slice::from_ref(&p["where"])
        } else {
            let ("and", xs) = op(&p["where"]).ok()? else {
                return None;
            };
            if xs.len() != vars.len() {
                return None;
            }
            xs
        };
        let mut count = Z::one();
        let mut steps = vec![];
        let mut normal = p.clone();
        normal["ask"] = j!("count");
        normal
            .as_object_mut()?
            .retain(|k, _| k != "cost" && k != "claim");
        let mut witness = j!({});
        let mut factors = vec![];
        let mut formulas = vec![];
        for (i, (slot, e)) in vars.iter().zip(terms).enumerate() {
            let f = layout.factor(slot, e, compact)?;
            count *= f.count;
            steps.extend(f.steps);
            factors.push(f.term);
            formulas.push(f.formula);
            witness[&slot.name] = f.witness;
            normal["sets"]["variables"][i] = f.variable;
            if vars.len() == 1 {
                normal["where"] = f.predicate
            } else {
                normal["where"][i + 1] = f.predicate
            }
        }
        let mut term = format!("(Counting.last ({}))", factors.pop()?);
        while let Some(prev) = factors.pop() {
            steps.push("product");
            term = format!("(Counting.product ({prev}) {term})");
        }
        let formula = if formulas.len() == 1 {
            formulas.pop()?
        } else {
            j!(["product", formulas])
        };
        Some(Self {
            normal,
            formula,
            steps,
            count,
            witness,
            rows: None,
            counter: None,
            price: None,
            universal: None,
            term,
        })
    }

    // The positions map is the only factor which changes coordinates.
    // The kernel checks the actual inverse used in the objective and claim.
    fn restore(&self, layout: &Layout, row: &V) -> Result<V> {
        let mut x = row.clone();
        for (i, v) in layout.vars.iter().enumerate() {
            if let Some(axis) = &v.shape.1
                && array(&self.normal["sets"]["variables"][i])?.len() == 2
            {
                let symbols = &layout.universes[axis];
                let selected = array(&row[&v.name])?;
                x[&v.name] = V::Array(
                    layout.universes[&v.shape.0]
                        .iter()
                        .map(|pos| j!([pos, symbols[usize::from(!selected.contains(pos))]]))
                        .collect(),
                );
            }
        }
        Ok(x)
    }

    // For a fixed number of selections, the kth marginal cost is a dual
    // certificate. Lean checks the bound and equality, independently of sorting.
    fn threshold(&mut self, p: &V, layout: &Layout, slot: &Slot) -> Result<()> {
        let rows = &layout.universes[&slot.shape.0];
        let k = self.formula[2].as_u64().unwrap() as usize;
        let w = collect(layout.weights(p)?.iter().map(int))?;
        let mut order = (0..rows.len())
            .map(|i| {
                let delta = if slot.shape.1.is_some() {
                    &w[2 * i] - &w[2 * i + 1]
                } else {
                    w[i].clone()
                };
                (if p["ask"] == "max" { -delta } else { delta }, i)
            })
            .collect::<Vec<_>>();
        order.sort_unstable();
        self.price = Some(
            order
                .get(k.saturating_sub(1))
                .map(|(d, _)| d.clone())
                .unwrap_or_default(),
        );
        self.witness[&slot.name] = V::Array(
            order
                .iter()
                .take(k)
                .map(|&(_, i)| rows[i].clone())
                .collect(),
        );
        self.witness = self.restore(layout, &self.witness)?;
        self.steps.push("threshold");
        Ok(())
    }

    fn size_claim(&mut self, p: &V, layout: &Layout, slot: &Slot) -> Result<bool> {
        let Ok((kind, [subject, bound])) = op(&p["claim"]) else {
            return Ok(false);
        };
        let sign = match kind {
            "exactly" => "=",
            "atmost" => "≤",
            "atleast" => "≥",
            _ => return Ok(false),
        };
        let var = j!(["var", slot.name]);
        let word = slot.shape.1.is_some();
        let (method, index) = if *subject == var {
            (if word { "wordSize" } else { "setSize" }, String::new())
        } else if let Ok(("row", [x, key])) = op(subject)
            && word
            && *x == var
        {
            let i = layout.at(&slot.shape.0, key)?;
            ("rowSize", format!("⟨{i},by decide⟩"))
        } else {
            return Ok(false);
        };
        self.steps.push("size");
        if layout.observe(p, &self.witness)?["claim"] == false {
            self.counter = Some(self.witness.clone());
            return Ok(true);
        }
        let quota = if !word {
            self.formula[2].to_string()
        } else if p["where"][0] == "permutation" {
            "(fun _ => 1)".into()
        } else {
            let counts = collect(array(&p["where"])?[2..].iter().map(reference::atom))?.join(",");
            format!("([{counts}] : List Int).get")
        };
        let test = format!(
            "(fun t => decide (Int.ofNat t {sign} {}))",
            reference::atom(bound)?
        );
        let schema = layout.schema();
        self.universal = Some(format!(
            "Counting.{method} (fun b => ((Sets.layout {schema}).decode b).1) {quota} {test} {index} (p := feasible) (claim := claim) (by set_rfl) (by set_rfl) (by decide)"
        ));
        Ok(true)
    }

    fn solve_rows(&mut self, p: &V, layout: &Layout) -> Result<bool> {
        if let [slot] = layout.vars.as_slice() {
            if p["ask"] != "prove" && self.formula[0] == "choose" {
                self.threshold(p, layout, slot)?;
                return Ok(true);
            }
            if p["ask"] == "prove"
                && matches!(self.formula[0].as_str(), Some("choose" | "interleave"))
                && self.size_claim(p, layout, slot)?
            {
                return Ok(true);
            }
        }
        let Some(n) = self.count.to_usize() else {
            return Ok(false);
        };
        if n > limits::LIST || n * n > limits::STATES || n * layout.labels.len() > limits::STATES {
            return Ok(false);
        }
        let d = match diagram::Diagram::build(&self.normal) {
            Ok(d) => d,
            Err(e) if e.is::<DiagramLimit>() => return Ok(false),
            Err(e) => return Err(e),
        };
        let rows = d.rows(n)?;
        ensure!(rows.len() == n, "incomplete reduced table");
        let mut best = None;
        for row in &rows {
            let x = self.restore(layout, row)?;
            let info = layout.observe(p, &x)?;
            ensure!(info["rule"] == true, "restored row is infeasible");
            if p["ask"] == "prove" {
                if info["claim"] == false {
                    self.counter = Some(x);
                    break;
                }
            } else {
                let score = int(&info["cost"])?;
                let score = if p["ask"] == "max" { -score } else { score };
                if best.as_ref().is_none_or(|b| score < *b) {
                    self.witness = x;
                    best = Some(score);
                }
            }
        }
        self.rows = Some(rows);
        Ok(true)
    }

    fn rule(&self) -> V {
        let mut rule =
            j!(["reformulate",{"steps":self.steps,"reduced":self.normal,"formula":self.formula}]);
        if let Some(t) = &self.price {
            rule[1]["price"] = value(t);
        }
        if let Some(x) = &self.counter {
            rule[1]["counterexample"] = x.clone();
        }
        rule
    }

    pub(crate) fn bundle(&self, p: &V) -> V {
        let mut b = j!({"problem":p,"coverage":{"status":"inhabited","witness":self.witness}});
        let q = p["ask"].as_str().unwrap();
        if (q == "unique" && !self.count.is_one()) || self.counter.is_some() {
            b["refutation"] = self.rule();
        } else {
            b["answer"] = match q {
                "all" => j!({"image":self.formula}),
                "prove" => j!(true),
                "count" => value(&self.count),
                "classify" => j!(if self.count.is_one() {
                    "singleton"
                } else {
                    "boundedMany"
                }),
                _ => self.witness.clone(),
            };
            b["coherence"] = j!(["cardinality"]);
            b["validity"] = self.rule();
        }
        b
    }

    fn proofs(&self, b: &V, m: &mut Model, only: Judgment) -> Result<Proofs> {
        let q = string(&b["problem"]["ask"])?;
        let negative = has(b, "refutation");
        if !negative && only != Judgment::Validity {
            ensure!(
                b["coherence"] == j!(["cardinality"]),
                "invalid cardinality rule"
            );
        }
        let a = m.sets.as_ref().unwrap().schema();
        let reduced = Model::new(&self.normal, false)?;
        let t = reduced.sets.as_ref().unwrap().schema();
        let rhs = reading::named(&self.normal, "simpler")?;
        let count = &self.count;
        m.defs += &format!(
            "{rhs}def plan := {}\ntheorem counted : (Ask.count feasible).valid (some {count}) ∧ (Ask.count simpler.rule).valid (some {count}) :=\n  Counting.certify {a} {t} plan (p := feasible) (q := simpler.rule) (by set_rfl) (by set_rfl) (by decide)\n",
            self.term
        );
        if q == "all" || self.rows.is_some() {
            m.defs += &format!(
                "def transport := Counting.link {a} {t} plan (p := feasible) (q := simpler.rule) (by set_rfl) (by set_rfl)\n"
            );
        }
        if let Some(rows) = &self.rows {
            let ys = collect(rows.iter().map(|r| reduced.witness(r)))?.join(", ");
            m.defs += &format!(
                "local instance (k : Nat) : DecidableEq (Logic.Bits k) := Counting.bitsEq k\ndef residual := Counting.table counted.2 [{ys}] rfl (by decide) (fun y => plan.reduced ((Sets.layout {t}).decode y)) (by set_rfl) rfl\ndef restored := Counting.lift transport residual rfl\n"
            );
        }
        let n = m.axes.len();
        let optimal = |x: &V| -> Result<String> {
            if let Some(t) = &self.price {
                let method = if self.steps.contains(&"positions") {
                    "cheapestWord"
                } else {
                    "cheapestSet"
                };
                return Ok(format!(
                    "Counting.{method} (fun b => ((Sets.layout {a}).decode b).1) {} {} {} weights (p := feasible) (cost := cost) (by set_rfl) (by set_rfl) {} rfl (by decide)",
                    self.formula[2],
                    systems::numeral(t)?,
                    q == "max",
                    m.witness(x)?
                ));
            }
            Ok(format!(
                "Counting.best restored cost {} rfl (by decide)",
                m.witness(x)?
            ))
        };
        let proof = self.universal.clone().unwrap_or_else(|| {
            format!(
                "restored.universal (fun x => assertion (Logic.fill {n} x Logic.blank)) (by decide)"
            )
        });
        let mut answer = Proofs::default();
        if negative {
            if let Some(x) = &self.counter {
                answer.coherence = format!("fun h => Bool.false_ne_true (h {} rfl)", m.witness(x)?);
                return Ok(answer);
            }
            ensure!(q == "unique", "invalid reduction refutation");
            answer.coherence = format!(
                "fun h => (by decide : ({count} : Nat) ≠ 1) ((Counting.unique counted.1).mp h)"
            );
            return Ok(answer);
        }
        if only != Judgment::Validity {
            answer.coherence = match q {
                "unique" => "(Counting.unique counted.1).mpr rfl".into(),
                "one" => format!("⟨{}, rfl⟩", m.witness(&self.witness)?),
                "min" | "max" => format!(
                    "⟨{}, {}⟩",
                    m.witness(&self.witness)?,
                    optimal(&self.witness)?
                ),
                "prove" => proof.clone(),
                _ => "True.intro".into(),
            }
        }
        if only != Judgment::Coherence {
            answer.answer = match q {
                "one" | "unique" | "min" | "max" => m.witness(&b["answer"])?,
                "all" => {
                    ensure!(
                        b["answer"] == j!({"image":self.formula}),
                        "invalid solution image"
                    );
                    "(Reduction.image simpler.rule transport.inverse)".into()
                }
                _ => verify::common_answer(q, &b["answer"])?,
            };
            answer.validity = match q {
                "min" | "max" => {
                    answer.validity = optimal(&b["answer"])?;
                    if only == Judgment::All && b["answer"] == self.witness {
                        // Share the proof term only when both goals use the same row.
                        m.defs += &format!(
                            "theorem optimum : (Ask.optimize feasible cost).valid {} := {}\n",
                            answer.answer, answer.validity
                        );
                        answer.coherence = format!("⟨{}, optimum⟩", answer.answer);
                        answer.validity = "optimum".into();
                    }
                    return Ok(answer);
                }
                "all" => "transport.symm.image_exact",
                "prove" => &proof,
                "count" => "counted.1",
                "classify" => "⟨_, counted.1, rfl⟩",
                _ => "rfl",
            }
            .into();
        }
        Ok(answer)
    }
}

/// Prefer reducing the number of cells before applying a recurrence. Preserve
/// the direct word route for comparison and for replay of earlier certificates.
pub(crate) fn candidates(p: &V) -> Result<Vec<Plan>> {
    if !has(p, "sets")
        || !matches!(
            p["ask"].as_str(),
            Some("one" | "unique" | "classify" | "count" | "all" | "min" | "max" | "prove")
        )
    {
        return Ok(vec![]);
    }
    let layout = Layout::new(p)?;
    let Some(mut best) = Plan::build(p, &layout, true) else {
        return Ok(vec![]);
    };
    if matches!(p["ask"].as_str(), Some("min" | "max" | "prove")) {
        return Ok(if best.solve_rows(p, &layout)? {
            vec![best]
        } else {
            vec![]
        });
    }
    let mut plans = vec![best];
    if plans[0].steps.contains(&"positions") {
        plans.extend(Plan::build(p, &layout, false));
    }
    Ok(plans)
}

pub(crate) fn propose(p: &V) -> Result<Option<V>> {
    Ok(candidates(p)?.first().map(|a| a.bundle(p)))
}

pub(crate) fn support(p: &V) -> Result<Option<V>> {
    Ok(candidates(p)?.into_iter().next().map(|a| a.witness))
}

pub(crate) fn proofs(p: &V, b: &V, m: &mut Model, only: Judgment) -> Result<Option<Proofs>> {
    let rule = b.get("refutation").unwrap_or(&b["validity"]);
    if rule[0] != "reformulate" {
        return Ok(None);
    }
    let plan = candidates(p)?
        .into_iter()
        .find(|c| c.rule() == *rule)
        .context("invalid reformulation")?;
    plan.proofs(b, m, only).map(Some)
}
