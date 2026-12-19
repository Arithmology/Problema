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
            term,
        })
    }

    fn rule(&self) -> V {
        j!(["reformulate",{"steps":self.steps,"reduced":self.normal,"formula":self.formula}])
    }

    pub(crate) fn bundle(&self, p: &V) -> V {
        let mut b = j!({"problem":p,"coverage":{"status":"inhabited","witness":self.witness}});
        let q = p["ask"].as_str().unwrap();
        if q == "unique" && !self.count.is_one() {
            b["refutation"] = self.rule();
        } else {
            b["answer"] = match q {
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
        let mut answer = Proofs::default();
        if negative {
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
                _ => "True.intro".into(),
            }
        }
        if only != Judgment::Coherence {
            answer.answer = match q {
                "one" | "unique" => m.witness(&b["answer"])?,
                _ => verify::common_answer(q, &b["answer"])?,
            };
            answer.validity = match q {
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
            Some("one" | "unique" | "classify" | "count")
        )
    {
        return Ok(vec![]);
    }
    let layout = Layout::new(p)?;
    let Some(best) = Plan::build(p, &layout, true) else {
        return Ok(vec![]);
    };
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
