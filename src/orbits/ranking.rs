use super::*;

#[derive(Clone, Copy, Debug)]
struct Edge {
    src: usize,
    dst: usize,
    take: u64,
    give: u64,
}

fn rows(edges: &[Edge]) -> Vec<[u64; 4]> {
    edges
        .iter()
        .map(|e| [e.src as u64, e.dst as u64, e.take, e.give])
        .collect()
}
fn lean(edges: &[Edge]) -> String {
    let list = edges
        .iter()
        .map(|e| format!("⟨{},{},{},{}⟩", e.src, e.dst, e.take, e.give))
        .collect::<Vec<_>>();
    format!("[{}]", list.join(","))
}

pub(super) fn discover(input: &V) -> Result<Proof> {
    fields(input, &["states", "start", "edges"])?;
    let size = usize::try_from(nat(&input["states"])?)?;
    let start = usize::try_from(nat(&input["start"])?)?;
    let raw = array(&input["edges"])?;
    ensure!(
        (1..=32).contains(&size) && start < size && raw.len() <= 128,
        "expected 1..32 controls, a valid start and at most 128 edges"
    );
    let mut es = vec![];
    for edge in raw {
        let [i, j, t, g] = array(edge)? else {
            bail!("expected [source,target,take,give]")
        };
        let e = Edge {
            src: usize::try_from(nat(i)?)?,
            dst: usize::try_from(nat(j)?)?,
            take: nat(t)?,
            give: nat(g)?,
        };
        ensure!(
            e.src < size && e.dst < size && e.take.max(e.give) <= u32::MAX as u64,
            "invalid edge"
        );
        es.push(e);
    }
    // A concrete escaping edge refutes the proposed control invariant.
    let mut parent = vec![None; size];
    let mut active = vec![start];
    let mut tree = vec![];
    while let Some(&e) = es
        .iter()
        .find(|e| active.contains(&e.src) && !active.contains(&e.dst))
    {
        parent[e.dst] = Some(e);
        active.insert(0, e.dst);
        tree.push(e);
    }
    let mut proof = format!(
        r#"open Ranking
def edges : List Edge := {}
def tree : List Edge := {}
def active : List Nat := {active:?}
def reference := Orbit.decision (Orbit.divergent (Orbit.move edges) {start})
def question := Orbit.decision (Orbit.divergent (Step edges) {start})
theorem faithful : Faithful reference question question.problem := Orbit.graph edges {start}
theorem coherent : question.problem.coherent := Orbit.decide_coherent _
theorem controls (q : Nat) :
    q ∈ active ↔ ∀ P, P {start} → Closed edges P → P q :=
  invariant (tree:=tree) (by decide +kernel) (by decide +kernel) (by decide +kernel) q
"#,
        lean(&es),
        lean(&tree)
    );
    let mut answer = j!({"invariant":active,"discovery":rows(&tree)});
    // One reserve unit must dominate all strict inequalities on a simple
    // cycle. At this scale a positive-weight cycle cannot consume reserve.
    let w = active.len() as u64;
    let mut offsets = vec![0u64; size];
    let mut last = vec![None; size];
    let mut time = 0;
    for _ in 0..active.len() {
        let before = time;
        for &e in &es {
            if !active.contains(&e.src) {
                continue;
            }
            // At most 32*128 repairs of at most 32*(2^32-1)+1 each.
            let need = limits::rank_floor(w, e.take, e.give, offsets[e.dst]);
            if offsets[e.src] < need {
                time += 1;
                offsets[e.src] = need;
                last[e.src] = Some((time, e));
            }
        }
        if time == before {
            // Compress the history. A final tight inequality only needs the
            // last repair at its target, which necessarily happened earlier.
            let mut used = last.into_iter().flatten().collect::<Vec<_>>();
            used.sort_unstable_by_key(|(t, _)| std::cmp::Reverse(*t));
            let steps = used.into_iter().map(|(_, e)| e).collect::<Vec<_>>();
            answer["outcome"] = j!("terminates");
            answer["scale"] = j!(w);
            answer["offsets"] = j!(offsets);
            answer["repairs_reverse"] = j!(rows(&steps));
            proof += &format!(
                r#"def offsets : List Nat := {offsets:?}
def v (i : Nat) := offsets[i]?.getD 0
def evidence : List Edge := {}
theorem decreases : Strict (Step edges) (In active) (price {w} v) :=
  sound (by decide +kernel)
theorem minimal : ∀ u, Strict (Step edges) (In active) (price {w} u) →
    ∀ q ∈ active, v q ≤ u q :=
  least (rs:=evidence) (by decide +kernel) (by decide +kernel)
theorem total (n : Nat) : ¬ Infinite (Step edges) ({start},n) :=
  terminates decreases _ (show {start} ∈ active by decide +kernel)
theorem length (p : Nat → State) (initial : (p 0).1={start}) (k : Nat)
    (moves : ∀ i < k, Step edges (p i) (p (i+1))) :
    k ≤ {w}*(p 0).2 + v {start} := by
  have act : In active (p 0) := by unfold In;rw [initial];decide +kernel
  have h := (finite decreases p act k moves).2
  exact Nat.le_trans (Nat.le_add_left _ _) (by simpa only [price,initial] using h)
theorem correct : question.problem.valid false :=
  iff_of_false (by decide) (fun ⟨n,h⟩ => total n h)
theorem released : Released reference question question.problem false :=
  ⟨faithful,coherent,correct⟩
"#,
                lean(&steps)
            );
            return Ok(Proof::new(
                answer,
                proof,
                &["controls", "decreases", "minimal", "total", "length"],
            ));
        }
    }
    // An improvement in the last round contains a cycle. Recover a path
    // from the specified start, not just an isolated nondecreasing loop.
    let mut q = last
        .iter()
        .flatten()
        .max_by_key(|(t, _)| t)
        .context("missing violation")?
        .1
        .src;
    let mut seen = Map::new();
    let mut route = vec![];
    let cycle = loop {
        if let Some(i) = seen.insert(q, route.len()) {
            break route.split_off(i);
        }
        let e = last[q].context("missing cycle predecessor")?.1;
        route.push(e);
        q = e.dst;
    };
    let mut stem = vec![];
    let mut at = q;
    while let Some(e) = parent[at] {
        stem.push(e);
        at = e.src;
    }
    stem.reverse();
    let initial = stem.iter().chain(&cycle).map(|e| e.take).sum::<u64>();
    let follow = |x, es: &[Edge]| es.iter().fold(x, |v, e| v - e.take + e.give);
    let entry = follow(initial, &stem);
    let gain = follow(entry, &cycle)
        .checked_sub(entry)
        .context("cycle is decreasing")?;
    answer["outcome"] = j!("infinite");
    answer["reserve"] = j!(initial);
    answer["entry"] = j!([q, entry]);
    answer["stem"] = j!(rows(&stem));
    answer["loop"] = j!(rows(&cycle));
    answer["gain"] = j!(gain);
    proof += &format!(
        r#"def path : List Edge := {}
def circuit : List Edge := {}
theorem infinite : Infinite (Step edges) ({start},{initial}) :=
  lasso (path:=path) (loop:=circuit) (q:={q}) (n:={entry}) (gain:={gain})
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem correct : question.problem.valid true := iff_of_true rfl ⟨{initial},infinite⟩
theorem released : Released reference question question.problem true :=
  ⟨faithful,coherent,correct⟩
"#,
        lean(&stem),
        lean(&cycle)
    );
    Ok(Proof::new(answer, proof, &["controls", "infinite"]))
}
