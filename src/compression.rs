//! Discover shared states, then certify against the original problem.
//! Counts use decimal strings. Branch labels always refer to the input.
use super::*;
use num_bigint::BigUint;

type Edge = (usize, u64);
type Row = Vec<Edge>;
type Machine = Vec<(bool, Row)>;

fn nat(v: &V) -> Result<u64> {
    v.as_u64().context("expected a nonnegative machine integer")
}

fn machine(input: &V) -> Result<(Machine, usize, usize)> {
    if has(input, "rank") {
        fields(input, &["states", "start", "steps", "rank"])?;
    } else {
        fields(input, &["states", "start", "steps"])?;
    }
    let (start, steps) = (
        usize::try_from(nat(&input["start"])?)?,
        usize::try_from(nat(&input["steps"])?)?,
    );
    let states = array(&input["states"])?;
    ensure!(
        start < states.len() && states.len() <= 64 && steps <= 128,
        "invalid machine size or start"
    );
    let mut m = Vec::new();
    let mut edges = 0;
    for s in states {
        let [accept, opts] = array(s)? else {
            bail!("expected [accept,edges]")
        };
        let mut row = vec![];
        for e in array(opts)? {
            let [to, cost] = array(e)? else {
                bail!("expected [target,cost]")
            };
            let (j, c) = (usize::try_from(nat(to)?)?, nat(cost)?);
            ensure!(
                j < states.len() && c <= u32::MAX as u64,
                "invalid transition"
            );
            row.push((j, c));
        }
        edges += row.len();
        m.push((accept.as_bool().context("expected acceptance flag")?, row));
    }
    ensure!(
        edges <= 256 && (states.len() + edges) * steps <= limits::STATES,
        "machine exceeds search budget"
    );
    Ok((m, start, steps))
}

#[derive(Default, Clone)]
struct Stats {
    count: BigUint,
    low: u64,
    high: u64,
}

struct Layer {
    ids: Row,
    rows: Vec<Row>,
    values: Vec<Stats>,
}

impl Layer {
    fn terminal(m: &Machine) -> Self {
        Self {
            ids: m
                .iter()
                .map(|(accept, _)| (usize::from(*accept), 0))
                .collect(),
            rows: vec![],
            values: vec![
                Stats::default(),
                Stats {
                    count: BigUint::one(),
                    ..Default::default()
                },
            ],
        }
    }

    // Work backwards from acceptance. Remove empty continuations, normalize
    // the common price, and intern the multiset. Never deduplicate edges.
    fn preceding(&self, m: &Machine) -> Self {
        let mut classes = Map::new();
        let mut ids = Vec::new();
        let mut rows = vec![vec![]];
        let mut values = vec![Stats::default()];
        for (_, opts) in m {
            let mut key = Vec::new();
            for &(i, cost) in opts {
                let (block, offset) = self.ids[i];
                if block != 0 {
                    key.push((block, cost + offset));
                }
            }
            let Some(min) = key.iter().map(|e| e.1).min() else {
                ids.push((0, 0));
                continue;
            };
            for e in &mut key {
                e.1 -= min;
            }
            key.sort_unstable();
            let id = *classes.entry(key.clone()).or_insert_with(|| {
                let mut s = Stats {
                    low: u64::MAX,
                    ..Default::default()
                };
                for &(i, w) in &key {
                    let t = &self.values[i];
                    s.count += &t.count;
                    s.low = s.low.min(w + t.low);
                    s.high = s.high.max(w + t.high);
                }
                values.push(s);
                rows.push(key);
                rows.len() - 1
            });
            ids.push((id, min));
        }
        Self { ids, rows, values }
    }

    fn price(&self, i: usize, maximize: bool) -> Option<u64> {
        let (id, offset) = self.ids[i];
        let entry = &self.values[id];
        (id != 0).then(|| offset + if maximize { entry.high } else { entry.low })
    }
}

// Reconstruct in the original machine. A permutation or offset can change
// the edge label even when the remaining cost distributions coincide.
fn witness(m: &Machine, layers: &[Layer], mut state: usize, maximize: bool) -> Result<Vec<usize>> {
    let mut path = vec![];
    for d in (1..layers.len()).rev() {
        let wanted = layers[d].price(state, maximize).context("empty witness")?;
        let (label, &(next, _)) = m[state]
            .1
            .iter()
            .enumerate()
            .find(|&(_, &(j, w))| {
                layers[d - 1]
                    .price(j, maximize)
                    .is_some_and(|x| x + w == wanted)
            })
            .context("missing continuation")?;
        path.push(label);
        state = next;
    }
    ensure!(m[state].0, "nonaccepting witness");
    Ok(path)
}

fn select(
    m: &Machine,
    layers: &[Layer],
    mut state: usize,
    mut n: BigUint,
) -> Result<(Vec<usize>, u64)> {
    let mut path = vec![];
    let mut price = 0;
    for d in (0..layers.len() - 1).rev() {
        let mut found = false;
        for (i, &(j, w)) in m[state].1.iter().enumerate() {
            let lower = &layers[d];
            let qty = &lower.values[lower.ids[j].0].count;
            if &n < qty {
                path.push(i);
                price += w;
                state = j;
                found = true;
                break;
            }
            n -= qty;
        }
        ensure!(found, "rank out of range");
    }
    ensure!(m[state].0 && n.is_zero(), "invalid terminal selection");
    Ok((path, price))
}

type Proposal = (V, String, Vec<String>);
fn automaton(input: &V) -> Result<Proposal> {
    let (m, start, steps) = machine(input)?;
    let mut layers = vec![Layer::terminal(&m)];
    for depth in 0..steps {
        layers.push(layers[depth].preceding(&m));
    }
    let top = &layers[steps];
    let count = &top.values[top.ids[start].0].count;
    let states = layers[1..].iter().map(|l| l.rows.len() - 1).sum::<usize>();
    let blocks = layers[1..]
        .iter()
        .map(|l| j!({"references":l.ids,"rows":l.rows}))
        .collect::<Vec<_>>();
    let mut answer = j!({"count":count.to_string(),"minimum":null,"maximum":null,
        "uncompressed":m.len()*steps,"compressed":states,"layers":blocks});
    let code = layers[1..]
        .iter()
        .rev()
        .map(|l| format!("⟨{:?},{:?}⟩", l.ids, l.rows))
        .collect::<Vec<_>>()
        .join(",\n");
    let mut src = format!(
        r#"{}open Problema.Compression
namespace Compressed
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def input : Machine := {m:?}
def layers : List Layer := [{code}]
theorem coherent : valid input {start} := by decide +kernel
theorem checked : check input layers := by decide +kernel
theorem size : layers.length = {steps} ∧
    input.length * {steps} = {raw} ∧
    (layers.map (fun l => l.rows.length-1)).sum = {states} := by decide +kernel
theorem equivalent : ∀ i, (costs input {steps} i).Perm
    (view (ids input layers) (shared layers) i) := by
  rw [← size.1]
  exact (Compression.equivalent checked).2
theorem faithful (c : Nat) : c ∈ costs input {steps} {start} ↔
    ∃ w, w.length = {steps} ∧ follow input {start} w = some c :=
  Compression.faithful _ _ _ _
"#,
        replay::HEADER,
        raw = m.len() * steps
    );
    if count.is_zero() {
        src += &format!(
            r#"theorem correct : costs input {steps} {start} = [] ∧
    ∀ w c, ¬ feasible input {steps} {start} w c :=
  impossible checked size.1 (by decide +kernel)
"#
        );
    } else {
        let lo = top.price(start, false).context("missing minimum")?;
        let hi = top.price(start, true).context("missing maximum")?;
        let u = witness(&m, &layers, start, false)?;
        let v = witness(&m, &layers, start, true)?;
        answer["minimum"] = j!({"cost":lo,"word":u});
        answer["maximum"] = j!({"cost":hi,"word":v});
        src += &format!(
            r#"theorem correct :
    (costs input {steps} {start}).length = {count} ∧
    feasible input {steps} {start} {u:?} {lo} ∧ feasible input {steps} {start} {v:?} {hi} ∧
    ∀ w c, feasible input {steps} {start} w c → {lo} ≤ c ∧ c ≤ {hi} :=
  optimum checked size.1 (by decide +kernel)
    (by unfold feasible;decide +kernel) (by unfold feasible;decide +kernel)
"#
        );
    }
    let mut names = [
        "coherent",
        "checked",
        "size",
        "equivalent",
        "faithful",
        "correct",
    ]
    .map(|n| format!("Compressed.{n}"))
    .to_vec();
    if has(input, "rank") {
        let raw = string(&input["rank"])?;
        ensure!(raw.len() <= 310, "oversized rank");
        let index = raw.parse::<BigUint>().context("expected decimal rank")?;
        ensure!(
            raw == index.to_string() && &index < count,
            "invalid or out-of-range rank"
        );
        let (word, c) = select(&m, &layers, start, index.clone())?;
        answer["selected"] = j!({"cost":c,"word":word});
        src += &format!(
            r#"theorem selected : feasible input {steps} {start} {word:?} {c} ∧
    ordinal input {start} {word:?} = {index} ∧
    (costs input {steps} {start})[{index}]? = some {c} := by
  have yes : feasible input {steps} {start} {word:?} {c} := by unfold feasible;decide +kernel
  have pos := indexed checked {start} {word:?} (yes.1.trans size.1.symm)
  have actual : ordinal input {start} {word:?} = {index} :=
    pos.trans (by decide +kernel)
  have atIndex := ordered yes.2
  rw [yes.1,actual] at atIndex
  exact ⟨yes,actual,atIndex⟩
"#
        );
        names.push("Compressed.selected".into());
    }
    src += "end Compressed\n";
    Ok((answer, src, names))
}

fn cutoff(d: usize) -> usize {
    if d == 0 { 0 } else { d * 306 / 485 + 1 }
}

// Adjacent digits count histories with adjacent odd-step totals. Each
// level can at most double the mass, so no digit can carry into the next.
fn packed(bins: &[usize], bits: usize, steps: usize) -> BigUint {
    let width = steps + 2;
    let mut row = bins
        .iter()
        .rev()
        .fold(BigUint::zero(), |a, &n| (a << width) + n);
    for d in bits..steps {
        if cutoff(d + 1) > cutoff(d) {
            row += &row >> width;
        } else {
            row += &row << width;
        }
    }
    row % ((BigUint::one() << width) - 1u32)
}

fn prefix(input: &V) -> Result<Proposal> {
    fields(input, &["dependencies", "steps"])?;
    let q = &input["dependencies"];
    let steps = nat(&input["steps"])?;
    ensure!(
        steps <= 2048 && q["mul"] == 3 && q["add"] == 1 && q["split"] == 2,
        "expected binary Collatz page and depth at most 2048"
    );
    let (parent, mut source, mut names) = dependencies::propose(q)?;
    let p = nat(&parent["period"])?;
    ensure!(p.is_power_of_two(), "expected a power-of-two period");
    let bits = p.ilog2() as usize;
    let steps = steps as usize;
    ensure!(steps >= bits, "depth precedes the input page");
    let extra = steps - bits;
    let mut bins = vec![];
    for value in array(&parent["pending"])? {
        let mut x = nat(value)? as u128;
        let mut h = 0usize;
        for _ in 0..bits {
            if x % 2 == 1 {
                h += 1;
                x = 3 * x + 1;
            }
            x /= 2;
        }
        let slot = h
            .checked_sub(cutoff(bits))
            .context("prefix below starting cutoff")?;
        if bins.len() <= slot {
            bins.resize(slot + 1, 0usize);
        }
        bins[slot] += 1;
    }
    let count = packed(&bins, bits, steps);
    let period = BigUint::one() << steps;
    let width = steps + 2;
    let start = cutoff(bits);
    let b = nat(&q["base"])?;
    let w = nat(&q["stride"])?;
    let answer = j!({"page":parent,"first_height":start,"histogram":bins,
        "count":count.to_string(),"period":period.to_string(),"separate_below":100000});
    source += &format!(
        r#"
namespace Compressed
open Discovered Problema.Profile Problema.Prefix
set_option exponentiation.threshold 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
theorem grouping : cut {bits} = {start} ∧ bins {bits} plan.todo = {bins:?} ∧
    aligned {bits} plan.todo := by decide +kernel
theorem correct : (representatives plan.todo {bits} {extra}).length = {count} ∧
    2^({bits}+{extra}) = {period} := by
  refine ⟨?_,by decide +kernel⟩
  rw [sum_count,Packed.correct grouping.2.1 grouping.2.2 (2^{width}) _ (by decide +kernel)]
  decide +kernel
theorem reduction : (∀ n, 0 < n → Reaches n) ↔
    ∀ n, 0 < n → (¬ (2 ≤ n ∧ n%{w} = {b}%{w}) ∨
      (Pending {p} plan.todo n ∧
        (n < 100000 ∨ Pending {period} (representatives plan.todo {bits} {extra}) n))) → Reaches n :=
  local_reduction (d := {bits}) checked {extra}
end Compressed
"#
    );
    names.extend(["grouping", "correct", "reduction"].map(|n| format!("Compressed.{n}")));
    Ok((answer, source, names))
}

/// Reconstruct both facets from the independent request. Every successful
/// generation or replay requires both proof checkers.
pub fn certify(input: &V, expected: Option<&V>, emit: Option<&Path>) -> Result<V> {
    external(input)?;
    ensure!(
        input.to_string().len() <= limits::BYTES,
        "oversized request"
    );
    let (answer, source, names) = if has(input, "dependencies") {
        prefix(input)?
    } else {
        automaton(input)?
    };
    ensure!(source.len() <= limits::BYTES, "proof source exceeds budget");
    let mut out = j!({"problem":input,"answer":answer});
    ensure!(
        out.to_string().len() < limits::BYTES,
        "report exceeds budget"
    );
    if let Some(v) = expected {
        fields(v, &["problem", "answer", "provenance"])?;
        ensure!(
            &v["problem"] == input && v["answer"] == out["answer"],
            "compression report mismatch"
        );
    }
    out["provenance"] = replay::check(&source, &names)?;
    ensure!(
        out.to_string().len() < limits::BYTES,
        "proof report exceeds budget"
    );
    if let Some(v) = expected {
        ensure!(*v == out, "compression provenance mismatch");
    }
    if let Some(path) = emit {
        write_new(path, &source)?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn enumerate(
        m: &Machine,
        i: usize,
        d: usize,
        path: &mut Vec<usize>,
        cost: u64,
        words: &mut Vec<(Vec<usize>, u64)>,
    ) {
        if d == 0 {
            if m[i].0 {
                words.push((path.clone(), cost));
            }
            return;
        }
        for (j, &(k, c)) in m[i].1.iter().enumerate() {
            path.push(j);
            enumerate(m, k, d - 1, path, cost + c, words);
            path.pop();
        }
    }

    #[test]
    fn every_rank_on_small_machines() -> Result<()> {
        for mask in 0u32..256 {
            let m: Machine = (0..2)
                .map(|i| {
                    let edges = (0..3)
                        .filter(|j| mask & (1 << (3 * i + j)) != 0)
                        .map(|j| (j % 2, (i * 2 + j % 2) as u64))
                        .collect();
                    (mask & (64 << i) != 0, edges)
                })
                .collect();
            let mut layers = vec![Layer::terminal(&m)];
            for d in 0..=4 {
                for i in 0..2 {
                    let mut all = vec![];
                    enumerate(&m, i, d, &mut vec![], 0, &mut all);
                    let top = &layers[d];
                    assert_eq!(top.values[top.ids[i].0].count, BigUint::from(all.len()));
                    assert_eq!(top.price(i, true), all.iter().map(|x| x.1).max());
                    assert_eq!(top.price(i, false), all.iter().map(|x| x.1).min());
                    for (n, item) in all.iter().enumerate() {
                        assert_eq!(&select(&m, &layers, i, n.into())?, item);
                    }
                }
                layers.push(layers[d].preceding(&m));
            }
        }
        Ok(())
    }

    #[test]
    fn prefix_matches_explicit_branches() {
        // Enumerate each history separately. Batch several equal starting heights.
        for d in 0..=18 {
            let bins = [2, 0, 3, 1];
            for extra in 0..=9 {
                let mut total = 0usize;
                for (i, &n) in bins.iter().enumerate() {
                    for w in 0usize..(1 << extra) {
                        let mut h = cutoff(d) + i;
                        if (0..extra).all(|j| {
                            h += (w >> j) & 1;
                            h >= cutoff(d + j + 1)
                        }) {
                            total += n;
                        }
                    }
                }
                // The chosen radix must be strictly larger than the maximum mass.
                if (1usize << (d + extra + 2)) > 6 * (1 << extra) + 1 {
                    assert_eq!(packed(&bins, d, d + extra), BigUint::from(total));
                }
            }
        }
    }

    #[test]
    fn certify_multiplicity_emptiness_and_rank() -> Result<()> {
        for depth in [0, 5] {
            let input = j!({"states":[[true,[[0,3],[0,3]]]],"steps":depth,"start":0,"rank":"0"});
            let out = certify(&input, None, None)?;
            assert_eq!(out["answer"]["count"], (1usize << depth).to_string());
            assert_eq!(out["answer"]["selected"]["word"], j!(vec![0; depth]));
            let mut fake = out.clone();
            fake["answer"]["selected"]["cost"] = j!(4);
            assert!(certify(&input, Some(&fake), None).is_err());
        }
        let empty = j!({"start":0,"steps":2,"states":[[false,[[0,1]]]]});
        let out = certify(&empty, None, None)?;
        assert_eq!(out["answer"]["count"], "0");
        assert_eq!(out["answer"]["minimum"], V::Null);
        Ok(())
    }

    #[test]
    fn fails_closed() {
        let valid = j!({"states":[[true,[[0,1]]]],"start":0,"steps":3});
        for (key, bad) in [
            ("rank", j!("01")),
            ("rank", j!("1")),
            ("rank", j!(1)),
            ("rank", j!("-1")),
            ("start", j!(1)),
            ("states", j!([])),
            ("states", j!([[true, [[2, 1]]]])),
            ("steps", j!(129)),
            ("states", j!([[true, [[0, 4294967296u64]]]])),
            ("states", j!([[1, []]])),
            ("alien", j!(1)),
        ] {
            let mut q = valid.clone();
            q[key] = bad;
            assert!(automaton(&q).is_err());
        }
        let p = crate::tests::example("compression/collatz");
        for (field, v) in [("mul", 5), ("split", 3), ("stride", 3), ("add", 3)] {
            let mut q = p.clone();
            q["dependencies"][field] = j!(v);
            assert!(prefix(&q).is_err());
        }
        for v in [0, 2049] {
            let mut q = p.clone();
            q["steps"] = j!(v);
            assert!(prefix(&q).is_err());
        }
    }
}
