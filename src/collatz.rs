//! Certificates for first descent under the ordinary 3n+1 map.
//! Rust walks individual representatives. Lean splits whole progressions.
use super::*;

const MAX_BITS: u32 = 64;
const MAX_DEPTH: u32 = 12;

#[derive(Debug)]
struct Cell {
    base: u128,
    stride: u128,
    height: u128,
    gain: u128,
    time: u32,
    word: String,
}

impl Cell {
    // At depth d the endpoint is <= (base+1)*(3/2)^d, and base <= 2^d+1.
    // Even the intermediate odd update fits in u128 for d <= 64.
    fn walk(base: u128, bits: u32) -> Self {
        let (mut height, mut gain, mut time) = (base, 1, 0);
        let mut word = String::new();
        for _ in 0..bits {
            if height % 2 == 1 {
                height = 3 * height + 1;
                gain *= 3;
                time += 1;
                word.push('O');
            } else {
                word.push('E');
            }
            height /= 2;
            time += 1;
        }
        Self {
            base,
            stride: 1u128 << bits,
            height,
            gain,
            time,
            word,
        }
    }

    fn drops(&self) -> bool {
        self.height < self.base && self.gain <= self.stride
    }

    fn live(&self) -> bool {
        self.height >= self.base && self.gain >= self.stride
    }

    fn lean(&self) -> String {
        let path: Vec<_> = self.word.bytes().rev().map(|b| b == b'O').collect();
        format!(
            "⟨{}, {}, {}, {}, {}, {path:?}⟩",
            self.base, self.stride, self.height, self.gain, self.time
        )
    }

    fn row(&self) -> V {
        let mut row = j!({
            "base":value(self.base),"stride":value(self.stride),
            "height":value(self.height),"gain":value(self.gain),
            "steps":self.time,"parity":self.word,"first_drop":self.drops()
        });
        if self.live() && self.word.len() < MAX_BITS as usize {
            row["next"] = j!({"base":value(self.base),"bits":self.word.len(),"depth":1});
        }
        row
    }
}

fn visit(c: Cell, depth: u32, leaves: &mut Vec<Cell>) -> Result<()> {
    ensure!(
        c.live() || c.drops(),
        "mixed progression needs a separate proof"
    );
    if depth == 0 || c.drops() {
        leaves.push(c);
    } else {
        for base in [c.base, c.base + c.stride] {
            visit(Cell::walk(base, c.word.len() as u32 + 1), depth - 1, leaves)?;
        }
    }
    Ok(())
}

fn scan(input: &V) -> Result<(V, String)> {
    fields(input, &["bits", "base", "depth"])?;
    let bits = input["bits"].as_u64().context("expected prefix length")?;
    let depth = input["depth"]
        .as_u64()
        .context("expected additional depth")?;
    ensure!(
        (1..=u64::from(MAX_DEPTH)).contains(&depth) && bits <= u64::from(MAX_BITS) - depth,
        "unsupported descent depth"
    );
    let (bits, depth) = (bits as u32, depth as u32);
    let base = int(&input["base"])?
        .to_u128()
        .context("expected natural base")?;
    ensure!(
        (2..2 + (1u128 << bits)).contains(&base),
        "base must be the least start above 1"
    );
    for i in 0..=bits {
        let prefix = Cell::walk(2 + (base - 2) % (1u128 << i), i);
        ensure!(prefix.live(), "prefix is not an unresolved class");
    }
    let seed = Cell::walk(base, bits);
    let initial = seed.lean();
    let mut leaves = vec![];
    visit(seed, depth, &mut leaves)?;
    let total = 1u32 << depth;
    let left = leaves.iter().filter(|x| x.live()).count();
    let closed = total as usize - left;
    let rows = leaves.iter().map(Cell::row).collect::<Vec<_>>();
    ensure!(
        j!(&rows).to_string().len() < limits::BYTES,
        "too many classes, request a smaller depth"
    );
    let data = leaves
        .iter()
        .map(Cell::lean)
        .collect::<Vec<_>>()
        .join(",\n  ");
    let tags = leaves.iter().map(Cell::drops).collect::<Vec<_>>();
    let frontier = leaves
        .iter()
        .filter(|x| x.live())
        .map(|x| x.base)
        .collect::<Vec<_>>();
    let source = format!(
        r#"open Problema.Collatz.Cell
def seed : Cell := {initial}
def leaves : List Cell := [
  {data}]
theorem survey : Report {bits} {base} {depth} {total} {left} seed leaves :=
  report (by rfl) rfl (by rfl) rfl (by rfl)
theorem labels : leaves.map Cell.done = {tags:?} := by rfl
theorem requests : pending leaves = {frontier:?} := by rfl
theorem reduction : (∀ n, seed.Has n → ∃ t, Drops n t) ↔
    ∀ z ∈ leaves, z.live → ∀ n, z.Has n → ∃ t, Drops n t :=
  survey.partition.reduce
theorem population : ∃ ys : List Nat, ys.Nodup ∧ ys.length = {total} ∧
    ∀ n, n ∈ ys ↔ seed.Has n ∧ n < 2+2^({bits}+{depth}) :=
  survey.prefixReal.population {depth}
theorem counts : {closed} + {left} = {total} ∧ (pending leaves).Nodup :=
  ⟨rfl,survey.partition.distinct⟩
theorem exact (n : Nat) : n ∈ pending leaves ↔
    seed.Has n ∧ n < 2+2^(seed.word.length+{depth}) ∧
    ¬ Drops n (ticks (trace n (seed.word.length+{depth}))) :=
  survey.partition.representatives n
"#
    );
    Ok((
        j!({"total":total,"covered":closed,"remaining":left,"classes":rows}),
        source,
    ))
}

fn bound(input: &V) -> Result<(V, String)> {
    fields(input, &["digits"])?;
    let p = input["digits"].as_u64().context("expected precision")?;
    ensure!(
        (1..=1_000_000).contains(&p),
        "precision must be in 1..=1000000"
    );
    let bits = 82 * p;
    let time = 164 * p;
    let source = format!(
        r#"theorem bound :
    Certified (boundProblem {p}) ({bits},{time}) ∧
    (remaining (41*{p})).length * 10^{p} ≤ 2^{bits} ∧
    (∀ n, 1 < n → n % 2^{bits} ∉ remaining (41*{p}) → Drops n {time}) :=
  guarantee {p} {bits} {time} (by decide) rfl rfl
theorem reduction : (∀ n, 0 < n → ∃ t, orbit n t = 1) ↔
    (∀ n, 1 < n → heavy (41*{p}) n → ∃ t, Drops n t) :=
  residual {p} (by decide)
"#
    );
    Ok((
        j!({"block_bits":bits,"ordinary_steps":time,"exception_fraction_at_most":format!("10^-{p}")}),
        source,
    ))
}

/// Certify a targeted search or an exception bound. Every report, including
/// one submitted for checking, is reconstructed before kernel replay.
pub fn certify(input: &V, expected: Option<&V>, emit: Option<&Path>) -> Result<V> {
    external(input)?;
    let (answer, proof, names) = if has(input, "digits") {
        let (answer, proof) = bound(input)?;
        (answer, proof, vec!["bound", "reduction"])
    } else {
        let (answer, proof) = scan(input)?;
        (
            answer,
            proof,
            vec![
                "survey",
                "labels",
                "requests",
                "population",
                "counts",
                "exact",
                "reduction",
            ],
        )
    };
    let mut report = j!({"problem":input,"answer":answer});
    if let Some(submission) = expected {
        fields(submission, &["problem", "answer", "provenance"])?;
        ensure!(
            submission["problem"] == *input && submission["answer"] == report["answer"],
            "descent report does not match the request or answer"
        );
    }
    let source = format!(
        "{}open Problema.Collatz\nnamespace Descent\nset_option maxHeartbeats 1500000\nset_option maxRecDepth 8192\n{proof}end Descent\n",
        replay::HEADER
    );
    let targets = names
        .iter()
        .map(|name| format!("Descent.{name}"))
        .collect::<Vec<_>>();
    report["provenance"] = replay::check(&source, &targets)?;
    ensure!(
        report.to_string().len() < limits::BYTES,
        "descent certificate exceeds wire limit"
    );
    if let Some(submission) = expected {
        ensure!(report == *submission, "descent provenance mismatch");
    }
    if let Some(file) = emit {
        write_new(file, &source)?;
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::{example, reject_lean};

    #[test]
    fn compare_every_class_with_ordinary_steps() -> Result<()> {
        // Expand every leaf to four periods, without trusting the proposed
        // word, stopping point, gain or coverage total.
        for depth in 1..=MAX_DEPTH {
            let period = 1u128 << depth;
            let mut rows = vec![];
            visit(Cell::walk(2, 0), depth, &mut rows)?;
            let mut visited = Set::new();
            for cell in &rows {
                let mut n = cell.base;
                while n < 2 + 4 * period {
                    assert!(visited.insert(n));
                    let mut y = n;
                    let mut ordinary = String::new();
                    for _ in 0..cell.time {
                        assert!(y >= n);
                        if y % 2 == 1 {
                            y = 3 * y + 1;
                            assert!(y >= n);
                            ordinary.push('O');
                        } else {
                            ordinary.push('E');
                            y /= 2;
                        }
                    }
                    assert_eq!(ordinary, cell.word.replace('O', "OE"));
                    assert_eq!(y, cell.height + cell.gain * ((n - cell.base) / cell.stride));
                    assert_eq!(y < n, cell.drops());
                    assert!(cell.drops() || cell.word.len() == depth as usize);
                    n += cell.stride;
                }
            }
            assert_eq!(visited.len(), (4 * period) as usize);
        }
        Ok(())
    }

    #[test]
    fn next_questions_partition_the_original_remainder() -> Result<()> {
        let start = example("collatz/start");
        let (first, _) = scan(&start)?;
        assert_eq!(first["covered"], 13);
        assert_eq!(first["remaining"], 3);
        let mut expanded = vec![];
        for row in array(&first["classes"])? {
            if row["first_drop"] == true {
                assert!(!has(row, "next"));
                expanded.push(row.clone());
            } else {
                let mut request = row["next"].clone();
                assert_eq!(request["depth"], 1);
                scan(&request)?;
                request["depth"] = j!(8);
                let (sub, _) = scan(&request)?;
                expanded.extend_from_slice(array(&sub["classes"])?);
            }
        }
        let (full, _) = scan(&j!({"bits":0,"base":2,"depth":12}))?;
        assert_eq!(full["classes"], j!(expanded));
        assert_eq!(full["covered"], 3870);
        assert_eq!(full["remaining"], 226);
        Ok(())
    }

    #[test]
    fn precision_and_prefix_boundaries() -> Result<()> {
        for p in [
            j!({}),
            j!({"digits":0}),
            j!({"digits":-1}),
            j!({"digits":1000001}),
            j!({"digits":1,"bits":0}),
            j!({"digits":"1"}),
            j!({"bits":0,"base":1,"depth":1}),
            j!({"bits":4,"base":18,"depth":1}),
            j!({"bits":4,"base":3,"depth":1}),
            j!({"bits":0,"base":2,"depth":0}),
            j!({"bits":0,"base":2,"depth":13}),
            j!({"bits":64,"base":2,"depth":1}),
            j!({"bits":52,"base":(1u64<<52)-1,"depth":12}),
        ] {
            assert!(certify(&p, None, None).is_err(), "{p}");
        }
        let upper = j!({"base":(1u64<<63)-1,"bits":63,"depth":1});
        let (answer, _) = scan(&upper)?;
        assert_eq!(answer["remaining"], 2);
        for row in array(&answer["classes"])? {
            assert!(!has(row, "next"));
        }
        assert_eq!(
            bound(&j!({"digits":1_000_000}))?.0["ordinary_steps"],
            164000000
        );
        Ok(())
    }

    #[test]
    fn proof_replay_and_mutations() -> Result<()> {
        let p = example("collatz/start");
        let checked = certify(&p, None, None)?;
        for field in [
            "base",
            "stride",
            "height",
            "gain",
            "steps",
            "parity",
            "first_drop",
            "next",
        ] {
            let mut changed = checked.clone();
            changed["answer"]["classes"][2][field] = V::Null;
            assert!(certify(&p, Some(&changed), None).is_err());
        }
        let mut wrong = checked.clone();
        wrong["provenance"]["axioms"]["Descent.survey"] = j!([]);
        assert!(certify(&p, Some(&wrong), None).is_err());
        let (_, source) = scan(&p)?;
        let altered = source.replace("⟨3, 16, 2, 9, 6,", "⟨3, 16, 2, 9, 5,");
        assert_ne!(source, altered);
        reject_lean(
            &format!("open Problema.Collatz\nnamespace Descent\n{altered}end Descent\n"),
            &["Descent.survey".into()],
        );
        let (_, proof) = bound(&j!({"digits":1}))?;
        let altered = proof.replace("164", "163");
        assert_ne!(proof, altered);
        reject_lean(
            &format!("open Problema.Collatz\nnamespace Descent\n{altered}end Descent\n"),
            &["Descent.bound".into()],
        );
        Ok(())
    }
}
