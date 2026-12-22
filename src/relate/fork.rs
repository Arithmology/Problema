use super::*;
use orbits::delayed::Line;

fn nat(v: &V) -> Result<u64> {
    v.as_u64().context("expected a natural machine integer")
}

// Cross the next power of four with odd steps. The overshoot is
// strictly less than 3/2. An even number of halvings then leaves the
// junction congruent to 2 mod 3, with a smaller odd predecessor.
fn parent(mut line: Line, minimum: u64) -> (Line, u64, u64) {
    let mut rise = minimum.saturating_sub(1);
    for _ in 0..rise {
        line.force(true);
    }
    let mut fall = 0;
    let mut target = line.stride.clone();
    while target <= line.gain {
        target <<= 2;
        fall += 2;
    }
    while line.gain < target {
        rise += 1;
        line.force(true);
        target <<= 1;
    }
    for _ in 0..fall {
        line.force(false);
    }
    if &line.y * 2u32 >= &line.x * 3u32 {
        let skip =
            (&line.y * 2u32 - &line.x * 3u32) / (&line.stride * 3u32 - &line.gain * 2u32) + 1u32;
        line.shift(&skip);
    }
    (line, rise, fall)
}

fn branch(p: &Line, depth: u64, height: u64, rise: u64, name: &str) -> (V, String) {
    let mut line = p.clone();
    for _ in 0..rise {
        line.force(true);
    }
    let mut fall = 0;
    while line.gain >= line.stride {
        line.force(false);
        fall += 1;
    }
    if line.y >= line.x {
        let skip = (&line.y - &line.x) / (&line.stride - &line.gain) + 1u32;
        line.shift(&skip);
    }
    let Line { x, stride, y, gain } = line;
    let index = (&x - &p.x) / &p.stride;
    let step = &stride / &p.stride;
    let time = depth + rise + fall;
    let ordinary = time + height + rise;
    let data = j!({"index":index.to_string(),"step":step.to_string(),
        "start":x.to_string(),"stride":stride.to_string(),"endpoint":y.to_string(),
        "gain":gain.to_string(),"odd_steps":rise,"halvings":fall,
        "accelerated_first":time,"ordinary_first":ordinary});
    let code = format!(
        r#"def {name} : Branch := ⟨⟨{index},{step}⟩,{rise},{fall},⟨{y},{gain}⟩⟩
theorem {name}Valid : {name}.check root := by decide +kernel
theorem {name}First (t : Nat) :
    First ({x}+{stride}*t) {time} {ordinary} ({name}.last.atK t) := by
  have eq : Fork.select root.start {name}.index = (⟨{x},{stride}⟩ : Links.Line) := by decide +kernel
  have proof := Fork.first safeStart.1 valid {name}Valid t
  rw [← selected,eq,safeStart.2] at proof
  exact proof
"#
    );
    (data, code)
}

pub(super) fn generate(input: &V) -> Result<Design> {
    fields(input, &["collatz", "shared", "gap"])?;
    let spec = &input["collatz"];
    fields(spec, &["base", "bits", "modulus", "residue"])?;
    let (a, d, s, b) = (
        nat(&spec["base"])?,
        nat(&spec["bits"])?,
        nat(&spec["modulus"])?,
        nat(&spec["residue"])?,
    );
    let minimum = nat(&input["shared"])?;
    let gap = nat(&input["gap"])?;
    ensure!(
        minimum <= 4096 && gap <= 4096,
        "shared and gap must be at most 4096"
    );
    let (line, h) = Line::lift(a, d, s, b)?;
    let (p, rise, fall) = parent(line, minimum);
    let depth = d + rise + fall;
    let height = h + rise;
    let (quick, left) = branch(&p, depth, height, 0, "early");
    let (slow, right) = branch(&p, depth, height, gap + 1, "late");
    let Line { x, stride, y, gain } = p;
    let w = (&y * 2u32 - 1u32) / 3u32;
    let dw = (&gain * 2u32) / 3u32;
    let parity = u8::from(y.is_odd());
    let parent = j!({"start":x.to_string(),"stride":stride.to_string(),"junction":y.to_string(),
        "gain":gain.to_string(),"prior":w.to_string(),"prior_stride":dw.to_string(),
        "shared":depth,"shared_odd":height,"odd_steps":rise,"halvings":fall,
        "drop_next_index_parity":parity});
    let body = format!(
        r#"open Fork Delayed Profile
set_option exponentiation.threshold 32768
set_option maxRecDepth 8192
def root : Parent := ⟨⟨{x},{stride}⟩,⟨{y},{gain}⟩,⟨{w},{dw}⟩,{rise},{fall}⟩
theorem safeStart : Delayed.safe {a} {d} ∧ height {a} {d}={h} := by decide +kernel
theorem valid : root.check {a} {d} {s} {b} {minimum} := by decide +kernel
theorem common (t : Nat) : Shared {a} {d} {s} {b} {depth} {height}
    (root.start.atK t) (root.junction.atK t) (root.prior.atK t) := by
  have claim := Fork.shared safeStart.1 valid t
  rw [safeStart.2] at claim
  exact claim
theorem boundary (t : Nat) :
    Collatz.run (root.start.atK t) ({depth}+1) < root.start.atK t ↔ t%2={parity} :=
  Fork.boundary safeStart.1 valid t
theorem transfer (t : Nat) :
    0 < root.prior.atK t ∧ root.prior.atK t < root.start.atK t ∧
    (Links.Reaches (root.start.atK t) ↔ Links.Reaches (root.prior.atK t)) :=
  Fork.transfer Links.collatz_invariant safeStart.1 valid t
theorem unboundedGap (extra cutoff : Nat) :
    ∃ t, let n := root.start.atK t
         let w := root.prior.atK t
         cutoff ≤ n ∧ 0<w ∧ w<n ∧ Collatz.run n {depth} = Collatz.jump w ∧
         (Links.Reaches n ↔ Links.Reaches w) ∧ (∀ i ≤ {depth}+extra, n ≤ Collatz.run n i) ∧
         ∃ j ≤ 2*({depth}+extra)+1, Collatz.run n j < n :=
  Fork.arbitrary safeStart.1 valid (by decide) (by decide +kernel) extra cutoff
{left}
{right}
def intended := Fork.reference {a} {d} {s} {b} {minimum} {gap}
def question := Fork.compiled {a} {d} {s} {b} {minimum} {gap}
def pair (t u : Nat) := (root.start.atK (early.index.atK t),root.start.atK (late.index.atK u))
theorem neighbors (u : Nat) :
    let t := late.index.atK u/2
    early.index.atK t/2 = t ∧ early.index.atK t%2 ≠ late.index.atK u%2 :=
  Fork.neighbors (l:=early.index) (r:=late.index) (by decide +kernel) u
theorem faithful : Faithful intended question question.problem := Fork.faithful _
theorem correct (t u : Nat) : question.problem.valid (pair t u) :=
  Fork.paired safeStart.1 valid earlyValid lateValid (gap:={gap})
    (by decide) (by decide +kernel) t u
theorem coherent : question.problem.coherent := ⟨pair 0 0,correct 0 0⟩
theorem released (t u : Nat) : Released intended question question.problem (pair t u) :=
  ⟨faithful,coherent,correct t u⟩"#
    );
    let answer = j!({"parent":parent,"early":quick,"late":slow});
    Ok(Design {
        answer,
        source: replay::HEADER.into(),
        targets: vec![],
    }
    .finish(
        &body,
        &[
            "safeStart",
            "valid",
            "common",
            "transfer",
            "boundary",
            "unboundedGap",
            "earlyValid",
            "earlyFirst",
            "lateValid",
            "lateFirst",
            "neighbors",
            "faithful",
            "coherent",
            "correct",
            "released",
        ],
    ))
}
