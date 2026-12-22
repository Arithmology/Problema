use super::*;

// A line of possible starts and its current endpoint. Each decision
// retains one parity of the parameter. Both other and chosen branches
// contain infinitely many starts. This is construction, not exhaustion.
#[derive(Clone)]
pub(crate) struct Line {
    pub(crate) x: BigUint,
    pub(crate) stride: BigUint,
    pub(crate) y: BigUint,
    pub(crate) gain: BigUint,
}

impl Line {
    pub(crate) fn shift(&mut self, t: &BigUint) {
        self.x += &self.stride * t;
        self.y += &self.gain * t;
    }
    pub(crate) fn force(&mut self, odd: bool) {
        debug_assert!(self.gain.is_odd());
        if self.y.is_odd() != odd {
            self.shift(&BigUint::one());
        }
        if odd {
            self.y *= 3u32;
            self.y += 1u32;
            self.gain *= 3u32;
        }
        self.y >>= 1;
        self.stride <<= 1;
    }

    pub(crate) fn lift(a: u64, d: u64, s: u64, b: u64) -> Result<(Self, u64)> {
        ensure!(
            d <= 63 && (2..2 + (1u64 << d)).contains(&a),
            "invalid binary prefix"
        );
        ensure!(
            s % 2 == 1 && s <= u32::MAX as u64 && b < s,
            "expected an odd modulus and canonical residue"
        );
        let mut x = BigUint::from(b);
        let mut stride = BigUint::from(s);
        let mut h = 0;
        let mut seed = BigUint::from(a);
        let mut slope = BigUint::one();
        for i in 0..d {
            if x.bit(i) != ((a >> i) & 1 == 1) {
                x += &stride;
            }
            stride <<= 1;
            if seed.is_odd() {
                h += 1;
                seed = seed * 3u32 + 1u32;
                slope *= 3u32;
            }
            seed >>= 1;
            ensure!(
                slope.bits() > i + 1,
                "prefix does not guarantee delayed descent"
            );
        }
        let base = BigUint::from(a);
        while x < base {
            x += &stride;
        }
        let y = &seed + &slope * ((&x - &base) >> d);
        let line = Line {
            x,
            stride,
            y,
            gain: &slope * s,
        };
        Ok((line, h))
    }
}

pub(super) fn discover(input: &V) -> Result<Proof> {
    fields(input, &["base", "bits", "modulus", "residue", "odd_steps"])?;
    let (a, d, s, b, k) = (
        nat(&input["base"])?,
        nat(&input["bits"])?,
        nat(&input["modulus"])?,
        nat(&input["residue"])?,
        nat(&input["odd_steps"])?,
    );
    ensure!(k <= 4096, "at most 4096 additional odd steps");
    let (mut line, h) = Line::lift(a, d, s, b)?;
    let initial = line.clone();
    for _ in 0..k {
        line.force(true);
    }
    // The first halving with a strictly contracting slope is sufficient
    // once the finitely many small parameters with a large intercept are skipped.
    let mut e = 0;
    while line.gain >= line.stride {
        line.force(false);
        e += 1;
    }
    if line.y >= line.x {
        let skip = (&line.y - &line.x) / (&line.stride - &line.gain) + 1u32;
        line.shift(&skip);
    }
    let Line { x, stride, y, gain } = line;
    let u = (initial.y + &initial.gain * ((&x - initial.x) / initial.stride) + 1u32) >> k;
    let du = initial.gain << e;
    let first = d + k + e;
    let ordinary = first + h + k;
    let answer = j!({"start":x.to_string(),"stride":stride.to_string(),
        "endpoint":y.to_string(),"gain":gain.to_string(),"prefix_odd":h,
        "halvings":e,"accelerated_first":first,"ordinary_first":ordinary});
    let source = format!(
        r#"open Delayed Collatz Profile
set_option exponentiation.threshold 16384
def line : Series := ⟨{x},{stride},{u},{du},{y},{gain}⟩
theorem prefixSafe : safe {a} {d} ∧ height {a} {d} = {h} := by decide +kernel
theorem family (k lower : Nat) :
    ∃ n ≥ lower, Delays {a} {d} {s} {b} k n :=
  unbounded prefixSafe.1 (by decide) _ _ _
theorem valid : line.check {a} {d} {s} {b} {k} {e} := by decide +kernel
theorem first (t : Nat) :
    let n := line.start+line.stride*t
    n%2^{d}={a}%2^{d} ∧ n%{s}={b}%{s} ∧ height n {dur}={total} ∧
    First n {first} {ordinary} (line.last+line.gain*t) := by
  have proof := Series.correct prefixSafe.1 valid t
  rw [prefixSafe.2] at proof
  exact proof
def reference := Orbit.delayedStart {a} {d} {s} {b} {k}
def question := Orbit.compiled {a} {d} {s} {b} {k}
theorem faithful : Faithful reference question question.problem := Orbit.delay _ _ _ _ _
theorem coherent : question.problem.coherent := by
  obtain ⟨x,_,u⟩ := family {k} 0
  exact ⟨x,u⟩
theorem correct (t : Nat) : question.problem.valid (line.start+line.stride*t) :=
  Orbit.selected prefixSafe.1 valid (by decide) t
theorem released (t : Nat) : Released reference question question.problem (line.start+line.stride*t) :=
  ⟨faithful,coherent,correct t⟩
"#,
        dur = d + k,
        total = h + k
    );
    Ok(Proof::new(
        answer,
        source,
        &["prefixSafe", "family", "valid", "first"],
    ))
}
