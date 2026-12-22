use super::*;
use orbits::delayed::Line;

// Lift one ternary digit per round, testing at most three possibilities.
// Keep the endpoint symbolic even when the exponent has thousands of digits.
fn exponent(
    y: &BigUint,
    z: &BigUint,
    r: usize,
    modulus: &BigUint,
) -> Result<(BigUint, BigUint, u64)> {
    let mut e = BigUint::from(u32::from(y % 3u32 != z % 3u32));
    let mut value = (z << usize::from(!e.is_zero())) % modulus;
    let mut factor = BigUint::from(4u32);
    let mut period = BigUint::from(2u32);
    let mut digit = BigUint::from(3u32);
    for _ in 1..r {
        digit *= 3u32;
        let goal = y % &digit;
        for _ in 0..2 {
            if &value % &digit == goal {
                break;
            }
            value = value * &factor % modulus;
            e += &period;
        }
        factor = factor.pow(3) % modulus;
        period *= 3u32;
    }
    ensure!(value == y % modulus, "inconsistent exponent");
    let mut l = y.bits().saturating_sub(z.bits());
    if &(z << l) < y {
        l += 1;
    }
    let lower = BigUint::from(l);
    if e < lower {
        e += (&lower - &e).div_ceil(&period) * &period;
    }
    Ok((e, period, l))
}

pub(super) fn generate(input: &V) -> Result<Design> {
    fields(input, &["word", "power", "residue", "target"])?;
    let bits = word(&input["word"], true)?;
    let d = bits.len();
    let odds = bits.iter().filter(|&&b| b).count();
    ensure!(odds > 0, "completion requires at least one odd step");
    let m = nat(&input["power"])?;
    let b = nat(&input["residue"])?;
    let target = nat(&input["target"])?;
    ensure!(m <= 40 && target > 0, "invalid power or target");
    let modulus = 3u64.pow(m as u32);
    ensure!(b < modulus, "noncanonical residue");
    let first = BigUint::from(if b == 0 { modulus } else { b });
    let mut line = Line {
        x: first.clone(),
        stride: modulus.into(),
        y: first,
        gain: modulus.into(),
    };
    for &odd in &bits {
        line.force(odd);
    }
    let Line { x: a, y, gain, .. } = line;
    let r = odds + m as usize;
    // A multiple of three joins its first nonmultiple. No unbounded search.
    let mut z = BigUint::from(target);
    let mut j = 0;
    while (&z % 3u32).is_zero() {
        if z.is_odd() {
            z = z * 3u32 + 1u32;
        }
        z >>= 1;
        j += 1;
    }
    let (e, period, l) = exponent(&y, &z, r, &gain)?;
    let mut body = format!(
        r#"open Completion Collatz
def c : Class := ⟨{a},{d},{m}⟩
def s : Tail := ⟨{z},{e},{period}⟩
def requested : List Bool := {bits:?}
theorem input : c.good ∧ s.check c {l} := by decide +kernel
theorem address : (trace c.a c.d).reverse=requested ∧ c.a%3^c.m={b} ∧
    c.a≤2^c.d*3^c.m ∧ c.y={y} ∧ c.power={r} ∧ run {target} {j}=s.z := by decide +kernel
theorem behavior (n : Nat) :
    c.holds n ↔ 0<n ∧ (trace n {d}).reverse=requested ∧ n%3^{m}={b} :=
  Class.specification input.1 address.1 address.2.1 address.2.2.1 n
def start (t : Nat) := c.start s.z (s.atIndex t)
def intended (t : Nat) := Completion.reference c s.z (s.atIndex t)
def question (t : Nat) := Completion.compiled c s.z (s.atIndex t)
theorem released (t : Nat) : Released (intended t) (question t) (question t).problem
    (fun n => n=start t) := Tail.release input.1 input.2 t
theorem faithful (t : Nat) : Faithful (intended t) (question t) (question t).problem :=
  (released t).fidelity
theorem coherent (t : Nat) : (question t).problem.coherent := (released t).coherence
theorem correct (t : Nat) : (question t).problem.valid (fun n => n=start t) := (released t).validity
theorem support (t : Nat) : Coverage (intended t).feasible (some (start t)) :=
  Tail.support input.1 input.2 t
theorem distinct {{i j : Nat}} (h : i<j) : start i < start j := Tail.strict input.1 input.2 h
theorem joinAt (t : Nat) : run (start t) ({d}+s.atIndex t)=run {target} {j} := by
  rw [address.2.2.2.2.2]
  exact (show c.matches s.z (s.atIndex t) (start t) from support t).2.2
theorem transfer (t : Nat) : Links.Reaches (start t) ↔ Links.Reaches {target} := by
  rw [← Fork.preserve Links.collatz_invariant (start t) ({d}+s.atIndex t), joinAt]
  exact Fork.preserve Links.collatz_invariant _ _
theorem sufficient (B : Nat) :
    (∀ x, 0<x → Links.Reaches x) ↔ ∀ n ≥ B, c.holds n → Links.Reaches n :=
  Class.sufficient input.1 B
theorem recursive (k x : Nat) (p : 0<x) :
    ∃ n ≥ x, Chain (List.replicate k c) n x ∧ (Links.Reaches n ↔ Links.Reaches x) := by
  have ok : (List.replicate k c).all Class.good := by
    apply List.all_eq_true.mpr
    intro a ha
    rw [(List.mem_replicate.mp ha).2]
    exact input.1
  obtain ⟨n,b,h⟩ := Completion.close ok x p
  exact ⟨n,b,h,h.transfer Links.collatz_invariant⟩"#
    );
    let claims: &'static [&'static str] = if target == 1 {
        body.push_str(
            "\ntheorem converges (t : Nat) : Links.Reaches (start t) := (transfer t).mpr ⟨0,rfl⟩",
        );
        &[
            "input",
            "address",
            "behavior",
            "distinct",
            "joinAt",
            "transfer",
            "sufficient",
            "recursive",
            "converges",
        ]
    } else {
        &[
            "input",
            "address",
            "behavior",
            "distinct",
            "joinAt",
            "transfer",
            "sufficient",
            "recursive",
        ]
    };
    Ok(Design {
        answer: j!({"base":a.to_string(),"depth":d,"endpoint":y.to_string(),"gain_power":r,
        "join":z.to_string(),"target_steps":j,"exponent":e.to_string(),"period":period.to_string()}),
        body,
        claims: claims.to_vec(),
    })
}
