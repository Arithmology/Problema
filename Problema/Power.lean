import Problema.IntegerFamily

namespace Problema

/-- Exact signed powers with an integer base and target. A reciprocal
    requires a product equal to one, so zero can never be its base. -/
def power (m n x : Int) : Prop :=
  if m < 0 then x ^ m.natAbs * n = 1 else x ^ m.natAbs = n

namespace Power

private def eval (x : Int) (d : Nat) : Int :=
  if x = 0 then (if d = 0 then 1 else 0)
  else if x = 1 then 1 else if x = -1 then (-1)^(d%2) else x^d

private theorem eval_eq (x : Int) (d : Nat) : eval x d = x^d := by
  by_cases z : x = 0
  · subst x
    by_cases h : d = 0
    · simp [eval,h]
    · simp [eval,h,Int.zero_pow h]
  by_cases u : x = 1
  · simp [eval,u,Int.one_pow]
  by_cases v : x = -1
  · subst x
    simp only [eval, show (-1 : Int) ≠ 0 by decide, show (-1 : Int) ≠ 1 by decide, ↓reduceIte]
    conv => rhs; rw [Int.neg_pow,Int.one_pow,Int.mul_one]
  simp [eval,z,u,v]

def test (m n x : Int) : Bool :=
  if m < 0 then decide (eval x m.natAbs * n = 1) else decide (eval x m.natAbs = n)

theorem test_spec (m n x : Int) : test m n x = true ↔ power m n x := by
  unfold test power
  split <;> simp [eval_eq]

/-- A nonzero exponent determines a unique candidate magnitude.
    Reciprocals can only be integer units. -/
def Fits (m n : Int) (k : Nat) : Prop :=
  if m < 0 then k = 1 else if m = 0 then k = 0
  else if n = 0 then k = 0 else if n.natAbs.log2 < m.natAbs then k = 1
  else k ^ m.natAbs ≤ n.natAbs ∧ n.natAbs < (k+1) ^ m.natAbs

instance (m n : Int) (k : Nat) : Decidable (Fits m n k) := by
  unfold Fits
  repeat' first | infer_instance | split

private theorem bounds (m n : Int) (k : Nat) (h : Fits m n k) (p : 0 < m) :
    k^m.natAbs ≤ n.natAbs ∧ n.natAbs < (k+1)^m.natAbs := by
  have pos : 0 < m.natAbs := by omega
  simp only [Fits,ite_eq_right (by omega : ¬ m < 0),ite_eq_right (by omega : m ≠ 0)] at h
  split at h
  · subst k n
    simp [Nat.zero_pow pos]
  · rename_i hn
    split at h
    · rename_i big
      subst k
      exact ⟨by rw [Nat.one_pow]; omega, (Nat.log2_lt (Int.natAbs_ne_zero.mpr hn)).mp big⟩
    · exact h

private theorem magnitude (m n x : Int) (k : Nat) (h : Fits m n k)
    (nz : m ≠ 0) (hx : power m n x) : x = (k : Int) ∨ x = -(k : Int) := by
  have pos := Int.natAbs_ne_zero.mpr nz
  rw [← Int.natAbs_eq_natAbs_iff, Int.natAbs_natCast]
  unfold power at hx
  by_cases hn : m < 0
  · simp only [Fits, ite_eq_left hn] at h
    rw [ite_eq_left hn] at hx
    have e := congrArg Int.natAbs hx
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_one] at e
    have p := Nat.eq_one_of_mul_eq_one_right e
    have low : 1 ≤ x.natAbs := by
      by_cases he : x.natAbs = 0
      · rw [he, Nat.zero_pow (by omega)] at p
        contradiction
      omega
    have := Nat.le_self_pow pos x.natAbs
    omega
  · rw [ite_eq_right hn] at hx
    have h := bounds m n k h (by omega)
    rw [← hx, Int.natAbs_pow] at h
    have := (Nat.pow_le_pow_iff_left pos).mp h.1
    have := (Nat.pow_lt_pow_iff_left pos).mp h.2
    omega

def reduced (m n : Int) (k : Nat) (plus minus : Bool) (x : Int) :=
  if m = 0 then n = 1 else
    (x = (k : Int) ∧ plus = true) ∨ (x = -(k : Int) ∧ minus = true)

theorem replay (m n : Int) (k : Nat) (plus minus : Bool)
    (h : Fits m n k) (p : test m n k = plus) (q : test m n (-(k : Int)) = minus) :
    power m n = reduced m n k plus minus := by
  funext x
  apply propext
  subst plus minus
  by_cases hm : m = 0
  · simp [power, reduced, hm, eq_comm]
  simp only [reduced, ite_eq_right hm, test_spec]
  constructor
  · intro hx
    rcases magnitude m n x k h hm hx with e | e
    · exact Or.inl ⟨e, e ▸ hx⟩
    · exact Or.inr ⟨e, e ▸ hx⟩
  · rintro (⟨rfl,hx⟩ | ⟨rfl,hx⟩) <;> exact hx

/-- Bisection retains a closed lower and a strict upper power bound. -/
private def bisect (d n lo hi : Nat) (l : lo^d ≤ n) (u : n < hi^d) (ord : lo < hi) :
    { k : Nat // k^d ≤ n ∧ n < (k+1)^d } :=
  if last : hi = lo+1 then ⟨lo,l,by rwa [← last]⟩
  else
    let mid := (lo+hi)/2
    if ok : mid^d ≤ n then bisect d n mid hi ok u (by omega)
    else bisect d n lo mid l (by omega) (by omega)
termination_by hi-lo
decreasing_by all_goals omega

def root (m n : Int) : {k : Nat // Fits m n k} := by
  unfold Fits
  by_cases neg : m < 0
  · exact ⟨1, by simp [neg]⟩
  by_cases zero : m = 0
  · exact ⟨0, by simp [zero]⟩
  simp only [ite_eq_right neg, ite_eq_right zero]
  by_cases z : n = 0
  · exact ⟨0, by simp [z]⟩
  by_cases large : n.natAbs.log2 < m.natAbs
  · exact ⟨1,by simp [z,large]⟩
  simp only [ite_eq_right z, ite_eq_right large]
  exact bisect m.natAbs n.natAbs 0 (n.natAbs+1)
    (by rw [Nat.zero_pow (by omega)]; omega)
    (by have := Nat.le_self_pow (Int.natAbs_ne_zero.mpr zero) (n.natAbs+1); omega)
    (by omega)

def finite (m n : Int) := (IntSpace.candidates (root m n).val).restrict (test m n)

private theorem finite_exact (m n : Int) (h : ¬ (m = 0 ∧ n = 1)) :
    power m n = (finite m n).holds := by
  funext x
  apply propext
  simp only [finite, Domain.restrict, IntSpace.candidates_exact, test_spec]
  refine ⟨fun hx => ⟨?_,hx⟩,fun ht => ht.2⟩
  have nz : m ≠ 0 := by
    intro e
    simp [power,e] at hx
    exact h ⟨e,hx.symm⟩
  exact magnitude m n x _ (root m n).property nz hx

def space (m n : Int) : IntSpace :=
  if m = 0 ∧ n = 1 then .whole
  else
    let k : Int := (root m n).val
    .bounded (finite m n) (-k) k (by
      intro x hx
      have := (IntSpace.candidates_exact k x).mp hx.1
      have : 0 ≤ k := Int.natCast_nonneg _
      omega)

theorem exact (m n : Int) : power m n = (space m n).holds := by
  unfold space
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    simp [power,IntSpace.holds,funext_iff]
  · exact finite_exact _ _ (by assumption)

theorem upper (m n z : Int) :
    ((∃ x, power m n x) ∧ (∀ x, power m n x → x ≤ z)) ↔
    ¬ (m = 0 ∧ n = 1) ∧ (finite m n).values ≠ [] ∧
      (finite m n).values.all (fun x => decide (x ≤ z)) = true := by
  by_cases h : m = 0 ∧ n = 1
  · obtain ⟨rfl,rfl⟩ := h
    simp [power]
    exact ⟨z+1,by omega⟩
  rw [finite_exact _ _ h, List.all_eq_true]
  simp only [h, not_false_eq_true, true_and, decide_eq_true_eq, ← Domain.mem]
  exact and_congr_left' ⟨by rintro ⟨x,hx⟩ e; simp [e] at hx, List.exists_mem_of_ne_nil _⟩

end Power
end Problema
