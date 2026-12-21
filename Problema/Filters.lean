import Problema.Pages

namespace Problema.Links

open Problema.Collatz

/-- All starts that still need attention after a quantitative mask. -/
def Survives (d n : Nat) := n % 2^(82*d) ∈ remaining (41*d)

theorem masked (d : Nat) (hp : 0 < d) :
    Dependency.Method (fun n => 0 < n) id Reaches (fun n => 1 < n ∧ ¬ Survives d n) := by
  intro n _ missed ih
  have drop : Drops n (164*d) :=
    Classical.byContradiction fun no => missed.2 (mask d n missed.1 no hp)
  obtain ⟨k,_,pos,lt⟩ := drop
  obtain ⟨j,hj⟩ := ih _ pos lt
  have shift (i : Nat) : orbit n (k+i) = orbit (orbit n k) i := by
    induction i with
    | zero => rfl
    | succ i e => rw [Nat.add_succ,orbit,e]; rfl
  exact ⟨k+j,(shift j).trans hj⟩

variable {s i : Nat}

/-- A finite parameter grid, a single precision, or all precisions
    simultaneously. No assumption of independence between tests. -/
theorem Page.scales (p : Page Links.collatz s ⟨2,1⟩ i) (precision : Nat → Prop)
    (positive : ∀ d, precision d → 0 < d) :
    (∀ n, 0 < n → Reaches n) ↔
      ∀ n, p.Left n → (∀ d, precision d → Survives d n) → Reaches n := by
  have m := Dependency.Method.family (I := Subtype precision)
    (hit := fun d n => 1 < n ∧ ¬ Survives d.val n)
    (fun d => masked d.val (positive d.val d.property))
  have a := (method p.full.lemmas collatz_invariant).union m
  rw [a.reduce]
  constructor
  · intro h n left ok
    obtain ⟨hn,no⟩ := (p.exact n).mp left
    apply h n (by omega)
    rintro (used|⟨d,_,miss⟩)
    · exact no used
    exact miss (ok d.val d.property)
  intro h n pos outside
  by_cases one : n = 1
  · exact ⟨0,one⟩
  apply h n ((p.exact n).mpr ⟨by omega,fun u => outside (.inl u)⟩)
  intro d hd
  exact Classical.byContradiction fun miss =>
    outside (.inr ⟨⟨d,hd⟩,by omega,miss⟩)

/-- The quantitative bound improves by the exact surviving share of an
    odd-period page. The denominator refers to the larger product block. -/
theorem Page.precision_bound (p : Page Links.collatz s ⟨2,1⟩ i)
    (oddPeriod : s%2 = 1) (d start : Nat) (xs : List Nat) (nd : xs.Nodup)
    (live : ∀ n ∈ xs, start ≤ n ∧ n < start+s*2^(82*d) ∧ p.Left n ∧ Survives d n) :
    xs.length*10^d ≤ i*2^(82*d) := by
  have cop : Nat.Coprime 2 s := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,oddPeriod];simp
  have le : xs.length ≤ p.tree.todo.length*(remaining (41*d)).length := by
    apply product_bound (cop.pow_left (82*d)).symm start xs nd
    intro n hn
    obtain ⟨lo,hi,h,m⟩ := live n hn
    exact ⟨lo,hi,h,n%2^(82*d),m,n/2^(82*d),(Nat.mod_add_div _ _).symm⟩
  rw [p.count] at le
  have h := Nat.mul_le_mul_right (10^d) le
  rw [Nat.mul_assoc] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left i (decimal d))

end Problema.Links
