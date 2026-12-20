import Problema.Counting
import Problema.Square

namespace Problema.Arithmetic
open Counting

theorem zero {X : Type} {p : X → Prop} (h : (Ask.count p).valid (some 0)) :
    ¬ (Ask.one p).coherent := by
  obtain ⟨_,_,spec⟩ := h
  rintro ⟨x,hx⟩
  obtain ⟨i,_⟩ := (spec x).mp hx
  exact Fin.elim0 i

theorem interval (lo hi : Int) :
    (Ask.count (fun x => (lo ≤ x ∧ x ≤ hi) ∧ true = true)).valid
      (some (hi-lo+1).toNat) := by
  let d := Domain.interval lo hi
  have h : Size d.holds (hi-lo+1).toNat :=
    ⟨d.values,d.distinct,d.mem,by simp [d,Domain.interval]⟩
  exact (h.congr (by intro x; simp [d,Domain.interval])).valid

/-- Cover a translated triangle with disjoint columns. Removing its first
    column leaves the previous triangle, shifted by one. -/
def region (a b c : Int) (z : Int × Int) :=
  a ≤ z.1 ∧ b ≤ z.2 ∧ z.1 + z.2 ≤ c

private theorem columns (b c : Int) (m : Nat) (a : Int)
    (len : (c-a-b+1).toNat = m) : Size (region a b c) (m*(m+1)/2) := by
  induction m generalizing a with
  | zero =>
    exact Counting.empty (by intro z; unfold region; omega)
  | succ k ih =>
    let d := Domain.interval b (c-a)
    have h : Size d.holds (k+1) :=
      ⟨d.values,d.distinct,d.mem,by simp [d,Domain.interval]; omega⟩
    have col : Size (fun z : Int × Int => z.1 = a ∧ b ≤ z.2 ∧ z.2 ≤ c-a) (k+1) := by
      apply h.image (fun i => (a,i)) Prod.snd (by simp)
      rintro ⟨x,y⟩
      simp only [d,Domain.interval,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,h⟩; exact ⟨y,h,rfl,rfl⟩
      · rintro ⟨_,h,rfl,rfl⟩; exact ⟨rfl,h⟩
    have next := ih (a+1) (by omega)
    have add := col.add next (by intro z h; unfold region; omega)
    rw [show (k+1)*(k+1+1)/2 = (k+1) + k*(k+1)/2 from by
      have : (k+1)*(k+1+1) = 2*(k+1)+k*(k+1) := by grind
      omega]
    apply add.congr
    intro z
    unfold region
    omega

theorem triangle (a b c : Int) :
    let m := (c-a-b+1).toNat
    (Ask.count (region a b c)).valid (some (m*(m+1)/2)) :=
  (columns b c _ a rfl).valid

/-- Completing the square remains reversible for either sign of a. -/
theorem completeSquare (a b c x : Int) (ha : a ≠ 0) :
    a*x*x + b*x + c = 0 ↔ square (b*b - 4*a*c) (2*a*x+b) := by
  unfold square
  have e : (2*a*x+b)*(2*a*x+b)-(b*b-4*a*c) = 4*a*(a*x*x+b*x+c) := by grind
  conv => rhs; rw [← Int.sub_eq_zero, e, Int.mul_eq_zero]
  have : 4*a ≠ 0 := by omega
  simp [this]

end Problema.Arithmetic
