import Problema.Core

namespace Problema.Evidence

variable {p : Int → Prop}

theorem two (x y : Int) (h : p x ∧ p y ∧ x ≠ y) : ¬ (Ask.unique p).coherent := by
  rintro ⟨z,_,u⟩
  exact h.2.2 ((u x h.1).trans (u y h.2.1).symm)

theorem no_optimum {f : Int → Int} (h : ∀ x, p x → ∃ y, p y ∧ f y < f x) :
    ¬ (Ask.optimize p f).coherent := by
  rintro ⟨x,hx,best⟩
  obtain ⟨y,hy,lt⟩ := h x hx
  exact (Int.not_lt.mpr (best y hy)) lt

theorem enumerate (l : Int) (n : Nat)
    (h : ∀ x, p x ↔ l ≤ x ∧ x < l + (n : Int)) :
    (Ask.count p).valid (some n) := by
  refine ⟨fun i => l + (i.val : Int), ?_, ?_⟩
  · intro i j he
    dsimp at he
    apply Fin.ext
    omega
  · intro x
    rw [h]
    constructor
    · intro hx
      exact ⟨⟨(x - l).toNat, by omega⟩, by dsimp; omega⟩
    · rintro ⟨i,rfl⟩
      dsimp; omega

theorem pair (l r : Int) (hne : l ≠ r) (h : ∀ x, p x ↔ x = l ∨ x = r) :
    (Ask.count p).valid (some 2) := by
  refine ⟨fun i => if i.val = 0 then l else r, ?_, ?_⟩
  · intro i j he
    dsimp at he
    apply Fin.ext
    split at he <;> split at he <;> omega
  · intro x
    rw [h]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨i, rfl⟩
      dsimp; split <;> simp

theorem ray (a : Int) (h : ∀ x, a ≤ x → p x) : (Ask.count p).valid none := by
  refine ⟨fun i => a + (i : Int), ?_, fun i => h _ (by dsimp; omega)⟩
  intro i j he
  dsimp at he
  omega

theorem reverseRay (a : Int) (h : ∀ x, x ≤ a → p x) : (Ask.count p).valid none := by
  refine ⟨fun i => a - (i : Int), ?_, fun i => h _ (by dsimp; omega)⟩
  intro i j he
  dsimp at he
  omega

theorem escape (a : Int) (h : ∀ x, a ≤ x → p x) :
    (Ask.classify p).valid .unbounded := by
  intro l r
  exact ⟨max a (r+1), h _ (by omega), by omega⟩

theorem reverseEscape (a : Int) (h : ∀ x, x ≤ a → p x) :
    (Ask.classify p).valid .unbounded := by
  intro l r
  exact ⟨min a (l-1), h _ (by omega), by omega⟩

end Problema.Evidence
