import Problema.Family

namespace Problema.Dependency

/- A method may use any number of premises. The rank decreases on actual
   instances, even when two parameter families refer back to one another. -/
variable {X : Type} {P D E H : X → Prop} {rank : X → Nat}

def Method (D : X → Prop) (rank : X → Nat) (P H : X → Prop) :=
  ∀ x, D x → H x → (∀ y, D y → rank y < rank x → P y) → P x

theorem Method.union (a : Method D rank P H) (b : Method D rank P E) :
    Method D rank P (fun x => H x ∨ E x) := by
  intro x dx h ih
  exact h.elim (fun h => a x dx h ih) (fun h => b x dx h ih)

/-- Any collection of methods can be applied simultaneously when every
    member decreases the same rank, even for an infinite index type. -/
theorem Method.family {I : Type} {hit : I → X → Prop}
    (ok : ∀ i, Method D rank P (hit i)) :
    Method D rank P (fun x => ∃ i, hit i x) := by
  rintro x dx ⟨i,h⟩ ih
  exact ok i x dx h ih

theorem Method.reduce (a : Method D rank P H) :
    (∀ x, D x → P x) ↔ ∀ x, D x → ¬ H x → P x := by
  refine ⟨fun h x dx _ => h x dx,fun rest x dx => ?_⟩
  suffices ∀ k, ∀ y, rank y = k → D y → P y from this _ x rfl dx
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y eq dy
    by_cases h : H y
    · exact a y dy h fun z dz lt => ih _ (by omega) z rfl dz
    exact rest y dy h

theorem Method.counterexample (a : Method D rank P H) (fail : ∃ x, D x ∧ ¬ P x) :
    ∃ x, D x ∧ ¬ H x ∧ ¬ P x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨x,dx,nx⟩ := fail
  exact nx (a.reduce.mpr (fun y dy ny =>
    Classical.byContradiction fun bad => h ⟨y,dy,ny,bad⟩) x dx)

/-- Minimum obligations relative to the available methods. A strategy may
    only omit a case when it supplies an applicable method for that case. -/
theorem minimum (D H keep : X → Prop) :
    (∀ x, D x → keep x ∨ H x) ↔ ∀ x, D x → ¬ H x → keep x := by
  refine ⟨fun cover x dx h => (cover x dx).resolve_right h,fun needed x dx => ?_⟩
  by_cases h : H x
  · exact .inr h
  exact .inl (needed x dx h)

/-- A sufficient way to rule out an entire family of bounded methods. -/
theorem obstruction {A : Type} {works : A → X → Prop}
    (witness : ∀ a, ∃ x, D x ∧ ¬ works a x) :
    Coverage (fun a => ∀ x, D x → works a x) none := by
  rintro ⟨a,h⟩
  obtain ⟨x,dx,bad⟩ := witness a
  exact bad (h x dx)

end Problema.Dependency
