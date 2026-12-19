import Problema.Core

namespace Problema

universe u v

/-- A finite predicate with a complete enumeration and no duplicates. -/
structure Domain (α : Type u) where
  holds : α → Prop
  values : List α
  mem : ∀ x, x ∈ values ↔ holds x
  distinct : values.Nodup

namespace Domain

variable {α : Type u} {β : Type v}

def ofList (xs : List α) (h : xs.Nodup) : Domain α :=
  ⟨(· ∈ xs), xs, fun _ => Iff.rfl, h⟩

def interval (lo hi : Int) : Domain Int where
  holds x := lo ≤ x ∧ x ≤ hi
  values := (List.range (hi - lo + 1).toNat).map fun (i : Nat) => lo + (i : Int)
  mem x := by
    rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      omega
    · intro h
      exact ⟨(x - lo).toNat, List.mem_range.mpr (by omega), by omega⟩
  distinct := by
    refine List.Pairwise.map _ ?_ List.nodup_range
    intro i j ne eq
    have := Int.add_left_cancel eq
    omega

/-- The semantics of a product are componentwise, independent of the enumeration. -/
def product (a : Domain α) (b : Domain β) : Domain (α × β) where
  holds xy := a.holds xy.1 ∧ b.holds xy.2
  values := a.values.flatMap fun x => b.values.map (Prod.mk x)
  mem := by
    rintro ⟨x, y⟩
    simp [List.mem_flatMap, a.mem, b.mem]
  distinct := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      exact List.Pairwise.map _ (fun _ _ h e => h (congrArg Prod.snd e)) b.distinct
    · refine List.Pairwise.imp ?_ a.distinct
      intro x y h p hp q hq eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
      exact h (congrArg Prod.fst eq)

/-- Any executable test can be composed before or after a product. -/
def restrict (d : Domain α) (test : α → Bool) : Domain α where
  holds x := d.holds x ∧ test x = true
  values := d.values.filter test
  mem x := by rw [List.mem_filter, d.mem]
  distinct := List.Pairwise.filter _ d.distinct

variable (d : Domain α)

theorem member (x : α) (h : x ∈ d.values) : d.holds x := (d.mem x).mp h

theorem exists_of_mem (x : α) (h : x ∈ d.values) : (Ask.one d.holds).coherent :=
  ⟨x, d.member x h⟩

theorem empty (h : d.values = []) : ¬ (Ask.one d.holds).coherent := by
  rintro ⟨x, hx⟩
  have := (d.mem x).mpr hx
  simp [h] at this

theorem unique_iff : (Ask.unique d.holds).coherent ↔ d.values.length = 1 := by
  constructor
  · rintro ⟨x, hx, only⟩
    have mem := (d.mem x).mpr hx
    have same : ∀ y ∈ d.values, y = x := fun y hy => only y (d.member y hy)
    have nd := d.distinct
    match h : d.values with
    | [] => simp [h] at mem
    | [_] => rfl
    | y :: z :: zs =>
      rw [h] at same nd
      have eq := (same y (by simp)).trans (same z (by simp)).symm
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))
  · intro h
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h
    refine ⟨x, d.member x (by simp [hx]), ?_⟩
    intro y hy
    simpa [hx] using (d.mem y).mpr hy

theorem all (ys : List α) (h : d.values = ys) :
    (Ask.all d.holds).valid (· ∈ ys) :=
  fun x => h ▸ d.mem x

theorem incorrect (ys : List α) (x : α) (h : ¬ (x ∈ ys ↔ x ∈ d.values)) :
    ¬ (Ask.all d.holds).valid (· ∈ ys) :=
  fun valid => h ((valid x).trans (d.mem x).symm)

/-- Every domain here is finite, including domains without an order. -/
def classify (p : α → Prop) : Problem Ask.Shape :=
  ⟨True, fun
    | .empty => ¬ (Ask.one p).coherent
    | .singleton => (Ask.unique p).coherent
    | .boundedMany => ∃ x y, p x ∧ p y ∧ x ≠ y
    | .unbounded => False⟩

theorem many (x y : α) (hx : x ∈ d.values) (hy : y ∈ d.values) (hne : x ≠ y) :
    (classify d.holds).valid .boundedMany :=
  ⟨x, y, d.member x hx, d.member y hy, hne⟩

theorem nonunique (h : (classify d.holds).valid .boundedMany) : ¬ (Ask.unique d.holds).coherent := by
  obtain ⟨x, y, hx, hy, ne⟩ := h
  rintro ⟨z, _, only⟩
  exact ne ((only x hx).trans (only y hy).symm)

theorem count (n : Nat) (h : d.values.length = n) :
    (Ask.count d.holds).valid (some n) := by
  subst n
  refine ⟨d.values.get, ?_, ?_⟩
  · intro i j he
    exact Fin.ext (d.distinct.eq_of_getElem_eq i.isLt j.isLt he)
  · intro x
    rw [← d.mem, List.mem_iff_get]

theorem optimal (cost : α → Int) (x : α) (hx : x ∈ d.values)
    (best : d.values.all (fun y => decide (cost x ≤ cost y)) = true) :
    (Ask.optimize d.holds cost).valid x :=
  ⟨d.member x hx, fun y hy => of_decide_eq_true
    (List.all_eq_true.mp best y ((d.mem y).mpr hy))⟩

theorem no_optimum (cost : α → Int) (h : d.values = []) :
    ¬ (Ask.optimize d.holds cost).coherent := by
  rintro ⟨x, hx, _⟩
  exact d.empty h ⟨x, hx⟩

theorem universal (test : α → Bool) (h : d.values.all test = true) :
    ∀ x, d.holds x → test x = true :=
  fun x hx => List.all_eq_true.mp h x ((d.mem x).mpr hx)

theorem counter (test : α → Bool) (x : α) (hx : x ∈ d.values) (bad : test x = false) :
    ¬ ∀ y, d.holds y → test y = true := by
  intro h
  have := h x (d.member x hx)
  simp [bad] at this

end Domain
end Problema
