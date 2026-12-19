import Problema.Sets

namespace Problema.Coloring
open Sets

variable {v k : Nat}

/-- The graph of a total function. Neither axis needs to be inhabited. -/
def paint (f : Fin v → Fin k) : Grid v k := fun i c => decide (f i = c)

theorem paint_injective : Function.Injective (@paint v k) := by
  intro f g h
  funext i
  have eq := congrFun (congrFun h i) (g i)
  simpa [paint] using eq

def clear : {k : Nat} → (Fin k → Bool) → Bool
  | 0, _ => true
  | _+1, r => bif r 0 then false else clear (fun j => r j.succ)

theorem clear_iff (r : Fin k → Bool) : clear r = true ↔ ∀ j, r j = false := by
  induction k with
  | zero => simp [clear]
  | succ k ih =>
    rw [clear, Fin.forall_fin_succ]
    cases r 0 <;> simp [ih]

/-- After the first selected color, every remaining bit must be clear. -/
def single : {k : Nat} → (Fin k → Bool) → Bool
  | 0, _ => false
  | _+1, r => bif r 0 then clear (fun j => r j.succ)
              else single (fun j => r j.succ)

theorem single_iff (r : Fin k → Bool) :
    single r = true ↔ ∃ c, ∀ j, r j = decide (c = j) := by
  induction k with
  | zero => simp [single]
  | succ k ih =>
    rw [single, Fin.exists_fin_succ]
    cases h : r 0 <;> simp [clear_iff, ih, Fin.forall_fin_succ, h,
      Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

def total (a : Grid v k) := every (fun i => single (a i))

/-- Finite choice by construction, including the empty index type. -/
theorem collect {X : Type} {p : Fin v → X → Prop} (h : ∀ i, ∃ x, p i x) :
    ∃ f : Fin v → X, ∀ i, p i (f i) := by
  induction v with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ v ih =>
    obtain ⟨x,hx⟩ := h 0
    obtain ⟨f,hf⟩ := ih (p := fun i => p i.succ) (fun i => h i.succ)
    refine ⟨Fin.cases x f, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact hf i

theorem total_iff (a : Grid v k) : total a = true ↔ ∃ f, paint f = a := by
  simp only [total, every_iff, single_iff]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := collect h
    exact ⟨f, funext fun i => (funext (hf i)).symm⟩
  · rintro ⟨f, rfl⟩ i
    exact ⟨f i, fun _ => rfl⟩

/-- One oriented edge suffices to enforce inequality in both directions. -/
def Proper (g : Grid v v) (f : Fin v → Fin k) : Prop :=
  ∀ i j, g i j = true → f i ≠ f j

def compatible (a : Grid v k) (i j : Fin v) :=
  every fun c => bif a i c then (bif a j c then false else true) else true

theorem compatible_iff (f : Fin v → Fin k) (i j : Fin v) :
    compatible (paint f) i j = true ↔ f i ≠ f j := by
  rw [compatible, every_iff]
  constructor
  · intro ok h
    simpa [paint, h] using ok (f j)
  · intro h c
    by_cases e : f i = c
    · subst c
      simp [paint, Ne.symm h]
    · simp [paint, e]

/-- Interleave vertex and edge checks to keep nearby decisions together. -/
def check (a : Grid v k) (g : Grid v v) :=
  every fun i => bif single (a i) then
    every (fun j => bif g i j then compatible a i j else true)
    else false

theorem check_iff (a : Grid v k) (g : Grid v v) :
    check a g = true ↔ ∃ f, Proper g f ∧ paint f = a := by
  simp only [check, every_iff]
  constructor
  · intro ok
    have h : total a = true := by
      apply (every_iff _).mpr
      intro i
      specialize ok i
      cases e : single (a i) <;> simp_all
    obtain ⟨f,rfl⟩ := (total_iff _).mp h
    refine ⟨f, ?_, rfl⟩
    intro i j edge
    have hi := ok i
    rw [(every_iff _).mp h i] at hi
    exact (compatible_iff _ _ _).mp (by simpa [edge] using (every_iff _).mp hi j)
  · rintro ⟨f,h,rfl⟩ i
    have ht := (total_iff (paint f)).mpr ⟨f,rfl⟩
    rw [(every_iff _).mp ht i]
    apply (every_iff _).mpr
    intro j
    cases e : g i j
    · rfl
    · exact (compatible_iff _ _ _).mpr (h i j e)

theorem check_paint (f : Fin v → Fin k) (g : Grid v v) :
    check (paint f) g = true ↔ Proper g f := by
  rw [check_iff]
  exact ⟨fun ⟨_,h,e⟩ => paint_injective e ▸ h, fun h => ⟨f,h,rfl⟩⟩

/-- A table and its underlying function contribute the same multiplicity,
    even with arbitrary side constraints and an empty palette. -/
theorem count_iff (g : Grid v v) (p : Grid v k → Prop) (n : Nat) :
    (Ask.count (fun f => Proper g f ∧ p (paint f))).valid (some n) ↔
    (Ask.count (fun a => check a g = true ∧ p a)).valid (some n) := by
  constructor
  · rintro ⟨s,inj,mem⟩
    refine ⟨fun i => paint (s i), fun _ _ e => inj (paint_injective e), ?_⟩
    intro a
    constructor
    · rintro ⟨ok,h⟩
      obtain ⟨f,hf,rfl⟩ := (check_iff _ _).mp ok
      obtain ⟨i,rfl⟩ := (mem f).mp ⟨hf,h⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨hf,h⟩ := (mem (s i)).mpr ⟨i,rfl⟩
      exact ⟨(check_paint _ _).mpr hf,h⟩
  · rintro ⟨s,inj,mem⟩
    obtain ⟨f,hf⟩ := collect (fun i =>
      (check_iff _ _).mp ((mem (s i)).mpr ⟨i,rfl⟩).1)
    refine ⟨f, ?_, ?_⟩
    · intro i j e
      apply inj
      rw [← (hf i).2, ← (hf j).2, e]
    · intro x
      simpa only [check_paint, ← show ∀ i, paint (f i) = s i from fun i => (hf i).2,
        paint_injective.eq_iff] using mem (paint x)

/-- Enumerate functions directly. A new vertex chooses a color independently
    of the smaller function, with exactly one decomposition per assignment. -/
def functions (k : Nat) : (v : Nat) →
    { d : Domain (Fin v → Fin k) // ∀ f, d.holds f }
  | 0 => ⟨{
      holds _ := True
      values := [Fin.elim0]
      mem := fun f => by simp [show f = Fin.elim0 from funext fun i => Fin.elim0 i]
      distinct := by simp }, fun _ => trivial⟩
  | v+1 =>
    let colors : Domain (Fin k) := ⟨fun _ => True, List.finRange k,
      fun i => iff_true_intro (List.mem_finRange i), List.nodup_finRange k⟩
    let tail := functions k v
    let d := colors.product tail.val
    let cons := fun p : Fin k × (Fin v → Fin k) => Fin.cases p.1 p.2
    ⟨{holds _ := True
      values := d.values.map cons
      mem := by
        intro f
        rw [List.mem_map]
        refine ⟨fun _ => trivial, fun _ => ⟨(f 0, fun i => f i.succ), ?_, ?_⟩⟩
        · apply (d.mem _).mpr
          exact ⟨trivial, tail.property _⟩
        · funext i
          cases i using Fin.cases <;> rfl
      distinct := by
        refine List.Pairwise.map _ ?_ d.distinct
        intro x y ne eq
        exact ne (Prod.ext (congrFun eq 0) (funext fun i => congrFun eq i.succ)) }, fun _ => trivial⟩

end Problema.Coloring
