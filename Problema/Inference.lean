import Problema.Standard

namespace Problema.Inference

open Estimation

/-- Each model specifies a parameter and the distribution of the same
    observed statistic under that parameter. Labels may repeat. -/
structure Model where
  label : Option Rat
  design : Design

/-- A fixed extremeness score, given the tested label and an observation. -/
abbrev Score := Rat → Rat → Rat
def upper : Score := fun _ x => x
def lower : Score := fun _ x => -x
def twosided : Score := fun θ x => Rat.abs (x - θ)

abbrev Event := Rat → Bool
abbrev Measure := Design → Event → Rat

def event (xs : Table) (p : Event) : Rat :=
  average xs (fun x => if p x then 1 else 0)

def probability : Measure := fun d => event d.samples

/-- The upper tail includes the full mass at every tied score. -/
def pvalue (μ : Measure) (s : Score) (m : Model) (z : Rat) : Rat :=
  let f := s (m.label.getD 0)
  μ m.design fun x => decide (f z ≤ f x)

def reject (μ : Measure) (s : Score) (α : Rat) (m : Model) : Event :=
  fun z => decide (pvalue μ s m z ≤ α)

def power (μ : Measure) (s : Score) (α : Rat) (m a : Model) : Rat :=
  μ a.design (reject μ s α m)

def beta (μ : Measure) (s : Score) (α : Rat) (m a : Model) : Rat :=
  μ a.design fun x => !reject μ s α m x

def confidence (μ : Measure) (s : Score) (α : Rat) (ms : List Model) (z : Rat) :=
  ms.filterMap fun m => if reject μ s α m z then none else m.label

def inside (xs : List Rat) (θ : Rat) : Bool :=
  match xs.min?, xs.max? with
  | some l, some u => decide (l ≤ θ ∧ θ ≤ u)
  | _, _ => false

private theorem mono (xs : Table) (h : 0 < total xs) (p q : Event)
    (imp : ∀ x ∈ xs.map Atom.value, p x → q x) : event xs p ≤ event xs q := by
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (Rat.inv_pos.mpr h))
  clear h
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    simp only [integral,List.map_cons,List.sum_cons]
    apply Rat.le_trans (Rat.add_le_add_right.mpr
      (Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt a.positive)))
    · exact Rat.add_le_add_left.mpr (ih (fun x hx => imp x (by simp [hx])))
    · have hp := imp a.value (by simp)
      cases ha : p a.value <;> cases hb : q a.value <;> simp_all <;> decide

private theorem zero (xs : Table) (p : Event)
    (h : ∀ x ∈ xs.map Atom.value, p x ≠ true) : event xs p = 0 := by
  have w : integral xs (fun x => if p x then 1 else 0) = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [show integral (a :: xs) (fun x => if p x then 1 else 0) =
        a.weight * (if p a.value then 1 else 0) + integral xs (fun x => if p x then 1 else 0)
        from rfl,ih (fun x hx => h x (by simp [hx])),ite_eq_right (h a.value (by simp))]
      simp [Rat.add_zero]
  simp [event,average,w,Rat.div_def]

private theorem partition (xs : Table) (h : 0 < total xs) (p : Event) :
    event xs p + event xs (fun x => !p x) = 1 := by
  have add : integral xs (fun x => if p x then 1 else 0) +
      integral xs (fun x => if !p x then 1 else 0) = total xs := by
    clear h
    induction xs with
    | nil => simp [total,integral,Rat.add_zero]
    | cons a xs ih =>
      simp only [total,integral,List.map_cons,List.sum_cons] at ih ⊢
      cases ha : p a.value <;> simp <;> grind
  unfold event average
  rw [Rat.div_def,Rat.div_def,← Rat.add_mul,add]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_lt h).symm

theorem power_beta (s : Score) (α : Rat) (m a : Model) (h : 0 < total a.design.samples) :
    power probability s α m a + beta probability s α m a = 1 :=
  partition _ h (reject probability s α m)

/-- The least extreme rejected observation bounds the entire rejection
    region by its inclusive tail. No continuity or tie breaking is needed. -/
theorem size_le (s : Score) (α : Rat) (m : Model)
    (h : 0 < total m.design.samples) (ha : 0 ≤ α) :
    power probability s α m m ≤ α := by
  let xs := m.design.samples
  let p := reject probability s α m
  let f := s (m.label.getD 0)
  let scores := ((xs.map Atom.value).filter p).map f
  change event xs p ≤ α
  cases e : scores.min? with
  | none =>
    rw [zero xs p]
    · exact ha
    intro x hx px
    have mem : f x ∈ scores := List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,px⟩,rfl⟩
    rw [List.min?_eq_none_iff.mp e] at mem
    contradiction
  | some t =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    have hz' : pvalue probability s m z ≤ α := of_decide_eq_true (List.mem_filter.mp hz).2
    apply Rat.le_trans _ hz'
    apply mono xs h p (fun x => decide (f z ≤ f x))
    intro x hx px
    exact decide_eq_true (least (f x) (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,px⟩,rfl⟩))

theorem confidence_iff (μ : Measure) (s : Score) (α z θ : Rat) (ms : List Model) :
    θ ∈ confidence μ s α ms z ↔
      ∃ m ∈ ms, m.label = some θ ∧ α < pvalue μ s m z := by
  simp only [confidence,List.mem_filterMap]
  apply exists_congr
  intro m
  by_cases h : pvalue μ s m z ≤ α
  · simp [reject,h,Rat.not_lt.mpr h]
  · simp [reject,h,Rat.not_le.mp h]

/-- Inverting all the tests covers the true label with probability at
    least 1-α, even if several models share that label. -/
theorem coverage (s : Score) (α θ : Rat) (ms : List Model) (m : Model)
    (hm : m ∈ ms) (label : m.label = some θ)
    (h : 0 < total m.design.samples) (ha : 0 ≤ α) :
    1 - α ≤ probability m.design (fun z => decide (θ ∈ confidence probability s α ms z)) := by
  apply Rat.le_trans (b := beta probability s α m m)
  · have eq := power_beta s α m m h
    have le := size_le s α m h ha
    grind
  apply mono _ h
  intro z _ keep
  apply decide_eq_true
  apply (confidence_iff _ _ _ _ _ _).mpr
  exact ⟨m,hm,label,by simpa [reject,Rat.not_le] using keep⟩

theorem interval_coverage (s : Score) (α θ : Rat) (ms : List Model) (m : Model)
    (hm : m ∈ ms) (label : m.label = some θ)
    (h : 0 < total m.design.samples) (ha : 0 ≤ α) :
    1 - α ≤ probability m.design (fun z => inside (confidence probability s α ms z) θ) := by
  apply Rat.le_trans (coverage s α θ ms m hm label h ha)
  apply mono _ h
  intro z _ keep
  have mem := of_decide_eq_true keep
  have ne := List.ne_nil_of_mem mem
  rw [inside,List.min?_eq_some_min ne,List.max?_eq_some_max ne]
  exact decide_eq_true ⟨List.min_le_of_mem mem,List.le_max_of_mem mem⟩

inductive Query where
  | pvalue (null : Nat) (z : Option Rat)
  | reject (null : Nat) (z : Option Rat)
  | size (null : Nat)
  | power (null alternative : Nat)
  | beta (null alternative : Nat)
  | confidence (z : Option Rat)
  | interval (z : Option Rat)

def Query.answers (μ : Measure) (s : Score) (α : Rat) (ms : List Model) :
    Query → List (Option Rat)
  | .pvalue i z => [do return Inference.pvalue μ s (← ms[i]?) (← z)]
  | .reject i z => [do return if Inference.reject μ s α (← ms[i]?) (← z) then 1 else 0]
  | .size i => [ms[i]?.map fun m => Inference.power μ s α m m]
  | .power i j => [do return Inference.power μ s α (← ms[i]?) (← ms[j]?)]
  | .beta i j => [do return Inference.beta μ s α (← ms[i]?) (← ms[j]?)]
  | .confidence z => ((z.map (Inference.confidence μ s α ms)).getD []).map some
  | .interval z =>
    let xs := (z.map (Inference.confidence μ s α ms)).getD []
    [xs.min?,xs.max?]

def answers (μ : Measure) (mass : Design → Rat) (s : Score) (level : Option Rat)
    (ms : List Model) (qs : List Query) :=
  match level with
  | none => []
  | some α =>
    if 0 ≤ α ∧ α ≤ 1 ∧ ms.all (fun m => m.label.isSome && decide (0 < mass m.design)) then
      qs.flatMap (Query.answers μ s α ms)
    else []

/-- The reference integrates indicators over all ordered samples. -/
def reading := answers probability (fun d => total d.samples)

/-- The evaluator filters the grouped statistic and sums only selected masses. -/
def grouped : Measure := fun d p =>
  total (d.run.filter (fun a => p a.value)) / total d.run

theorem grouped_exact : probability = grouped := by
  funext d p
  have aux (xs : Table) :
      integral xs (fun x => if p x then 1 else 0) = total (xs.filter fun a => p a.value) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [total,integral,List.map_cons,List.sum_cons] at ih ⊢
      cases h : p a.value <;> simp [h,ih,Rat.zero_add]
  simp only [probability,event,average,total,d.preserve,grouped]
  rw [aux]
  rfl

def solve := answers grouped (fun d => total d.run)

theorem exact (s : Score) (α : Option Rat) (ms : List Model) (qs : List Query) :
    reading s α ms qs = solve s α ms qs := by
  rw [reading,solve,grouped_exact]
  simp only [total,Design.preserve]

end Problema.Inference

namespace Problema.Standard.Inferences

structure Input where
  score : Inference.Score
  level : Option Rat
  models : List Inference.Model
  queries : List Inference.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (Inference.reading i.score i.level i.models i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Inference.solve i.score i.level i.models i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Inference.exact i.score i.level i.models i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Inferences
