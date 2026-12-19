import Problema.Fidelity
import Problema.Linear
import Problema.Square
import Problema.Evidence

namespace Problema

variable {X A : Type}

/-- An empty feasible set is an observation, even for a coherent question. -/
def Coverage (p : X → Prop) : Option X → Prop
  | none => ¬ ∃ x, p x
  | some x => p x

/-- A negative outcome refutes the promise. A positive one carries both proofs. -/
def Resolved (p : Problem A) : Option A → Prop
  | none => ¬ p.coherent
  | some a => Certified p a

structure Decision (p : Problem A) where
  value : Option A
  checked : Resolved p value

theorem Decision.coverage {p : X → Prop} (d : Decision (Ask.one p)) :
    Coverage p d.value := by
  obtain ⟨_ | x, h⟩ := d
  · exact h
  · exact (show Certified (Ask.one p) x from h).validity

/-- A family may mix empty sets, successful questions and broken promises.
    All outcomes must agree with the reference, including negative ones. -/
theorem family_checked {ref impl : Meaning X A} {p : Problem A}
    (h : Faithful ref impl p) {hit : Option X} {result : Option A}
    (c : Coverage impl.feasible hit) (r : Resolved p result) :
    Coverage ref.feasible hit ∧ Resolved ref.problem result := by
  rw [h.transfer, h.agree]
  exact ⟨c, r⟩

namespace Domain

variable (d : Domain X)

def choose : Decision (Ask.one d.holds) :=
  if h : d.values = [] then ⟨none, d.empty h⟩ else
    let x := d.values.head h
    have hx : d.holds x := d.member x (List.head_mem h)
    ⟨some x, show Certified _ x from ⟨⟨x, hx⟩, hx⟩⟩

def single : Decision (Ask.unique d.holds) :=
  if h : d.values.length = 1 then
    let x := d.values.head (by intro he; simp [he] at h)
    ⟨some x, show Certified _ x from
      ⟨d.unique_iff.mpr h, d.member x (List.head_mem _)⟩⟩
  else ⟨none, show ¬ (Ask.unique d.holds).coherent from fun he => h (d.unique_iff.mp he)⟩

def enumerate : Decision (Ask.all d.holds) :=
  ⟨some (· ∈ d.values), show Certified (Ask.all d.holds) _ from
    ⟨trivial, d.all d.values rfl⟩⟩

def cardinality : Decision (Ask.count d.holds) :=
  ⟨some (some d.values.length), show Certified (Ask.count d.holds) _ from
    ⟨trivial, d.count _ rfl⟩⟩

def checkAll (test : X → Bool) :
    Decision (Ask.prove (∀ x, d.holds x → test x = true)) :=
  if h : d.values.all test = true then
    ⟨some (), show Certified (Ask.prove _) () from ⟨d.universal test h, d.universal test h⟩⟩
  else
    ⟨none, show ¬ (∀ x, d.holds x → test x = true) from
      fun ht => h (List.all_eq_true.mpr fun x hx => ht x (d.member x hx))⟩

def shape : Decision (classify d.holds) :=
  match h : d.values with
  | [] => ⟨some .empty, show Certified (classify d.holds) .empty from ⟨trivial, d.empty h⟩⟩
  | [_] => ⟨some .singleton, show Certified (classify d.holds) .singleton from
      ⟨trivial, d.unique_iff.mpr (by rw [h]; rfl)⟩⟩
  | x :: y :: _ =>
    have ne : x ≠ y := by
      have nd := d.distinct
      rw [h, List.nodup_cons] at nd
      exact fun he => nd.1 (by simp [he])
    ⟨some .boundedMany, show Certified (classify d.holds) .boundedMany from
      ⟨trivial, d.many x y (by simp [h]) (by simp [h]) ne⟩⟩

/-- A single pass retaining an earlier minimizer on ties. -/
def best (f : X → Int) (x : X) : List X → X
  | [] => x
  | y :: ys => best f (if f x ≤ f y then x else y) ys

theorem best_spec (f : X → Int) (xs : List X) (x : X) :
    best f x xs ∈ x :: xs ∧ ∀ z ∈ x :: xs, f (best f x xs) ≤ f z := by
  induction xs generalizing x with
  | nil => simp [best]
  | cons y ys ih =>
    rw [best]
    split
    · obtain ⟨hm, hl⟩ := ih x
      simp only [List.mem_cons] at *
      refine ⟨hm.imp_right Or.inr, ?_⟩
      rintro z (rfl | rfl | hz)
      · exact hl _ (.inl rfl)
      · exact Int.le_trans (hl _ (.inl rfl)) (by assumption)
      · exact hl _ (.inr hz)
    · obtain ⟨hm, hl⟩ := ih y
      simp only [List.mem_cons] at *
      refine ⟨Or.inr hm, ?_⟩
      rintro z (rfl | hz)
      · exact Int.le_trans (hl _ (.inl rfl)) (by omega)
      · exact hl _ hz

def optimum (f : X → Int) : Decision (Ask.optimize d.holds f) :=
  match h : d.values with
  | [] => ⟨none, d.no_optimum f h⟩
  | x :: xs =>
    let y := best f x xs
    have hy : (Ask.optimize d.holds f).valid y := by
      obtain ⟨hm, hl⟩ := best_spec f xs x
      refine ⟨d.member y (by rw [h]; exact hm), fun z hz => hl z ?_⟩
      rw [← h]
      exact (d.mem z).mpr hz
    ⟨some y, show Certified (Ask.optimize d.holds f) y from ⟨⟨y, hy⟩, hy⟩⟩

end Domain

/-- The parameterized evaluator must solve exactly the contract under review.
    Projecting the two values erases proofs and retains executable decisions. -/
structure Evaluation (X A : Type) where
  compiled : Meaning X A
  target : Problem A
  support : Decision (Ask.one compiled.feasible)
  answer : Decision target

/-- This predicate selects exactly the parameters with both an attainable
    premise and a successful answer. A vacuous proof alone cannot pass. -/
theorem covered_iff {p : X → Prop} {q : Problem A} {hit : Option X} {result : Option A}
    (h : Coverage p hit ∧ Resolved q result) :
    (hit.isSome ∧ result.isSome) ↔ ((∃ x, p x) ∧ q.coherent) := by
  obtain ⟨c, r⟩ := h
  have hc : hit.isSome ↔ ∃ x, p x := by
    cases hit with
    | none => simp [show ¬ ∃ x, p x from c]
    | some x => simp [show ∃ x, p x from ⟨x, c⟩]
  have hr : result.isSome ↔ q.coherent := by
    cases result with
    | none => simp [show ¬ q.coherent from r]
    | some a => simp [(show Certified q a from r).coherence]
  rw [hc, hr]

end Problema
