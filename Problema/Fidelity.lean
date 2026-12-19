import Problema.Finite

/- Fidelity compares the ingredients of a question before solving it. In particular,
   two predicates of equal cardinality do not make the same counting problem. -/
namespace Problema

/-- Classify arbitrary integer tuples by exact cardinality, including infinity. -/
def cardinalShape : Option Nat → Ask.Shape
  | none => .unbounded
  | some 0 => .empty
  | some 1 => .singleton
  | some _ => .boundedMany

def classifySize {X : Type} (p : X → Prop) : Problem Ask.Shape :=
  ⟨True, fun s => ∃ c, (Ask.count p).valid c ∧ cardinalShape c = s⟩

/-- Keep question roles explicit, including the direction and original objective. -/
inductive Question : Type → Type → Type 1 where
  | one {X : Type} : Question X X
  | unique {X : Type} : Question X X
  | all {X : Type} : Question X (X → Prop)
  | count {X : Type} : Question X (Option Nat)
  | min {X : Type} (cost : X → Int) : Question X X
  | max {X : Type} (cost : X → Int) : Question X X
  | prove {X : Type} (claim : X → Prop) : Question X Unit
  | classify {X : Type} : Question X Ask.Shape
  | classifySize {X : Type} : Question X Ask.Shape
  | classifyInt : Question Int Ask.Shape

variable {X A : Type}

def Question.apply : Question X A → (X → Prop) → Problem A
  | .one, p => Ask.one p
  | .unique, p => Ask.unique p
  | .all, p => Ask.all p
  | .count, p => Ask.count p
  | .min f, p => Ask.optimize p f
  | .max f, p => Ask.optimize p (fun x => -(f x))
  | .prove test, p => Ask.prove (∀ x, p x → test x)
  | .classify, p => Domain.classify p
  | .classifySize, p => Problema.classifySize p
  | .classifyInt, p => Ask.classify p

structure Meaning (X A : Type) where
  scope : Option (X → Prop)
  rule : X → Prop
  question : Question X A

def Meaning.feasible (s : Meaning X A) : X → Prop :=
  match s.scope with
  | none => s.rule
  | some domain => fun x => domain x ∧ s.rule x

/-- Pointwise observations for checked counterexamples between two readings. -/
def Meaning.inScope (s : Meaning X A) (x : X) : Prop :=
  match s.scope with
  | none => True
  | some domain => domain x

def Question.costs (x : X) (v : Int) : Question X A → Prop
  | .min f | .max f => f x = v
  | _ => False

def Question.asserts (x : X) : Question X A → Prop
  | .prove test => test x
  | _ => False

def Meaning.problem (s : Meaning X A) := s.question.apply s.feasible

/-- Check the same coordinates before quantification, then bind the result to
    the exact contract used by both solution judgments. -/
structure Faithful (reference compiled : Meaning X A) (target : Problem A) : Prop where
  scope : reference.scope = compiled.scope
  rule : reference.rule = compiled.rule
  question : reference.question = compiled.question
  target_eq : compiled.problem = target

structure Released (reference compiled : Meaning X A) (target : Problem A) (a : A) : Prop where
  fidelity : Faithful reference compiled target
  coherence : target.coherent
  validity : target.valid a

variable {ref impl : Meaning X A} {p : Problem A}

theorem Faithful.agree (h : Faithful ref impl p) : ref = impl := by
  cases ref
  cases impl
  have ⟨hs, hr, hq, _⟩ := h
  dsimp at hs hr hq
  rw [hs, hr, hq]

theorem Faithful.transfer (h : Faithful ref impl p) : ref.problem = p :=
  (congrArg Meaning.problem h.agree).trans h.target_eq

theorem release_faithful {a : A} (h : Released ref impl p a) :
    Certified ref.problem a :=
  h.fidelity.transfer.symm ▸ (show Certified p a from ⟨h.coherence, h.validity⟩)

end Problema
