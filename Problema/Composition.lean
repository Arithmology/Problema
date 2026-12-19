import Problema.Reduction

/- Level 4 quantifies over inputs and questions. Level 5 additionally
   quantifies over finite, type-changing programs of reversible designs. -/
namespace Problema.Standard

variable {X Y Z : Type}

inductive Role where
  | one | unique | all | count | min | max | prove | classify
  deriving DecidableEq, Repr

def Response (X : Type) : Role → Type
  | .one | .unique | .min | .max => X
  | .all => X → Prop
  | .count => Option Nat
  | .prove => Unit
  | .classify => Ask.Shape

inductive Classification : Type → Type 1 where
  | finite {T : Type} : Classification T
  | integer : Classification Int
  | size {T : Type} : Classification T

def Classification.question : Classification X → Question X Ask.Shape
  | .finite => .classify
  | .integer => .classifyInt
  | .size => .classifySize

structure Spec (X : Type) where
  scope : Option (X → Prop)
  rule : X → Prop
  cost : X → Int
  claim : X → Prop
  kind : Classification X

namespace Spec

variable (s : Spec X)

def ask : (r : Role) → Question X (Response X r)
  | .one => .one
  | .unique => .unique
  | .all => .all
  | .count => .count
  | .min => .min s.cost
  | .max => .max s.cost
  | .prove => .prove s.claim
  | .classify => s.kind.question

def read (r : Role) : Meaning X (Response X r) := ⟨s.scope, s.rule, s.ask r⟩
def feasible : X → Prop := (s.read .one).feasible

end Spec

structure Answers (s : Spec X) where
  one : Decision (Ask.one s.feasible)
  unique : Decision (Ask.unique s.feasible)
  all : Decision (Ask.all s.feasible)
  count : Decision (Ask.count s.feasible)
  min : Decision (Ask.optimize s.feasible s.cost)
  max : Decision (Ask.optimize s.feasible (fun x => -s.cost x))
  prove : Decision (Ask.prove (∀ x, s.feasible x → s.claim x))
  classify : Decision (s.kind.question.apply s.feasible)

structure Engine (X : Type) where
  model : Spec X
  answers : Answers model

def Engine.run (e : Engine X) (r : Role) : Evaluation X (Response X r) :=
  ⟨e.model.read r, (e.model.read r).problem, e.answers.one, match r with
    | .one => e.answers.one
    | .unique => e.answers.unique
    | .all => e.answers.all
    | .count => e.answers.count
    | .min => e.answers.min
    | .max => e.answers.max
    | .prove => e.answers.prove
    | .classify => e.answers.classify⟩

def Verified (s : Spec X) (e : Engine X) : Prop :=
  ∀ r, let v := e.run r
       let ref := s.read r
       Faithful ref v.compiled v.target ∧
       Coverage ref.feasible v.support.value ∧ Resolved ref.problem v.answer.value ∧
       ((v.support.value.isSome ∧ v.answer.value.isSome) ↔
         ((∃ x, ref.feasible x) ∧ ref.problem.coherent))

theorem verified {s : Spec X} {e : Engine X} (eq : s = e.model) : Verified s e := by
  subst s
  intro r
  let v := e.run r
  have faithful : Faithful (e.model.read r) v.compiled v.target := ⟨rfl,rfl,rfl,rfl⟩
  have checks := family_checked faithful v.support.coverage v.answer.checked
  exact ⟨faithful, checks.1, checks.2, covered_iff checks⟩

/-- A design may add redundant coordinates. Its inverse must recover every
    original row, while an image equation excludes spurious new rows. -/
structure Change (X Y : Type) where
  up : X → Y
  down : Y → X
  cancel : ∀ x, down (up x) = x

namespace Change

def shift (k : Int) : Change Int Int :=
  ⟨(· + k), (· - k), fun _ => by omega⟩

def reflect (k : Int) : Change Int Int :=
  ⟨(k - ·), (k - ·), fun _ => by omega⟩

def define (f : X → Y) : Change X (X × Y) :=
  ⟨fun x => (x,f x), Prod.fst, fun _ => rfl⟩

def first (c : Change X Y) : Change (X × Z) (Y × Z) :=
  ⟨fun x => (c.up x.1,x.2), fun y => (c.down y.1,y.2), fun x => by simp [c.cancel]⟩

def swap : Change (X × Y) (Y × X) := ⟨Prod.swap, Prod.swap, fun _ => rfl⟩

def shear (f : X → Int) : Change (X × Int) (X × Int) :=
  ⟨fun x => (x.1,x.2 + f x.1), fun x => (x.1,x.2 - f x.1), fun x => by simp⟩

variable (c : Change X Y) (s : Spec X)

def design : Spec Y where
  scope := s.scope.map fun d => d ∘ c.down
  rule y := s.rule (c.down y) ∧ c.up (c.down y) = y
  cost := s.cost ∘ c.down
  claim := s.claim ∘ c.down
  kind := .size

theorem feasible (y : Y) :
    (c.design s).feasible y ↔ s.feasible (c.down y) ∧ c.up (c.down y) = y := by
  cases h : s.scope <;> simp [Spec.feasible, Spec.read, design, Meaning.feasible, h, and_assoc]

def link : Reduction s.feasible (c.design s).feasible :=
  ⟨c.up, c.down, fun x => by rw [c.feasible, c.cancel]; simp,
    fun y hy => ((c.feasible s y).mp hy).2⟩

theorem cost (x) : (c.design s).cost ((c.link s).forward x) = s.cost x :=
  congrArg s.cost (c.cancel x)

theorem claim (x) : (c.design s).claim ((c.link s).forward x) ↔ s.claim x :=
  iff_of_eq (congrArg s.claim (c.cancel x))

theorem universal :
    (∀ y, (c.design s).feasible y → (c.design s).claim y) ↔
    (∀ x, s.feasible x → s.claim x) := by
  constructor
  · exact fun h x hx => (c.claim s x).mp (h _ ((c.link s).send x hx))
  · exact fun h y hy => h _ ((c.link s).back y hy)

/-- Reuse the decisions including unbounded optima, false promises and tied
    objectives. Classification of an arbitrary image uses its exact count. -/
def transport (a : Answers s) : Answers (c.design s) where
  one := (c.link s).one a.one
  unique := (c.link s).unique a.unique
  all := (c.link s).all
  count := (c.link s).count a.count
  min := (c.link s).optimum _ _ (by intro x y; rw [c.cost, c.cost]) a.min
  max := (c.link s).optimum _ _ (by intro x y; rw [c.cost, c.cost]) a.max
  prove := a.prove.map id (c.universal s).mp fun _ h =>
    ⟨(c.universal s).mpr h.coherence, (c.universal s).mpr h.validity⟩
  classify := ((c.link s).count a.count).shape

end Change

inductive Steps (X : Type) : Type → Type 1 where
  | start : Steps X X
  | thenDo {Y Z : Type} (before : Steps X Y) (step : Change Y Z) : Steps X Z

namespace Steps

def append (t : Steps X Y) : {Z : Type} → Steps Y Z → Steps X Z
  | _, .start => t
  | _, .thenDo u c => (append t u).thenDo c

def design (s : Spec X) : {Y : Type} → Steps X Y → Spec Y
  | _, .start => s
  | _, .thenDo t c => c.design (design s t)

def solve (e : Engine X) : {Y : Type} → Steps X Y → Engine Y
  | _, .start => e
  | _, .thenDo t c =>
    let v := solve e t
    ⟨c.design v.model, c.transport v.model v.answers⟩

theorem closed (t : Steps X Y) (u : Steps Y Z) (s : Spec X) (e : Engine X) :
    (t.append u).design s = u.design (t.design s) ∧
    (t.append u).solve e = u.solve (t.solve e) := by
  induction u with
  | start => exact ⟨rfl,rfl⟩
  | thenDo u c ih =>
    exact ⟨congrArg c.design ih.1, congrArg
      (fun v : Engine _ => Engine.mk (c.design v.model) (c.transport v.model v.answers)) ih.2⟩

theorem agrees (t : Steps X Y) {s : Spec X} {e : Engine X} (h : s = e.model) :
    t.design s = (t.solve e).model := by
  induction t with
  | start => exact h
  | thenDo t c ih => exact congrArg c.design ih

def link (s : Spec X) : {Y : Type} → (t : Steps X Y) → Reduction s.feasible (t.design s).feasible
  | _, .start => ⟨id, id, fun _ => ⟨fun h => ⟨h,rfl⟩, And.left⟩, fun _ _ => rfl⟩
  | _, .thenDo t c => (link s t).comp (c.link (t.design s))

theorem observations (t : Steps X Y) (s : Spec X) (x : X) :
    (t.design s).cost ((t.link s).forward x) = s.cost x ∧
    ((t.design s).claim ((t.link s).forward x) ↔ s.claim x) := by
  induction t with
  | start => exact ⟨rfl,Iff.rfl⟩
  | thenDo t c ih =>
    exact ⟨(c.cost (t.design s) _).trans ih.1, (c.claim (t.design s) _).trans ih.2⟩

end Steps

universe u
variable {I : Type u}

/-- These propositions refer to the actual procedure. An existential
    assertion of solvability or a procedure returning unknown is insufficient. -/
def Complete (ref : I → Spec X) (run : I → Engine X) : Prop :=
  ∀ i, Verified (ref i) (run i)

def Composable (ref : I → Spec X) (run : I → Engine X) : Prop :=
  Complete ref run ∧ ∀ i (Y : Type) (t : Steps X Y),
    let s := ref i
    let d := t.design s
    let b := t.link s
    Verified d (t.solve (run i)) ∧
    (∀ x, s.feasible x ↔ d.feasible (b.forward x) ∧ b.inverse (b.forward x) = x) ∧
    (∀ y, d.feasible y → b.forward (b.inverse y) = y) ∧
    (∀ n, (Ask.count s.feasible).valid n ↔ (Ask.count d.feasible).valid n) ∧
    (∀ x, d.cost (b.forward x) = s.cost x ∧ (d.claim (b.forward x) ↔ s.claim x)) ∧
    (∀ (Z : Type) (u : Steps Y Z), (t.append u).design s = u.design d ∧
      (t.append u).solve (run i) = u.solve (t.solve (run i)))

theorem certify {ref : I → Spec X} {run : I → Engine X}
    (h : ∀ i, ref i = (run i).model) : Composable ref run := by
  refine ⟨fun i => verified (h i), ?_⟩
  intro i Y t
  let b := t.link (ref i)
  exact ⟨verified (t.agrees (h i)), b.exact, b.right, b.count_iff,
    t.observations (ref i), fun _ u => t.closed u _ _⟩

end Problema.Standard
