import Problema.Standard

namespace Problema.Quantified

/-- A fixed cell is true at positive values. A hole allows either truth value. -/
inductive Cell where
  | fixed (v : Option Rat)
  | hole

structure Table (n : Nat) where
  arity : Nat
  cells : List Cell
  size : cells.length = n ^ arity

variable {n d : Nat} {s : List Nat}

def signature (ts : List (Table n)) := ts.map Table.arity

abbrev Model := List (List Bool)

def Cell.choices : Cell → Domain Bool
  | .hole => ⟨fun _ => True,[false,true],by simp,by simp⟩
  | .fixed none => Domain.ofList [] (by simp)
  | .fixed (some v) => Domain.ofList [decide (0 < v)] (by simp)

def defined (ts : List (Table n)) : Bool :=
  ts.all fun t => t.cells.all fun
    | .hole => true
    | .fixed v => v.isSome

/-- Independent choices, with no omission or duplication. -/
def choices {α β : Type} (f : α → Domain β) : List α → Domain (List β)
  | [] => Domain.ofList [[]] (by simp)
  | a :: as =>
    let pairs := (f a).product (choices f as)
    { holds := fun xs => match xs with
        | [] => False
        | x :: tail => pairs.holds (x,tail)
      values := pairs.values.map fun p => p.1 :: p.2
      mem := by
        intro xs
        rw [List.mem_map]
        cases xs <;> simp [pairs.mem]
      distinct := by
        apply List.Pairwise.map _ _ pairs.distinct
        rintro ⟨x,xs⟩ ⟨y,ys⟩ ne h
        simp at h
        exact ne (Prod.ext h.1 h.2) }

def completions (ts : List (Table n)) : Domain Model :=
  choices (fun t => choices Cell.choices t.cells) ts

/-- Variables count binders outwards from zero. The type checks scope,
    named individuals, relation indices and the arity of every atom. -/
inductive Term (n d : Nat) where
  | point (x : Fin n)
  | bound (i : Fin d)

abbrev Env (n d : Nat) := Fin d → Fin n

def Term.value (ρ : Env n d) : Term n d → Fin n
  | .point x => x
  | .bound i => ρ i

inductive Formula (n : Nat) (s : List Nat) : Nat → Type where
  | literal {d : Nat} (v : Bool) : Formula n s d
  | equal {d : Nat} (x y : Term n d) : Formula n s d
  | atom {d : Nat} (i : Fin s.length) (xs : List (Term n d))
      (arity : xs.length = s.get i) : Formula n s d
  | neg {d : Nat} (p : Formula n s d) : Formula n s d
  | conj {d : Nat} (p q : Formula n s d) : Formula n s d
  | disj {d : Nat} (p q : Formula n s d) : Formula n s d
  | imp {d : Nat} (p q : Formula n s d) : Formula n s d
  | equiv {d : Nat} (p q : Formula n s d) : Formula n s d
  | ex {d : Nat} (p : Formula n s (d+1)) : Formula n s d
  | univ {d : Nat} (p : Formula n s (d+1)) : Formula n s d

def index (xs : List (Fin n)) := xs.foldl (fun j x => n*j + x.val) 0

def Formula.Holds (m : Model) : {d : Nat} → Formula n s d → Env n d → Prop
  | _, .literal v, _ => v
  | _, .equal x y, ρ => x.value ρ = y.value ρ
  | _, .atom i xs _, ρ => (m.getD i.val [])[index (xs.map (Term.value ρ))]? = some true
  | _, .neg p, ρ => ¬p.Holds m ρ
  | _, .conj p q, ρ => p.Holds m ρ ∧ q.Holds m ρ
  | _, .disj p q, ρ => p.Holds m ρ ∨ q.Holds m ρ
  | _, .imp p q, ρ => p.Holds m ρ → q.Holds m ρ
  | _, .equiv p q, ρ => p.Holds m ρ ↔ q.Holds m ρ
  | _, .ex p, ρ => ∃ x, p.Holds m (Fin.cases x ρ)
  | _, .univ p, ρ => ∀ x, p.Holds m (Fin.cases x ρ)

def Formula.eval (m : Model) : {d : Nat} → Formula n s d → Env n d → Bool
  | _, .literal v, _ => v
  | _, .equal x y, ρ => x.value ρ == y.value ρ
  | _, .atom i xs _, ρ =>
    (m.getD i.val []).getD (xs.foldl (fun j x => n*j + (x.value ρ).val) 0) false
  | _, .neg p, ρ => !p.eval m ρ
  | _, .conj p q, ρ => p.eval m ρ && q.eval m ρ
  | _, .disj p q, ρ => p.eval m ρ || q.eval m ρ
  | _, .imp p q, ρ => !p.eval m ρ || q.eval m ρ
  | _, .equiv p q, ρ => p.eval m ρ == q.eval m ρ
  | _, .ex p, ρ => Sets.someOf fun x => p.eval m (Fin.cases x ρ)
  | _, .univ p, ρ => Sets.every fun x => p.eval m (Fin.cases x ρ)

theorem Formula.correct (m : Model) (p : Formula n s d) (ρ : Env n d) :
    p.eval m ρ = true ↔ p.Holds m ρ := by
  induction p with
  | atom i xs _ =>
    simp only [eval,Holds,index,List.foldl_map,List.getD_eq_getElem?_getD]
    generalize (_ : List Bool)[(_ : Nat)]? = b
    cases b <;> simp
  | literal | equal => simp [eval,Holds]
  | neg _ ih => simp [eval,Holds,← ih]
  | conj _ _ ih jh | disj _ _ ih jh => simp [eval,Holds,ih,jh]
  | imp p q ih jh | equiv p q ih jh =>
    simp only [eval,Holds,← ih,← jh]
    cases p.eval m ρ <;> cases q.eval m ρ <;> decide
  | ex _ ih => simp only [eval,Holds,Sets.some_iff,ih]
  | univ _ ih => simp only [eval,Holds,Sets.every_iff,ih]

abbrev Theory (n : Nat) (s : List Nat) := List (Formula n s 0)

def Satisfies (t : Theory n s) (m : Model) : Prop :=
  ∀ p ∈ t, p.Holds m Fin.elim0

def accepts (t : Theory n s) (m : Model) := t.all fun p => p.eval m Fin.elim0

theorem accepts_iff (t : Theory n s) (m : Model) : accepts t m ↔ Satisfies t m := by
  simp only [accepts,List.all_eq_true,Formula.correct,Satisfies]

def IsModel (ts : List (Table n)) (t : Theory n (signature ts)) (m : Model) :=
  (completions ts).holds m ∧ Satisfies t m

def models (ts : List (Table n)) (t : Theory n (signature ts)) :=
  (completions ts).values.filter (accepts t)

theorem models_iff (ts : List (Table n)) (t : Theory n (signature ts)) (m : Model) :
    m ∈ models ts t ↔ IsModel ts t m := by
  rw [IsModel,models,List.mem_filter,(completions ts).mem,accepts_iff]

theorem models_distinct (ts : List (Table n)) (t : Theory n (signature ts)) :
    (models ts t).Nodup := (completions ts).distinct.filter _

/-- Codes rank all completions before imposing the theory. The two
    individual queries bind one extra variable outside the formula. -/
inductive Query (n : Nat) (s : List Nat) where
  | models (p : Formula n s 0)
  | number (p : Formula n s 0)
  | possible (p : Formula n s 0)
  | entails (p : Formula n s 0)
  | witnesses (p : Formula n s 1)
  | forced (p : Formula n s 1)

def numbers (xs : List Nat) : List (Option Rat) := xs.map fun (i : Nat) => some i

def points (test : Fin n → Bool) := numbers (((List.finRange n).filter test).map Fin.val)

def indicator (b : Bool) : List (Option Rat) := [some (if b then 1 else 0)]

open scoped Classical in
noncomputable def Query.read (ts : List (Table n)) (t : Theory n (signature ts)) :
    Query n (signature ts) → List (Option Rat)
  | .models p => numbers ((((completions ts).values.zipIdx).filter fun z =>
      decide (Satisfies t z.1 ∧ p.Holds z.1 Fin.elim0)).map Prod.snd)
  | .number p => numbers [((completions ts).values.filter fun m =>
      decide (Satisfies t m ∧ p.Holds m Fin.elim0)).length]
  | .possible p => indicator (decide (∃ m, IsModel ts t m ∧ p.Holds m Fin.elim0))
  | .entails p => indicator (decide (∀ m, IsModel ts t m → p.Holds m Fin.elim0))
  | .witnesses p => points fun x => decide (∃ m, IsModel ts t m ∧ p.Holds m (fun _ => x))
  | .forced p => points fun x => decide (∀ m, IsModel ts t m → p.Holds m (fun _ => x))

def Query.eval (ts : List (Table n)) (t : Theory n (signature ts)) :
    Query n (signature ts) → List (Option Rat)
  | .models p => numbers ((((completions ts).values.zipIdx).filter fun z =>
      accepts t z.1 && p.eval z.1 Fin.elim0).map Prod.snd)
  | .number p => numbers [(Quantified.models ts (p :: t)).length]
  | .possible p => indicator ((Quantified.models ts t).any fun m => p.eval m Fin.elim0)
  | .entails p => indicator ((Quantified.models ts t).all fun m => p.eval m Fin.elim0)
  | .witnesses p => points fun x => (Quantified.models ts t).any fun m => p.eval m (fun _ => x)
  | .forced p => points fun x => (Quantified.models ts t).all fun m => p.eval m (fun _ => x)

theorem Query.exact (ts : List (Table n)) (t : Theory n (signature ts))
    (q : Query n (signature ts)) : q.read ts t = q.eval ts t := by
  classical
  cases q with
  | models =>
    simp only [read,eval]
    congr 2
    exact List.filter_congr fun _ _ => by
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      simp only [Bool.and_eq_true,accepts_iff,Formula.correct]
  | number =>
    simp only [read,eval,Quantified.models]
    congr 3
    exact List.filter_congr fun _ _ => by
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      simp only [accepts_iff,Satisfies,List.forall_mem_cons]
      exact and_comm
  | possible | entails =>
    simp only [read,eval]
    congr 1
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    simp only [List.any_eq_true,List.all_eq_true,
      models_iff,Formula.correct]
  | witnesses | forced =>
    simp only [read,eval]
    congr 1
    funext x
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    simp only [List.any_eq_true,List.all_eq_true,
      models_iff,Formula.correct]

noncomputable def reading (n : Nat) (ts : List (Table n)) (t : Theory n (signature ts))
    (qs : List (Query n (signature ts))) :=
  if defined ts then qs.flatMap (Query.read ts t) else []

def solve (n : Nat) (ts : List (Table n)) (t : Theory n (signature ts))
    (qs : List (Query n (signature ts))) :=
  if defined ts then qs.flatMap (Query.eval ts t) else []

theorem exact (n : Nat) (ts : List (Table n)) (t : Theory n (signature ts))
    (qs : List (Query n (signature ts))) :
    reading n ts t qs = solve n ts t qs := by
  rw [reading,solve,funext (Query.exact ts t)]

end Problema.Quantified

namespace Problema.Standard.FirstOrder

structure Input where
  n : Nat
  tables : List (Quantified.Table n)
  theory : Quantified.Theory n (Quantified.signature tables)
  queries : List (Quantified.Query n (Quantified.signature tables))
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Quantified.reading i.n i.tables i.theory i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Quantified.solve i.n i.tables i.theory i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Quantified.exact i.n i.tables i.theory i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.FirstOrder
