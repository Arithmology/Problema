import Problema.Reading
import Problema.Quantified
import Problema.Induction
import Problema.Conjecture
/-!
The dictionary for first-order logic on finite domains, inductive definitions
and Horn theories.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-! ### Quantifiers over a finite domain -/

def cell : Data → Option Quantified.Cell
  | e!["hole"] => some .hole
  | x => do some (.fixed (← fraction x))

/-- A relation on n individuals: its arity and one cell for each tuple. -/
def relationTable (n : Nat) : Data → Option (Quantified.Table n)
  | e!["relation", a | xs] => do
    let a ← nat a
    let cells ← each cell xs
    if h : cells.length = n ^ a then some ⟨a, cells, h⟩ else none
  | _ => none

/-- An individual, or the variable of the k-th quantifier outwards. -/
def argument (n d : Nat) : Data → Option (Quantified.Term n d)
  | e!["bound", k] => do some (.bound (← place d k))
  | x => do some (.point (← place n x))

/-- A formula with d free variables. -/
def sentence (n : Nat) (s : List Nat) : Data → (d : Nat) → Option (Quantified.Formula n s d)
  | .bool b, _ => some (.literal b)
  | e!["eq", x, y], d => do some (.equal (← argument n d x) (← argument n d y))
  | e!["atom", r | xs], d => do
    let r ← place s.length r
    let xs ← each (argument n d) xs
    if h : xs.length = s.get r then some (.atom r xs h) else none
  | e!["forall", p], d => do some (.univ (← sentence n s p (d + 1)))
  | e!["exists", p], d => do some (.ex (← sentence n s p (d + 1)))
  | e!["not", p], d => do some (.neg (← sentence n s p d))
  | e!["implies", p, q], d => do some (.imp (← sentence n s p d) (← sentence n s q d))
  | e!["iff", p, q], d => do some (.equiv (← sentence n s p d) (← sentence n s q d))
  | e!["and", p, q], d => do some (.conj (← sentence n s p d) (← sentence n s q d))
  | e!["or", p, q], d => do some (.disj (← sentence n s p d) (← sentence n s q d))
  | _, _ => none
termination_by structural d => d

def quantifiedQuery (n : Nat) (s : List Nat) : Data → Option (Quantified.Query n s)
  | e!["models", p] => do some (.models (← sentence n s p 0))
  | e!["number", p] => do some (.number (← sentence n s p 0))
  | e!["possible", p] => do some (.possible (← sentence n s p 0))
  | e!["entails", p] => do some (.entails (← sentence n s p 0))
  | e!["witnesses", p] => do some (.witnesses (← sentence n s p 1))
  | e!["forced", p] => do some (.forced (← sentence n s p 1))
  | _ => none

def quantified : Items → Option Values
  | i![n, e!["tables" | ts], e!["theory" | ps] | qs] => do
    let n ← nat n
    let ts ← each (relationTable n) ts
    some (Quantified.reading n ts (← each (fun p => sentence n (Quantified.signature ts) p 0) ps)
      (← each (quantifiedQuery n (Quantified.signature ts)) qs))
  | _ => none

/-! ### Inductive definitions -/

/-- A conclusion with its premises. A rule with a guard is active if the guard is positive. -/
def inductionRule (n : Nat) : Data → Option (Induction.Rule (Fin n))
  | e!["rule", x, b] => do some ⟨← place n x, ← places n w!"premises" b, true⟩
  | e!["rule", x, b, g] => do
    let g ← fraction g
    some ⟨← place n x, ← places n w!"premises" b, g.any fun y => decide (0 < y)⟩
  | _ => none

/-- A list of atoms, or the atoms with a positive value. -/
def predicate (n : Nat) : Data → Option (Fin n → Bool)
  | e!["atoms" | xs] => do let xs ← each (place n) xs; some fun i => xs.contains i
  | e!["positive", v] => do
    let v ← column w!"values" v
    some fun i => (v[i.val]?.join).any fun y => decide (0 < y)
  | _ => none

def inductionQuery (n : Nat) : Data → Option (Induction.Query n)
  | e!["members"] => some .members
  | e!["size"] => some .size
  | e!["project", v] => do some (.project (← column w!"values" v))
  | e!["derivable", x] => do some (.derivable (← place n x))
  | e!["invariant", p] => do some (.invariant (← predicate n p))
  | e!["closed", p] => do some (.closed (← predicate n p))
  | e!["fixed", p] => do some (.fixed (← predicate n p))
  | e!["proof", x, s] => do some (.proof (← place n x) (← places n w!"steps" s))
  | _ => none

def induction : Items → Option Values
  | i![e!["rules", n | rs] | qs] => do
    let n ← nat n
    some (Induction.reading n (← each (inductionRule n) rs) (← each (inductionQuery n) qs))
  | _ => none

/-! ### Horn theories -/

/-- A weight, a conclusion and the premises. -/
def horn (n : Nat) : Data → Option (Conjecture.Rule n)
  | e!["horn", w, h | xs] => do some ⟨← fraction w, ← place n h, ← each (place n) xs⟩
  | _ => none

def conjecturesQuery (n : Nat) : Data → Option (Conjecture.Query n)
  | e!["theorems", a] => do some (.theorems (← places n w!"given" a))
  | e!["explain", a, t] => do some (.explain (← places n w!"given" a) (← place n t))
  | e!["follows", a, t] => do some (.follows (← places n w!"given" a) (← place n t))
  | e!["height", a, t] => do some (.height (← places n w!"given" a) (← place n t))
  | e!["refute", a, t] => do some (.refute (← places n w!"given" a) (← place n t))
  | _ => none

def conjectures : Items → Option Values
  | i![n, e!["theory" | rs] | qs] => do
    let n ← nat n
    some (Conjecture.reading n (← each (horn n) rs) (← each (conjecturesQuery n) qs))
  | _ => none

end Problema.Reading
