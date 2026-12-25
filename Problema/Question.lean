import Problema.Wording
/-!
The question that a JSON object asks. JSON has short forms for rules about one
integer and for two requests. Here they are written out as the statement in
English shows them, so both texts lead to the same `Statement`.
-/

namespace Problema

/-- `i!["a", x | xs]` is a list that starts with the word a and `x` and goes on with `xs`. -/
syntax:max "i![" term,* (" | " term)? "]" : term
/-- `e!["add", x, y]` is an operator with its arguments, as in JSON. -/
syntax:max "e![" term,* (" | " term)? "]" : term

open Lean in
macro_rules
  | `(i![$xs,* | $t]) => do
    let mut list : Term := t
    for x in xs.getElems.reverse do
      let x : Term := x
      list ← match x with
        | `($s:str) => `(Items.cons (Data.word w!$s) $list)
        | _ => `(Items.cons $x $list)
    return list
  | `(i![$xs,*]) => `(i![$xs,* | Items.nil])
  | `(e![$xs,* | $t]) => `(Data.list i![$xs,* | $t])
  | `(e![$xs,*]) => `(Data.list i![$xs,*])

def Fields.get (n : Nat) : Fields → Option Data
  | .nil => none
  | .cons m x fs => if n = m then some x else fs.get n

def Items.length : Items → Nat
  | .nil => 0
  | .cons _ xs => xs.length + 1

def Fields.length : Fields → Nat
  | .nil => 0
  | .cons _ _ fs => fs.length + 1

/-- The order of names in a dictionary. -/
def Word.before : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.blt a b || (Nat.beq a b && before as bs)

def Fields.insert (n : Nat) (x : Data) : Fields → Fields
  | .nil => .cons n x .nil
  | .cons m y fs =>
    if Word.before (Word.bytes n) (Word.bytes m) then .cons n x (.cons m y fs)
    else .cons m y (fs.insert n x)

/-- Fields in the order of their names. -/
def Fields.sort : Fields → Fields
  | .nil => .nil
  | .cons n x fs => fs.sort.insert n x

namespace Statement

def x : Data := e!["var", "x"]

/-- A rule about one integer, written out for `x`. -/
def integerRule : Data → Option Data
  | e!["free"] => some (.bool true)
  | e!["le", a, b] => some e!["le", e!["mul", a, x], b]
  | e!["square", n] => some e!["eq", e!["mul", x, x], n]
  | e!["power", m, n] => some e!["eq", e!["pow", x, m], n]
  | e!["quadratic", a, b, c] =>
    some e!["eq", e!["add", e!["mul", a, x, x], e!["mul", b, x], c], .int 0]
  | e!["and", p, q] => do some e!["and", ← integerRule p, ← integerRule q]
  | e!["or", p, q] => do some e!["or", ← integerRule p, ← integerRule q]
  | e!["except", p, q] => do some e!["except", ← integerRule p, ← integerRule q]
  | e!["not", p] => do some e!["not", ← integerRule p]
  | e!["move", k, p] => do some e!["shift", k, ← integerRule p]
  | e!["reflect", p] => do some e!["reflect", ← integerRule p]
  | _ => none
termination_by structural d => d

/-- What the unknown ranges over, the rule, and how many fields say so besides `where`. -/
def scopeOf (fs : Fields) (rule : Data) : Option (Scope × Data × Nat) :=
  match fs.get w!"domains", fs.get w!"integers", fs.get w!"booleans", fs.get w!"sets" with
  | some (.object ds), _, _, _ => some (.named ds.sort, rule, 1)
  | none, some (.list ns), _, _ => some (.integers ns, rule, 1)
  | none, none, some (.list ns), _ => some (.booleans ns, rule, 1)
  | none, none, none, some (.object s) =>
    match s.get w!"universes", s.get w!"variables", s.length with
    | some (.object us), some (.list vs), 2 => some (.sets us.sort vs, rule, 1)
    | _, _, _ => none
  | none, none, none, none =>
    match rule with
    | e!["ratios", r, e!["observe", o]] => some (.observe o, r, 0)
    | e!["ratios", r] => some (.ratio, r, 0)
    | _ =>
      if (Wording.openings.lookup (Wording.head rule)).isSome then some (.result, rule, 0)
      else (integerRule rule).map fun r => (.integer, r, 0)
  | _, _, _, _ => none

/-- What is asked, and how many fields say so. -/
def requestOf (fs : Fields) : Option (Request × Nat) :=
  match fs.get w!"ask" with
  | some (.word w!"one") => some (.one, 1)
  | some (.word w!"unique") => some (.unique, 1)
  | some (.word w!"all") => some (.all, 1)
  | some (.word w!"count") => some (.count, 1)
  | some (.word w!"classify") => some (.classify, 1)
  | some (.word w!"min") =>
    match fs.get w!"cost" with
    | some c => some (.min c, 2)
    | none => some (.min x, 1)
  | some (.word w!"max") =>
    match fs.get w!"cost" with
    | some c => some (.max c, 2)
    | none => some (.max x, 1)
  | some (.word w!"prove") => (fs.get w!"claim").map fun c => (.prove c, 2)
  | some (.word w!"prove-le") => (fs.get w!"bound").map fun b => (.prove e!["le", x, b], 2)
  | _ => none

/-- The question of a JSON object. Every field has to have a use. -/
def ofJson : Data → Option Statement
  | .object fs => do
    let (scope, rule, m) ← scopeOf fs (← fs.get w!"where")
    let (request, n) ← requestOf fs
    if fs.length = 1 + m + n then some ⟨scope, rule, request⟩ else none
  | _ => none

end Statement
end Problema
