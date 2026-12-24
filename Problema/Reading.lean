import Problema.Question
import Problema.Fidelity
/-!
What the words of a question mean. The files `Reading…` are a dictionary: they
turn the rule of a question into the mathematical object that it describes. A
rule with an unknown word, a missing argument or one argument too many has no
meaning, which is written `none`.

This file has the words that every part of the dictionary shares.
-/

namespace Problema

/-- What a question means: its rows, its answers, and what is asked about them. -/
structure Reference where
  row : Type
  answer : Type
  meaning : Meaning row answer

/-- Numbers for the parameters of a question that is asked for all their values.
Other questions have no parameters. -/
class Parameters where
  value : List (Nat × Int)

namespace Reading

/-- Exact results in the order of the text. A result is `none` where the text
asks for something undefined, such as a division by zero. -/
abbrev Values := List (Option Rat)

variable [Parameters] {α β : Type}

/-- Read every item of a list. -/
def each (read : Data → Option α) : Items → Option (List α)
  | .nil => some []
  | .cons x xs => (read x).bind fun y => (each read xs).map fun ys => y :: ys

/-- An integer or the name of a parameter. -/
def int : Data → Option Int
  | .int i => some i
  | .word w => Parameters.value.lookup w
  | _ => none

/-- A size, a position or a label. -/
def nat : Data → Option Nat
  | .int (.ofNat n) => some n
  | _ => none

/-- A number below n. -/
def below (n : Nat) (x : Data) : Option Nat :=
  (nat x).bind fun i => if i < n then some i else none

/-- A position in a list of n entries. -/
def place (n : Nat) (x : Data) : Option (Fin n) :=
  (nat x).bind fun i => if h : i < n then some ⟨i, h⟩ else none

/-- Exact arithmetic. -/
def fraction : Data → Option (Option Rat)
  | e!["add", a, b] => do
    let a ← fraction a; let b ← fraction b
    some (a.bind fun x => b.map fun y => x + y)
  | e!["sub", a, b] => do
    let a ← fraction a; let b ← fraction b
    some (a.bind fun x => b.map fun y => x - y)
  | e!["mul", a, b] => do
    let a ← fraction a; let b ← fraction b
    some (a.bind fun x => b.map fun y => x * y)
  | e!["div", a, b] => do
    let a ← fraction a; let b ← fraction b
    some (a.bind fun x => b.bind fun y => if y = 0 then none else some (x / y))
  | e!["min", a, b] => do
    let a ← fraction a; let b ← fraction b
    some (a.bind fun x => b.map fun y => min x y)
  | e!["max", a, b] => do
    let a ← fraction a; let b ← fraction b
    some (a.bind fun x => b.map fun y => max x y)
  | e!["neg", a] => do
    let a ← fraction a
    some (a.map Neg.neg)
  | e!["abs", a] => do
    let a ← fraction a
    some (a.map Rat.abs)
  | e!["when", e!["eq", a, b], v] => do
    let a ← fraction a; let b ← fraction b; let v ← fraction v
    some (a.bind fun x => b.bind fun y => if decide (x = y) then v else none)
  | e!["when", e!["ne", a, b], v] => do
    let a ← fraction a; let b ← fraction b; let v ← fraction v
    some (a.bind fun x => b.bind fun y => if decide (x ≠ y) then v else none)
  | e!["when", e!["le", a, b], v] => do
    let a ← fraction a; let b ← fraction b; let v ← fraction v
    some (a.bind fun x => b.bind fun y => if decide (x ≤ y) then v else none)
  | e!["when", e!["lt", a, b], v] => do
    let a ← fraction a; let b ← fraction b; let v ← fraction v
    some (a.bind fun x => b.bind fun y => if decide (x < y) then v else none)
  | e!["when", e!["ge", a, b], v] => do
    let a ← fraction a; let b ← fraction b; let v ← fraction v
    some (a.bind fun x => b.bind fun y => if decide (y ≤ x) then v else none)
  | e!["when", e!["gt", a, b], v] => do
    let a ← fraction a; let b ← fraction b; let v ← fraction v
    some (a.bind fun x => b.bind fun y => if decide (y < x) then v else none)
  | x => (int x).map fun i => some (Rat.ofInt i)
termination_by structural d => d

/-- A list of numbers after the word `tag`, as in `weights(1, 2)`. -/
def column (tag : Nat) : Data → Option Values
  | .list (.cons (.word w) xs) => if w = tag then each fraction xs else none
  | _ => none

/-- A list of positions after the word `tag`, as in `map(0, 2, 1)`. -/
def places (n tag : Nat) : Data → Option (List (Fin n))
  | .list (.cons (.word w) xs) => if w = tag then each (place n) xs else none
  | _ => none

/-- The same list of positions, as plain numbers. -/
def labels (n tag : Nat) : Data → Option (List Nat)
  | .list (.cons (.word w) xs) => if w = tag then each (below n) xs else none
  | _ => none

/-- A list with n entries as a function of the position. -/
def entries {n : Nat} (xs : List α) : Option (Fin n → α) :=
  if h : xs.length = n then some fun i => xs.get ⟨i.val, h ▸ i.isLt⟩ else none

/-- A list with n rows of n positions, each after the word `row`, as a binary operation. -/
def square (n : Nat) (rows : Items) : Option (Fin n → Fin n → Fin n) := do
  let rows ← each (fun r => do entries (← places n w!"row" r)) rows
  entries rows

/-- The first items of a list as rows of n. -/
def split (n : Nat) (xs : List α) : List (List α) :=
  (List.range n).map fun i => (xs.drop (i * n)).take n

end Reading
end Problema
