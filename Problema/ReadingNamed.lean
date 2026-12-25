import Problema.Reading
import Problema.Print
import Problema.Finite
import Problema.Logic
/-!
The dictionary for questions with named coordinates that are numbers, bits or
labels. A row has one value for each name.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-- What a coordinate can hold. -/
inductive Kind where
  | integer | bit | label
  deriving DecidableEq

abbrev Kind.type : Kind → Type
  | .integer => Int
  | .bit => Bool
  | .label => String

instance : (k : Kind) → BEq k.type
  | .integer => (inferInstance : BEq Int)
  | .bit => (inferInstance : BEq Bool)
  | .label => (inferInstance : BEq String)

instance : (k : Kind) → LawfulBEq k.type
  | .integer => (inferInstance : LawfulBEq Int)
  | .bit => (inferInstance : LawfulBEq Bool)
  | .label => (inferInstance : LawfulBEq String)

instance : (k : Kind) → DecidableEq k.type
  | .integer => (inferInstance : DecidableEq Int)
  | .bit => (inferInstance : DecidableEq Bool)
  | .label => (inferInstance : DecidableEq String)

/-- One value for each name, in the order of the names. -/
abbrev Row : List Kind → Type
  | [] => Unit
  | [k] => k.type
  | k :: l :: ks => k.type × Row (l :: ks)

instance beqRow : (ks : List Kind) → BEq (Row ks)
  | [] => (inferInstance : BEq Unit)
  | [k] => (inferInstance : BEq k.type)
  | k :: l :: ks => @instBEqProd k.type (Row (l :: ks)) _ (beqRow (l :: ks))

instance lawfulRow : (ks : List Kind) → LawfulBEq (Row ks)
  | [] => (inferInstance : LawfulBEq Unit)
  | [k] => (inferInstance : LawfulBEq k.type)
  | k :: l :: ks =>
    let _ := beqRow (l :: ks)
    let _ := lawfulRow (l :: ks)
    (inferInstance : LawfulBEq (k.type × Row (l :: ks)))

/-- A value that depends on a row of the type `R`. -/
structure Entry (R : Type) where
  kind : Kind
  value : R → kind.type

variable {R : Type}

def Entry.integer : Entry R → Option (R → Int)
  | ⟨.integer, f⟩ => some f
  | _ => none

def Entry.bit : Entry R → Option (R → Bool)
  | ⟨.bit, f⟩ => some f
  | _ => none

/-- The value of an entry of the kind k. -/
def Entry.as (k : Kind) (e : Entry R) : Option (R → k.type) :=
  if h : e.kind = k then some (h ▸ e.value) else none

/-- A label has printable letters only. -/
def text (w : Nat) : Option String :=
  if (Word.bytes w).all fun c => Nat.ble 32 c && Nat.ble c 126 then
    some (String.ofList ((Word.bytes w).map Char.ofNat)) else none

/-- A number, `true`, `false` or a label. -/
def constant : Data → Option (Entry R)
  | .bool b => some ⟨.bit, fun _ => b⟩
  | .int i => some ⟨.integer, fun _ => i⟩
  | .word w =>
    match Parameters.value.lookup w with
    | some i => some ⟨.integer, fun _ => i⟩
    | none => (text w).map fun s => ⟨.label, fun _ => s⟩
  | _ => none

/-- The values of a choice or of a row in a table. -/
def tuple : (ks : List Kind) → Items → Option (Row ks)
  | [], .nil => some ()
  | [k], .cons x .nil => do some ((← (← constant (R := Unit) x).as k) ())
  | k :: l :: ks, .cons x xs => do
    some ((← (← constant (R := Unit) x).as k) (), ← tuple (l :: ks) xs)
  | _, _ => none

/-- The values of a row from its entries. -/
def key : List (Entry R) → (ks : List Kind) → Option (R → Row ks)
  | [], [] => some fun _ => ()
  | [e], [k] => e.as k
  | e :: es, k :: l :: ks => do
    let f ← e.as k; let g ← key es (l :: ks)
    some fun r => (f r, g r)
  | _, _ => none

/-- Entries of one kind as a list. -/
def alike (k : Kind) : List (Entry R) → Option (R → List k.type)
  | [] => some fun _ => []
  | e :: es => do let f ← e.as k; let g ← alike k es; some fun r => f r :: g r

/-- Combine from the left, as in `((a + b) + c)`. -/
def chain {α : Type} (op : α → α → α) (f : R → α) (fs : List (R → α)) : R → α :=
  fs.foldl (fun f g r => op (f r) (g r)) f

/-- A comparison of two numbers. -/
def compare (test : Int → Int → Bool) (a b : Entry R) : Option (Entry R) := do
  let f ← a.integer; let g ← b.integer
  some ⟨.bit, fun r => test (f r) (g r)⟩

mutual
/-- An expression in the coordinates `names`. -/
def term (names : List (Nat × Entry R)) : Data → Option (Entry R)
  | e!["var", .word v] => names.lookup v
  | e!["table", .list cs, .list rows] => do
    let es ← terms names cs
    let ks := es.map (·.kind)
    let f ← key es ks
    let rows ← each (fun | .list xs => tuple ks xs | _ => none) rows
    some ⟨.bit, fun r => decide (f r ∈ rows)⟩
  | e!["distinct", x | xs] => do
    let x ← term names x
    let f ← alike x.kind (x :: (← terms names xs))
    some ⟨.bit, fun r => decide (List.Nodup (f r))⟩
  | e!["add", x | xs] => do
    let f ← (← term names x).integer
    some ⟨.integer, chain Int.add f (← (← terms names xs).mapM Entry.integer)⟩
  | e!["mul", x | xs] => do
    let f ← (← term names x).integer
    some ⟨.integer, chain Int.mul f (← (← terms names xs).mapM Entry.integer)⟩
  | e!["and", x | xs] => do
    let f ← (← term names x).bit
    some ⟨.bit, chain Bool.and f (← (← terms names xs).mapM Entry.bit)⟩
  | e!["or", x | xs] => do
    let f ← (← term names x).bit
    some ⟨.bit, chain Bool.or f (← (← terms names xs).mapM Entry.bit)⟩
  | e!["sub", a, b] => do
    let f ← (← term names a).integer; let g ← (← term names b).integer
    some ⟨.integer, fun r => Int.sub (f r) (g r)⟩
  | e!["mod", a, b] => do
    let f ← (← term names a).integer; let g ← (← term names b).integer
    some ⟨.integer, fun r => Int.emod (f r) (g r)⟩
  | e!["min", a, b] => do
    let f ← (← term names a).integer; let g ← (← term names b).integer
    some ⟨.integer, fun r => if f r ≤ g r then f r else g r⟩
  | e!["max", a, b] => do
    let f ← (← term names a).integer; let g ← (← term names b).integer
    some ⟨.integer, fun r => if f r ≤ g r then g r else f r⟩
  | e!["abs", a] => do
    let f ← (← term names a).integer
    some ⟨.integer, fun r => Int.ofNat (Int.natAbs (f r))⟩
  | e!["not", a] => do
    let f ← (← term names a).bit
    some ⟨.bit, fun r => Bool.not (f r)⟩
  | e!["implies", a, b] => do
    let f ← (← term names a).bit; let g ← (← term names b).bit
    some ⟨.bit, fun r => Bool.or (Bool.not (f r)) (g r)⟩
  | e!["if", c, a, b] => do
    let c ← (← term names c).bit; let a ← term names a; let g ← (← term names b).as a.kind
    some ⟨a.kind, fun r => if c r = true then a.value r else g r⟩
  | e!["eq", a, b] => do
    let a ← term names a; let g ← (← term names b).as a.kind
    some ⟨.bit, fun r => decide (a.value r = g r)⟩
  | e!["ne", a, b] => do
    let a ← term names a; let g ← (← term names b).as a.kind
    some ⟨.bit, fun r => decide (a.value r ≠ g r)⟩
  | e!["le", a, b] => do compare (fun x y => decide (x ≤ y)) (← term names a) (← term names b)
  | e!["lt", a, b] => do compare (fun x y => decide (x < y)) (← term names a) (← term names b)
  | e!["ge", a, b] => do compare (fun x y => decide (y ≤ x)) (← term names a) (← term names b)
  | e!["gt", a, b] => do compare (fun x y => decide (y < x)) (← term names a) (← term names b)
  | x => constant x
termination_by structural x => x
def terms (names : List (Nat × Entry R)) : Items → Option (List (Entry R))
  | .nil => some []
  | .cons x xs => do some ((← term names x) :: (← terms names xs))
termination_by structural x => x
end

/-- The coordinates of a row by their names. -/
def coordinates : List Nat → (ks : List Kind) → (R → Row ks) → List (Nat × Entry R)
  | n :: _, [k], f => [(n, ⟨k, f⟩)]
  | n :: ns, k :: l :: ks, f =>
    (n, ⟨k, fun r => (f r).1⟩) :: coordinates ns (l :: ks) fun r => (f r).2
  | _, _, _ => []

/-- The values that a coordinate can take. -/
structure Choice where
  name : Nat
  kind : Kind
  holds : kind.type → Prop

/-- A list of values of one kind, or a range with both ends. -/
def choice (name : Nat) : Data → Option Choice
  | .list .nil => some ⟨name, .integer, fun v => v ∈ []⟩
  | .list (.cons x xs) => do
    let k := (← constant (R := Unit) x).kind
    let f ← alike k (← each constant (.cons x xs))
    some ⟨name, k, fun v => v ∈ f ()⟩
  | .object fs => do
    let some (.list i![a, b]) := fs.get w!"range" | none
    let a ← int a; let b ← int b
    if fs.length = 1 then some ⟨name, .integer, fun v => v ≥ a ∧ v ≤ b⟩ else none
  | _ => none

def choices : Fields → Option (List Choice)
  | .nil => some []
  | .cons n d ds => do some ((← choice n d) :: (← choices ds))

/-- Every coordinate takes one of its values. -/
def within : (as : List Choice) → Row (as.map (·.kind)) → Prop
  | [], r => r ∈ [()]
  | [a], r => a.holds r
  | a :: b :: as, r => a.holds r.1 ∧ within (b :: as) r.2

/-- Every coordinate is an integer. -/
def Kind.integers (ns : List Nat) : List Kind := ns.map fun _ => .integer

/-- A list of names. -/
def names : Items → Option (List Nat) :=
  each fun | .word n => some n | _ => none

def insert (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: ms =>
    if Word.before (Word.bytes n) (Word.bytes m) then n :: m :: ms else m :: insert n ms

/-- Names in the order of a dictionary. -/
def sorted (ns : List Nat) : List Nat := ns.foldr insert []

end Problema.Reading
