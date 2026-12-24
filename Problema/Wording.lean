import Problema.Openings
/-!
The controlled English of a question. A statement has an opening line, one line
for each named coordinate, one rule and one question. `Wording.write` gives the
statement of a question and `Wording.read` the question of a statement.
`Wording.read_write` says that a written statement is read back.
-/

namespace Problema

/-- What the unknown ranges over: one number, the observed value of rational
unknowns, or named coordinates. -/
inductive Scope where
  | integer
  | ratio
  | observe (quantity : Data)
  | result
  | named (domains : Fields)
  | integers (names : Items)
  | booleans (names : Items)
  | sets (universes : Fields) (variables : Items)

inductive Request where
  | one | unique | all | count | classify
  | min (cost : Data)
  | max (cost : Data)
  | prove (claim : Data)

structure Statement where
  scope : Scope
  rule : Data
  request : Request

/-- `t!"text"` is a list of letters. -/
macro:max "t!" s:str : term => `(Word.bytes w!$s)

namespace Wording

/-- Operators between their arguments. -/
def symbols : List (Nat × Nat) := [
  (w!"eq", w!" = "), (w!"ne", w!" != "), (w!"lt", w!" < "), (w!"gt", w!" > "),
  (w!"le", w!" <= "), (w!"ge", w!" >= "), (w!"add", w!" + "), (w!"sub", w!" - "),
  (w!"mul", w!" * "), (w!"div", w!" / "), (w!"mod", w!" mod "), (w!"and", w!" and "),
  (w!"or", w!" or "), (w!"implies", w!" implies ")]

/-- Letters of an operator. -/
def small (c : Nat) : Bool := Nat.ble 97 c && Nat.ble c 122
/-- Letters of a name: letters, digits, the underscore and every byte of another script. -/
def letter (c : Nat) : Bool :=
  small c || (Nat.ble 65 c && Nat.ble c 90) || (Nat.ble 48 c && Nat.ble c 57) || Nat.beq c 95 ||
    Nat.ble 128 c

/-- The name in `["var", name]`. -/
def name : Items → List Nat
  | .cons (.word v) .nil => 36 :: Word.bytes v
  | _ => []

mutual
/-- The text of an expression. -/
def expr : Data → List Nat
  | .word w => Json.quote w
  | .int i => Json.number i
  | .bool b => Json.truth b
  | .list (.cons (.word f) xs) =>
    if f = w!"var" then name xs
    else if f = w!"table" then table xs
    else match symbols.lookup f with
      | some s => 40 :: chain s 41 true xs
      | none => Word.bytes f ++ 40 :: chain w!", " 41 true xs
  | _ => []
/-- The coordinates and the allowed rows in `["table", coordinates, rows]`. -/
def table : Items → List Nat
  | .cons (.list xs) (.cons rows .nil) =>
    t!"allowed([" ++ (chain w!", " 93 true xs ++ (t!", " ++ (Json.write true rows ++ [41])))
  | _ => []
/-- Arguments with a separator between them, and the closing bracket. -/
def chain (sep close : Nat) (first : Bool) : Items → List Nat
  | .nil => [close]
  | .cons x xs => (if first then [] else Word.bytes sep) ++ (expr x ++ chain sep close false xs)
end

/-- Letters up to the first other one. -/
def span (p : Nat → Bool) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | c :: cs => if p c then ((c :: (span p cs).1), (span p cs).2) else ([], c :: cs)

/-- The operator that begins here, its symbol and what follows. -/
def symbol (cs : List Nat) : Option (Nat × Nat × List Nat) :=
  symbols.findSome? fun (f, s) => (strip (Word.bytes s) cs).map fun r => (f, s, r)

mutual
/-- Read an expression. The number bounds the depth. -/
def term : Nat → List Nat → Option (Data × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, c :: cs =>
    if c = 36 then
      some (.list (.cons (.word w!"var") (.cons (.word (Word.pack (span letter cs).1)) .nil)),
        (span letter cs).2)
    else if c = 40 then do
      let (x, cs) ← term f cs
      let (op, s, cs) ← symbol cs
      let (xs, cs) ← arguments s 41 true f cs
      some (.list (.cons (.word op) (.cons x xs)), cs)
    else match span small (c :: cs) with
      | (w :: ws, 40 :: cs) =>
        if Word.pack (w :: ws) = w!"allowed" then do
          let cs ← strip [91] cs
          let (names, cs) ← arguments w!", " 93 true f cs
          let cs ← strip t!", " cs
          let (rows, cs) ← Json.value true f cs
          let cs ← strip [41] cs
          some (.list (.cons (.word w!"table") (.cons (.list names) (.cons rows .nil))), cs)
        else do
          let (xs, cs) ← arguments w!", " 41 true f cs
          some (.list (.cons (.word (Word.pack (w :: ws))) xs), cs)
      | _ => Json.atom (c :: cs)
def arguments (sep close : Nat) (first : Bool) : Nat → List Nat → Option (Items × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip [close] cs with
    | some r => some (.nil, r)
    | none => do
      let cs ← strip (if first then [] else Word.bytes sep) cs
      let (x, cs) ← term f cs
      let (xs, cs) ← arguments sep close false f cs
      some (.cons x xs, cs)
end

def all (p : Nat → Bool) (w : Nat) : Bool := (Word.bytes w).all p

def named : Items → Bool
  | .cons (.word v) .nil => all letter v
  | _ => false

def several : Items → Bool
  | .cons _ (.cons _ _) => true
  | _ => false

mutual
/-- Expressions that a statement can carry: plain names and operators, and at
least two arguments around a symbol. -/
def plain : Data → Bool
  | .word _ => true
  | .int _ => true
  | .bool _ => true
  | .list (.cons (.word f) xs) =>
    if f = w!"var" then named xs
    else if f = w!"table" then tabular xs
    else match symbols.lookup f with
      | some _ => several xs && plains xs
      | none => all small f && !Nat.beq f 0 && !Nat.beq f w!"allowed" && plains xs
  | _ => false
def tabular : Items → Bool
  | .cons (.list xs) (.cons _ .nil) => plains xs
  | _ => false
def plains : Items → Bool
  | .nil => true
  | .cons x xs => plain x && plains xs
end

/-- One end of a range: a number, or in a family of questions a parameter. -/
def endpoint : Data → List Nat
  | .int i => Json.number i
  | .word w => Word.bytes w
  | _ => []

/-- The values of a coordinate: a list, or all integers between two ends. -/
def values : Data → List Nat
  | .object (.cons _ (.list (.cons a (.cons b _))) _) => endpoint a ++ (t!".." ++ endpoint b)
  | d => Json.write true d

/-- `Let $n range over 1..3.` -/
def domains : Fields → List Nat
  | .nil => []
  | .cons n d ds =>
    t!"Let $" ++ (Word.bytes n ++ (t!" range over " ++ (values d ++ (t!".\n" ++ domains ds))))

/-- `Let $n be any integer.` or `Let $n be a bit.` -/
def names (kind : Nat) : Items → List Nat
  | .cons (.word n) ns => t!"Let $" ++ (Word.bytes n ++ (Word.bytes kind ++ names kind ns))
  | _ => []

/-- `Universe A is [1, 2].` -/
def universes : Fields → List Nat
  | .nil => []
  | .cons n d ds =>
    t!"Universe " ++ (Word.bytes n ++ (t!" is " ++ (Json.write true d ++ (t!".\n" ++ universes ds))))

/-- The axes in `Let $R be a subset of A times B.` -/
def axes (first : Bool) : Items → List Nat
  | .cons (.word a) xs => (if first then [] else t!" times ") ++ (Word.bytes a ++ axes false xs)
  | _ => t!".\n"

def variables : Items → List Nat
  | .cons (.list (.cons (.word n) xs)) vs =>
    t!"Let $" ++ (Word.bytes n ++ (t!" be a subset of " ++ (axes true xs ++ variables vs)))
  | _ => []

/-- The first word of a rule. -/
def head : Data → Nat
  | .list (.cons (.word f) _) => f
  | _ => 0

/-- A regression on a list of predictors. -/
def listed : Data → Bool
  | .list (.cons (.word r) (.cons _ (.cons (.list (.cons (.word p) _)) _))) =>
    Nat.beq r w!"regression" && Nat.beq p w!"predictors"
  | _ => false

/-- The opening line of a rule, if it has one: by the first word of the rule,
except for a regression on a list of predictors. -/
def line (rule : Data) : Option Nat :=
  bif listed rule then some design else openings.lookup (head rule)

def opening (rule : Data) : Nat := (line rule).getD 0

/-- Everything before the rule. -/
def lines : Scope → Data → List Nat
  | .integer, _ => t!"Let $x be any integer.\n"
  | .ratio, _ =>
    t!"Let $x be any rational number. An equation with an undefined quotient is false.\n"
  | .observe o, _ =>
    t!"Choose $x as the observed value at any rational assignment of the other variables. \
      An equation with an undefined quotient is false.\n" ++
      (t!"Observe $x = " ++ (expr o ++ t!".\n"))
  | .result, rule => Word.bytes (opening rule) ++ [10]
  | .named ds, _ => t!"Choose a named assignment.\n" ++ domains ds
  | .integers ns, _ => t!"Choose an integer assignment.\n" ++ names w!" be any integer.\n" ns
  | .booleans ns, _ => t!"Choose a Boolean assignment.\n" ++ names w!" be a bit.\n" ns
  | .sets us vs, _ => t!"Choose sets and relations.\n" ++ (universes us ++ variables vs)

def request : Request → List Nat
  | .one => t!"Find one solution."
  | .unique => t!"Find the unique solution."
  | .all => t!"Find every solution."
  | .count => t!"Count the solutions."
  | .classify => t!"Classify the solution set."
  | .min c => t!"Minimize " ++ (expr c ++ t!" over the solutions.")
  | .max c => t!"Maximize " ++ (expr c ++ t!" over the solutions.")
  | .prove c => t!"Prove " ++ (expr c ++ t!" for every solution.")

/-- The statement of a question. -/
def write (q : Statement) : List Nat :=
  lines q.scope q.rule ++ (t!"Require " ++ (expr q.rule ++ (t!".\n" ++ request q.request)))

/-- What follows the first line. -/
def skip : List Nat → List Nat
  | [] => []
  | c :: cs => if c = 10 then cs else skip cs

def readEndpoint : List Nat → Option (Data × List Nat)
  | 36 :: cs => some (.word (Word.pack (36 :: (span letter cs).1)), (span letter cs).2)
  | cs => Json.atom cs

def readValues (f : Nat) : List Nat → Option (Data × List Nat)
  | 91 :: cs => Json.value true f (91 :: cs)
  | cs => do
    let (a, cs) ← readEndpoint cs
    let cs ← strip t!".." cs
    let (b, cs) ← readEndpoint cs
    some (.object (.cons w!"range" (.list (.cons a (.cons b .nil))) .nil), cs)

/-- Each of the next five reads its lines up to and including `Require`. -/
def readDomains : Nat → List Nat → Option (Fields × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip t!"Require " cs with
    | some r => some (.nil, r)
    | none => do
      let cs ← strip t!"Let $" cs
      let (d, r) ← readValues f (← strip t!" range over " (span letter cs).2)
      let (ds, r) ← readDomains f (← strip t!".\n" r)
      some (.cons (Word.pack (span letter cs).1) d ds, r)

def readNames (kind : Nat) : Nat → List Nat → Option (Items × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip t!"Require " cs with
    | some r => some (.nil, r)
    | none => do
      let cs ← strip t!"Let $" cs
      let (ns, r) ← readNames kind f (← strip (Word.bytes kind) (span letter cs).2)
      some (.cons (.word (Word.pack (span letter cs).1)) ns, r)

def readAxes (first : Bool) : Nat → List Nat → Option (Items × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip t!".\n" cs with
    | some r => some (.nil, r)
    | none => do
      let cs ← strip (if first then [] else t!" times ") cs
      let (xs, r) ← readAxes false f (span letter cs).2
      some (.cons (.word (Word.pack (span letter cs).1)) xs, r)

def readVariables : Nat → List Nat → Option (Items × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip t!"Require " cs with
    | some r => some (.nil, r)
    | none => do
      let cs ← strip t!"Let $" cs
      let (xs, r) ← readAxes true f (← strip t!" be a subset of " (span letter cs).2)
      let (vs, r) ← readVariables f r
      some (.cons (.list (.cons (.word (Word.pack (span letter cs).1)) xs)) vs, r)

def readSets : Nat → List Nat → Option (Fields × Items × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip t!"Universe " cs with
    | none => (readVariables f cs).map fun (vs, r) => (.nil, vs, r)
    | some cs => do
      let (d, r) ← Json.value true f (← strip t!" is " (span letter cs).2)
      let (us, vs, r) ← readSets f (← strip t!".\n" r)
      some (.cons (Word.pack (span letter cs).1) d us, vs, r)

/-- The observed quantity and what follows `Require `. -/
def readObserved (f : Nat) (cs : List Nat) : Option (Scope × List Nat) := do
  let (o, r) ← term f (← strip t!"Observe $x = " cs)
  let r ← strip t!".\n" r
  some (.observe o, ← strip t!"Require " r)

def readScope (f : Nat) (cs : List Nat) : Option (Scope × List Nat) :=
  match strip t!"Choose a named assignment.\n" cs with
  | some r => (readDomains f r).map fun (ds, r) => (.named ds, r)
  | none =>
  match strip t!"Choose an integer assignment.\n" cs with
  | some r => (readNames w!" be any integer.\n" f r).map fun (ns, r) => (.integers ns, r)
  | none =>
  match strip t!"Choose a Boolean assignment.\n" cs with
  | some r => (readNames w!" be a bit.\n" f r).map fun (ns, r) => (.booleans ns, r)
  | none =>
  match strip t!"Choose sets and relations.\n" cs with
  | some r => (readSets f r).map fun (us, vs, r) => (.sets us vs, r)
  | none =>
  match strip t!"Let $x be any integer.\n" cs with
  | some r => (strip t!"Require " r).map fun r => (.integer, r)
  | none =>
  match strip
    t!"Let $x be any rational number. An equation with an undefined quotient is false.\n" cs with
  | some r => (strip t!"Require " r).map fun r => (.ratio, r)
  | none =>
  match strip t!"Choose $x as the observed value at any rational assignment of the other \
    variables. An equation with an undefined quotient is false.\n" cs with
  | some r => readObserved f r
  | none => (strip t!"Require " (skip cs)).map fun r => (.result, r)

def readRequest (f : Nat) (cs : List Nat) : Option Request :=
  if cs = t!"Find one solution." then some .one
  else if cs = t!"Find the unique solution." then some .unique
  else if cs = t!"Find every solution." then some .all
  else if cs = t!"Count the solutions." then some .count
  else if cs = t!"Classify the solution set." then some .classify
  else
    match strip t!"Minimize " cs with
    | some cs => (term f cs).map fun (c, _) => .min c
    | none =>
    match strip t!"Maximize " cs with
    | some cs => (term f cs).map fun (c, _) => .max c
    | none => do
      let (c, _) ← term f (← strip t!"Prove " cs)
      some (.prove c)

/-- The question that a text could state. -/
def parse (cs : List Nat) : Option Statement := do
  let (scope, r) ← readScope cs.length cs
  let (rule, r) ← term cs.length r
  let request ← readRequest cs.length (← strip t!".\n" r)
  some ⟨scope, rule, request⟩

/-- Read a statement. A text is refused unless it is, letter by letter, the
statement of the question that was understood. -/
def read (s : String) : Option Statement :=
  match parse (codes s) with
  | some q => if write q = codes s then some q else none
  | none => none

def plainEnd : Data → Bool
  | .int _ => true
  | .word w => Nat.beq (w % 256) 36 && all letter (w / 256)
  | _ => false

def plainValues : Data → Bool
  | .list _ => true
  | .object (.cons n (.list (.cons a (.cons b .nil))) .nil) =>
    Nat.beq n w!"range" && plainEnd a && plainEnd b
  | _ => false

def plainDomains : Fields → Bool
  | .nil => true
  | .cons n d ds => all letter n && plainValues d && plainDomains ds

def plainNames : Items → Bool
  | .nil => true
  | .cons (.word n) ns => !Nat.beq n 0 && all letter n && plainNames ns
  | _ => false

def plainUniverses : Fields → Bool
  | .nil => true
  | .cons n _ ds => all letter n && plainUniverses ds

def plainVariables : Items → Bool
  | .nil => true
  | .cons (.list (.cons (.word n) xs)) vs => all letter n && plainNames xs && plainVariables vs
  | _ => false

def plainScope : Scope → Data → Bool
  | .integer, _ => true
  | .ratio, _ => true
  | .observe o, _ => plain o
  | .result, rule => (line rule).isSome
  | .named ds, _ => plainDomains ds
  | .integers ns, _ => plainNames ns
  | .booleans ns, _ => plainNames ns
  | .sets us vs, _ => plainUniverses us && plainVariables vs

def plainRequest : Request → Bool
  | .min c => plain c
  | .max c => plain c
  | .prove c => plain c
  | _ => true

/-- Questions that have a statement: the rule uses known shapes, names consist
of letters, and a rational family has an opening line. -/
def plainStatement (q : Statement) : Bool :=
  plainScope q.scope q.rule && plain q.rule && plainRequest q.request
end Wording
end Problema
