import Problema.ReadingAlgebra
import Problema.ReadingAnalysis
import Problema.ReadingGeometry
import Problema.ReadingChance
import Problema.ReadingLogic
import Problema.ReadingNamed
import Problema.ReadingSets
import Problema.Ratios
import Problema.Proportions
/-!
What a question means. `Topic` lists the subjects of the dictionary. Each of
them turns a statement into its rows, its rule and what is asked about them.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-- What is asked about the rows of a rule. `shape` describes a set of solutions,
`cost` reads what is made least or greatest and `claim` what has to be proved. -/
def asked {X : Type} (scope : Option (X → Prop)) (rule : X → Prop)
    (shape : Question X Ask.Shape) (cost : Data → Option (X → Int))
    (claim : Data → Option (X → Prop)) : Request → Option Reference
  | .one => some ⟨X, X, ⟨scope, rule, .one⟩⟩
  | .unique => some ⟨X, X, ⟨scope, rule, .unique⟩⟩
  | .all => some ⟨X, X → Prop, ⟨scope, rule, .all⟩⟩
  | .count => some ⟨X, Option Nat, ⟨scope, rule, .count⟩⟩
  | .classify => some ⟨X, Ask.Shape, ⟨scope, rule, shape⟩⟩
  | .min c => (cost c).map fun f => ⟨X, X, ⟨scope, rule, .min f⟩⟩
  | .max c => (cost c).map fun f => ⟨X, X, ⟨scope, rule, .max f⟩⟩
  | .prove c => (claim c).map fun p => ⟨X, Unit, ⟨scope, rule, .prove p⟩⟩

/-- The text has to be the unknown `x`, which stands for `value`. -/
def onlyX {α : Type} (value : α) : Data → Option α
  | e!["var", "x"] => some value
  | _ => none

/-- The names of a question are different from each other. -/
def distinct : List Nat → Bool
  | [] => true
  | n :: ns => ns.all (fun m => Bool.not (Nat.beq n m)) && distinct ns

/-! ### Exact results -/

/-- The claim that no result is above a number. -/
def atMost : Data → Option (Rat → Prop)
  | e!["le", e!["var", "x"], b] =>
    (fraction b).map fun b x => b.any (fun y => decide (x ≤ y)) = true
  | _ => none

/-- The rows are the distinct defined results in the list. -/
def results (values : Values) : Request → Option Reference :=
  asked none (fun x => some x ∈ values) .classify
    (onlyX (Fraction.rank (Fraction.domain values).values)) atMost

/-! ### One integer -/

/-- An expression in the integer `x`. -/
def formula : Data → Option (Int → Int)
  | e!["var", "x"] => some fun x => x
  | e!["mul", a, b] => do
    let f ← formula a; let g ← formula b
    some fun x => f x * g x
  | e!["mul", a, b, c] => do
    let f ← formula a; let g ← formula b; let h ← formula c
    some fun x => f x * g x * h x
  | e!["add", a, b, c] => do
    let f ← formula a; let g ← formula b; let h ← formula c
    some fun x => f x + g x + h x
  | a => (int a).map fun a _ => a
termination_by structural d => d

/-- A rule about the integer `x`. A power with a negative exponent is a unit fraction. -/
def integerRule : Data → Option (Int → Prop)
  | .bool true => some fun _ => True
  | e!["eq", e!["pow", a, m], n] => do
    let f ← formula a; let m ← int m; let n ← int n
    some fun x => if m < 0 then f x ^ m.natAbs * n = 1 else f x ^ m.natAbs = n
  | e!["eq", a, b] => do
    let f ← formula a; let g ← formula b
    some fun x => f x = g x
  | e!["le", a, b] => do
    let f ← formula a; let g ← formula b
    some fun x => f x ≤ g x
  | e!["and", p, q] => do
    let p ← integerRule p; let q ← integerRule q
    some fun x => p x ∧ q x
  | e!["or", p, q] => do
    let p ← integerRule p; let q ← integerRule q
    some fun x => p x ∨ q x
  | e!["except", p, q] => do
    let p ← integerRule p; let q ← integerRule q
    some fun x => p x ∧ ¬ q x
  | e!["not", p] => do
    let p ← integerRule p
    some fun x => ¬ p x
  | e!["shift", k, p] => do
    let k ← int k; let p ← integerRule p
    some fun x => p (x - k)
  | e!["reflect", p] => do
    let p ← integerRule p
    some fun x => p (-x)
  | _ => none
termination_by structural d => d

/-- The rows are the integers. -/
def integer (q : Statement) : Option Reference :=
  match q.scope with
  | .integer => (integerRule q.rule).bind fun p =>
    asked none p .classifyInt (onlyX fun x => x)
      (fun | e!["le", e!["var", "x"], b] => (int b).map fun b x => b ≥ x | _ => none) q.request
  | _ => none

/-! ### Ratios of one rational number -/

/-- The numbers a and b of `a*x + b`. -/
def line : Data → Option (Option Rat × Option Rat)
  | e!["add", e!["var", "x"], b] => do some (some (Rat.ofInt 1), ← fraction b)
  | e!["add", e!["mul", a, e!["var", "x"]], b] => do some (← fraction a, ← fraction b)
  | e!["var", "x"] => some (some (Rat.ofInt 1), some (Rat.ofInt 0))
  | e!["mul", a, e!["var", "x"]] => do some (← fraction a, some (Rat.ofInt 0))
  | b => do some (some (Rat.ofInt 0), ← fraction b)

/-- The divisor is not zero and the ratio of the lines has the value r. -/
def proportion (a b c d r : Option Rat) (x : Rat) : Bool :=
  a.any fun a => b.any fun b => c.any fun c => d.any fun d => r.any fun r =>
    decide (c * x + d ≠ 0 ∧ (a * x + b) / (c * x + d) = r)

/-- A rule about ratios, together with the formula that gives its cost. -/
def ratioRule : Data → Option ((Rat → Bool) × Ratio.Formula)
  | e!["eq", e!["div", m, n], r] => do
    let (a, b) ← line m; let (c, d) ← line n; let r ← fraction r
    some (proportion a b c d r, .ratio a b c d r)
  | e!["and", p, q] => do
    let (p, f) ← ratioRule p; let (q, g) ← ratioRule q
    some (fun x => p x && q x, .both f g)
  | e!["or", p, q] => do
    let (p, f) ← ratioRule p; let (q, g) ← ratioRule q
    some (fun x => p x || q x, .either f g)
  | _ => none
termination_by structural d => d

/-! ### Several rational unknowns and an observed quantity -/

/-- The name of `["var", name]`: nothing if it is not a word. -/
def varName : Data → Option (List Nat)
  | e!["var", .word n] => some [n]
  | e!["var", _] => some []
  | _ => none

mutual
/-- The names of the variables in an expression, as they are met. -/
def varNames : Data → List Nat
  | .list (.cons t args) =>
    match varName (.list (.cons t args)) with
    | some ns => ns
    | none => namesOf args
  | _ => []
def namesOf : Items → List Nat
  | .nil => []
  | .cons x xs => varNames x ++ namesOf xs
end

/-- Put a name into a list of distinct names in dictionary order. -/
def insertName (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: ms =>
    if n = m then m :: ms
    else if Word.before (Word.bytes n) (Word.bytes m) then n :: m :: ms
    else m :: insertName n ms

/-- The unknowns: the distinct names in dictionary order. -/
def unknowns (ns : List Nat) : List Nat := ns.foldr insertName []

def placeOf (n : Nat) : List Nat → Option Nat
  | [] => none
  | m :: ms => if n = m then some 0 else (placeOf n ms).map (· + 1)

/-- An expression without variables. -/
def known (d : Data) : Bool := (varNames d).isEmpty

def addTerms : List (Option Data) → List (Option Data) → List (Option Data) :=
  List.zipWith fun t u => match t, u with
    | some t, some u => some e!["add", t, u]
    | t, u => t.or u

def subTerms : List (Option Data) → List (Option Data) → List (Option Data) :=
  List.zipWith fun t u => match t, u with
    | some t, some u => some e!["sub", t, u]
    | none, some u => some e!["neg", u]
    | t, none => t

def scaleTerms (f : Data → Data) (ts : List (Option Data)) : List (Option Data) :=
  ts.map fun t => t.map f

mutual
/-- The coefficient of each unknown and then the constant of an affine
expression, as expressions in the numbers of the question. -/
def linear (us : List Nat) (d : Data) : Option (List (Option Data)) :=
  if known d then some (List.replicate us.length none ++ [some d]) else
  match d with
  | e!["var", .word u] =>
    (placeOf u us).map fun i => (List.replicate (us.length + 1) none).set i (some (.int 1))
  | e!["add", a, b | rest] => do linearSum us (← linear us a) (.cons b rest)
  | e!["sub", a, b] => do some (subTerms (← linear us a) (← linear us b))
  | e!["neg", a] => do some (scaleTerms (fun t => e!["neg", t]) (← linear us a))
  | e!["mul", c, a] =>
    if known c then do some (scaleTerms (fun t => e!["mul", c, t]) (← linear us a))
    else if known a then do some (scaleTerms (fun t => e!["mul", t, a]) (← linear us c))
    else none
  | e!["div", a, c] =>
    if known c then do some (scaleTerms (fun t => e!["div", t, c]) (← linear us a)) else none
  | _ => none
def linearSum (us : List Nat) (ts : List (Option Data)) : Items → Option (List (Option Data))
  | .nil => some ts
  | .cons b rest => do linearSum us (addTerms ts (← linear us b)) rest
end

def coefficients : List (Option Data) → Option (List (Option Rat))
  | [] => some []
  | t :: ts => do some ((← fraction (t.getD (.int 0))) :: (← coefficients ts))

/-- An affine quantity in the unknowns. -/
def affine (us : List Nat) (d : Data) : Option Proportion.Affine := do
  let cs ← coefficients (← linear us d)
  some ⟨cs.dropLast, ← cs.getLast?⟩

/-- A rule about ratios of affine quantities. -/
def proportionRule (us : List Nat) : Data → Option Proportion.Formula
  | e!["and", p, q] => do some (.both (← proportionRule us p) (← proportionRule us q))
  | e!["or", p, q] => do some (.either (← proportionRule us p) (← proportionRule us q))
  | e!["eq", e!["div", m, n], r] => do some (.ratio (← affine us m) (← affine us n) (← fraction r))
  | _ => none
termination_by structural d => d

/-- The rule and the observed quantity, in the unknowns that either names. -/
def proportions (rule o : Data) : Option Proportion.Problem := do
  let us := unknowns (varNames rule ++ varNames o)
  some ⟨us.length, ← proportionRule us rule, ← affine us o⟩

/-- The rows are the rational numbers. -/
def ratio (q : Statement) : Option Reference :=
  match q.scope with
  | .ratio => (ratioRule q.rule).bind fun (p, f) =>
    asked none (fun x => p x = true) .classifySize (onlyX f.space.cost) atMost q.request
  | .observe o => (proportions q.rule o).bind fun p =>
    asked none (fun x => p.holds x) .classifySize (onlyX p.space.cost) atMost q.request
  | _ => none

/-! ### Named coordinates -/

/-- The rows have one value for each name. -/
def rowsOf {X : Type} (scope : Option (X → Prop)) (shape : Question X Ask.Shape)
    (names : List (Nat × Entry X)) (rule : Data) : Request → Option Reference :=
  let holds (d : Data) : Option (X → Prop) :=
    ((term names d).bind Entry.bit).map fun p r => p r = true
  fun request => (holds rule).bind fun p =>
    asked scope p shape (fun c => (term names c).bind Entry.integer) holds request

/-- Each name has a list of values or a range. -/
def domains (q : Statement) : Option Reference :=
  match q.scope with
  | .named ds => (choices ds).bind fun as =>
    let ns := as.map (·.name)
    if distinct ns then
      rowsOf (some (within as)) .classify (coordinates ns (as.map (·.kind)) fun r => r) q.rule
        q.request
    else none
  | _ => none

/-- Each name stands for any integer. -/
def integers (q : Statement) : Option Reference :=
  match q.scope with
  | .integers ns => (names ns).bind fun ns =>
    if distinct ns then
      rowsOf none .classifySize
        (coordinates (sorted ns) (Kind.integers ns) fun r : Row (Kind.integers ns) => r) q.rule
        q.request
    else none
  | _ => none

/-- Each name stands for true or false. -/
def booleans (q : Statement) : Option Reference :=
  match q.scope with
  | .booleans ns => (names ns).bind fun ns =>
    if distinct ns then
      let holds (d : Data) : Option (Logic.Bits ns.length → Prop) :=
        (condition (bit ns.length ns) d).map fun p r => p r = true
      (holds q.rule).bind fun p =>
        asked none p .classifySize
          (fun
            | e!["weights" | ws] => (each int ws).bind fun ws =>
              if ws.length = ns.length then some (weight ns.length ws) else none
            | _ => none)
          holds q.request
    else none
  | _ => none

/-- Each name stands for a set or a relation on finite universes. -/
def sets (q : Statement) : Option Reference :=
  match q.scope with
  | .sets us vs => (universes us).bind fun us => (each (declaration us) vs).bind fun ds =>
    if distinct (us.map (·.1)) && distinct (ds.map (·.1)) then
      let layout := Sets.layout (schema us ds)
      let names := chosen us ds layout.decode
      let holds (d : Data) : Option (Logic.Bits layout.width → Prop) :=
        (condition (relation us names) d).map fun p r => p r = true
      (holds q.rule).bind fun p =>
        asked none p .classifySize (objective names) holds q.request
    else none
  | _ => none

end Problema.Reading

namespace Problema
variable [Parameters]

/-- One subject of the dictionary: the word that its questions start with, and
what they mean. -/
structure Topic where
  word : Nat
  read : Statement → Option Reference

/-- The word that a question starts with. Questions with names start with the
word that declares them in JSON. -/
def Statement.topic (q : Statement) : Nat :=
  match q.scope with
  | .integer => w!"integer"
  | .ratio => w!"ratio"
  | .observe _ => w!"ratio"
  | .named _ => w!"domains"
  | .integers _ => w!"integers"
  | .booleans _ => w!"booleans"
  | .sets _ _ => w!"sets"
  | .result => Wording.head q.rule

namespace Topic

/-- The meaning of a question under one topic. -/
def meaning (t : Topic) (q : Statement) : Option Reference :=
  if q.topic = t.word then t.read q else none

/-- Questions about a list of exact results. -/
def family (word : Nat) (read : Items → Option Reading.Values) : Topic where
  word := word
  read q := match q.scope, q.rule with
    | .result, .list (.cons _ xs) => (read xs).bind fun values => Reading.results values q.request
    | _, _ => none

def integer : Topic := ⟨w!"integer", Reading.integer⟩
def ratio : Topic := ⟨w!"ratio", Reading.ratio⟩
def domains : Topic := ⟨w!"domains", Reading.domains⟩
def integers : Topic := ⟨w!"integers", Reading.integers⟩
def booleans : Topic := ⟨w!"booleans", Reading.booleans⟩
def sets : Topic := ⟨w!"sets", Reading.sets⟩
def values : Topic := family w!"values" (Reading.each Reading.fraction)

/-! Algebra. -/
def linsolve : Topic := family w!"linsolve" Reading.linsolve
def fieldsolve : Topic := family w!"fieldsolve" Reading.fieldsolve
def subspaces : Topic := family w!"subspaces" Reading.subspaces
def spectrum : Topic := family w!"spectrum" Reading.spectrum
def factors : Topic := family w!"factors" Reading.factors
def polyroots : Topic := family w!"polyroots" Reading.polyroots
def matrices : Topic := family w!"matrices" Reading.matrices
def polynomial : Topic := family w!"polynomial" Reading.polynomial
def ringpoly : Topic := family w!"ringpoly" Reading.ringpoly
def equations : Topic := family w!"equations" Reading.equations
def polysys : Topic := family w!"polysys" Reading.polysys
def radicals : Topic := family w!"radicals" Reading.radicals
def finitegroups : Topic := family w!"finitegroups" Reading.finitegroups
def rings : Topic := family w!"rings" Reading.rings
def extensions : Topic := family w!"extensions" Reading.extensions
def symmetry : Topic := family w!"symmetry" Reading.symmetry
def trigpoly : Topic := family w!"trigpoly" Reading.trigpoly
def divisors : Topic := family w!"divisors" Reading.divisors
def nonlinear : Topic := family w!"nonlinear" Reading.nonlinear
def summation : Topic := family w!"summation" Reading.summation
def recurrence : Topic := family w!"recurrence" Reading.recurrence
def generating : Topic := family w!"generating" Reading.generating
def counting : Topic := family w!"counting" Reading.counting

/-! Analysis and topology. -/
def approach : Topic := family w!"approach" Reading.approach
def continuity : Topic := family w!"continuity" Reading.continuity
def derivatives : Topic := family w!"derivatives" Reading.derivatives
def integrals : Topic := family w!"integrals" Reading.integrals
def convergence : Topic := family w!"convergence" Reading.convergence
def ode : Topic := family w!"ode" Reading.ode
def pde : Topic := family w!"pde" Reading.pde
def evolution : Topic := family w!"evolution" Reading.evolution
def signs : Topic := family w!"signs" Reading.signs
def piecewise : Topic := family w!"piecewise" Reading.piecewise
def regions : Topic := family w!"regions" Reading.regions
def projections : Topic := family w!"projections" Reading.projections
def compactness : Topic := family w!"compactness" Reading.compactness
def topology : Topic := family w!"topology" Reading.topology
def components : Topic := family w!"components" Reading.components
def homeomorphism : Topic := family w!"homeomorphism" Reading.homeomorphism
def measure : Topic := family w!"measure" Reading.measure

/-! Geometry. -/
def coordinate : Topic := family w!"coordinate" Reading.coordinate
def plane : Topic := family w!"plane" Reading.plane
def triangles : Topic := family w!"triangles" Reading.triangles
def rotations : Topic := family w!"rotations" Reading.rotations
def solids : Topic := family w!"solids" Reading.solids

/-! Chance. -/
def probabilities : Topic := family w!"probabilities" Reading.probabilities
def moments : Topic := family w!"moments" Reading.moments
def regression : Topic := family w!"regression" Reading.regression
def estimation : Topic := family w!"estimation" Reading.estimation
def inference : Topic := family w!"inference" Reading.inference
def distribution : Topic := family w!"distribution" Reading.distribution

/-! Logic. -/
def quantified : Topic := family w!"quantified" Reading.quantified
def induction : Topic := family w!"induction" Reading.induction
def conjectures : Topic := family w!"conjectures" Reading.conjectures

end Topic

/-- The whole dictionary. -/
def dictionary : List Topic := [
  .integer, .ratio, .domains, .integers, .booleans, .sets, .values, .linsolve, .fieldsolve,
  .subspaces, .spectrum, .factors, .polyroots, .matrices, .polynomial, .ringpoly, .equations,
  .polysys, .radicals, .finitegroups, .rings, .extensions, .symmetry, .trigpoly, .divisors,
  .nonlinear, .summation, .recurrence, .generating, .counting, .approach, .continuity, .derivatives,
  .integrals, .convergence, .ode, .pde, .evolution, .signs, .piecewise, .regions, .projections,
  .compactness, .topology, .components, .homeomorphism, .measure, .coordinate, .plane, .triangles,
  .rotations, .solids, .probabilities, .moments, .regression, .estimation, .inference,
  .distribution, .quantified, .induction, .conjectures]

/-- The words of the dictionary. -/
def Topic.words : List Nat := [
  w!"integer", w!"ratio", w!"domains", w!"integers", w!"booleans", w!"sets", w!"values",
  w!"linsolve", w!"fieldsolve", w!"subspaces", w!"spectrum", w!"factors", w!"polyroots",
  w!"matrices", w!"polynomial", w!"ringpoly", w!"equations", w!"polysys", w!"radicals",
  w!"finitegroups", w!"rings", w!"extensions", w!"symmetry", w!"trigpoly", w!"divisors",
  w!"nonlinear", w!"summation", w!"recurrence", w!"generating", w!"counting", w!"approach",
  w!"continuity", w!"derivatives", w!"integrals", w!"convergence", w!"ode", w!"pde", w!"evolution",
  w!"signs", w!"piecewise", w!"regions", w!"projections", w!"compactness", w!"topology",
  w!"components", w!"homeomorphism", w!"measure", w!"coordinate", w!"plane", w!"triangles",
  w!"rotations", w!"solids", w!"probabilities", w!"moments", w!"regression", w!"estimation",
  w!"inference", w!"distribution", w!"quantified", w!"induction", w!"conjectures"]

theorem Topic.words_eq : dictionary.map Topic.word = words := rfl

omit [Parameters] in
theorem Topic.words_distinct : words.Nodup := by decide +kernel

/-- What a question means: the entry of its topic. -/
def meaning (q : Statement) : Option Reference :=
  (dictionary.find? fun t => t.word == q.topic).bind fun t => t.read q

omit [Parameters] in
theorem Topic.find {t : Topic} : (ts : List Topic) → (ts.map Topic.word).Nodup → t ∈ ts →
    ts.find? (fun u => u.word == t.word) = some t
  | [], _, h => nomatch h
  | u :: us, hd, h => by
    have hd := List.nodup_cons.mp hd
    by_cases e : u.word = t.word
    · have : t = u := by
        rcases List.mem_cons.mp h with h | h
        · exact h
        · exact (hd.1 (e ▸ List.mem_map_of_mem h)).elim
      simp [this]
    · have hu : t ∈ us := by
        rcases List.mem_cons.mp h with h | h
        · exact (e (h ▸ rfl)).elim
        · exact h
      simp [e, find us hd.2 hu]

/-- A meaning under one topic is the meaning in the whole dictionary. -/
theorem Topic.whole {t : Topic} (h : t ∈ dictionary) {q : Statement} {r : Reference}
    (hr : t.meaning q = some r) : Problema.meaning q = some r := by
  unfold Topic.meaning at hr
  split at hr
  · next e =>
    unfold Problema.meaning
    rw [e, Topic.find dictionary (Topic.words_eq ▸ Topic.words_distinct) h]
    exact hr
  · contradiction

end Problema
