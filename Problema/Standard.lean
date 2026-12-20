import Problema.Arrangement
import Problema.Graph
import Problema.Network
import Problema.Composition
import Problema.Systems
import Problema.Quadratic
import Problema.Power
import Problema.Unions
import Problema.Fractions
import Problema.Ratios
import Problema.Probability
import Problema.Moments
import Problema.Regression
import Problema.Estimation

namespace Problema.Standard

/- Single integers. The source predicates are direct, while the engine
   computes endpoints or tests the two possible roots. -/
def scalar (p : Int → Prop) (b : Int) : Spec Int :=
  ⟨none, p, id, (· ≤ b), .integer⟩

def integer (s : IntSpace) (b : Int) : Engine Int :=
  ⟨scalar s.holds b, s.choose, s.single, s.enumerate, s.cardinality,
    s.minimum, s.maximum, s.upper b, s.shape⟩

namespace Bands

def reference (i : Expr × Int) := scalar i.1.holds i.2
def run (i : Expr × Int) := integer (IntSpace.band i.1.norm) i.2

theorem composable : Composable reference run :=
  certify fun i => congrArg (fun p => scalar p i.2) (IntSpace.band_exact i.1)

theorem complete : Complete reference run := composable.1

end Bands

namespace Unions

def reference (i : Region × Int) := scalar i.1.holds i.2
def run (i : Region × Int) : Engine Int :=
  let s := i.1.space
  ⟨scalar s.holds i.2, s.choose, s.single, s.enumerate, s.cardinality,
    s.minimum, s.maximum, s.upper i.2, s.shape⟩

theorem composable : Composable reference run :=
  certify fun i => congrArg (fun p => scalar p i.2) i.1.exact

theorem complete : Complete reference run := composable.1

end Unions

namespace Rationals

open Fraction

structure Input where
  terms : List Term
  bound : Term

def reference (i : Input) : Spec Rat :=
  let d := domain (i.terms.map Term.eval)
  ⟨none, fun x => ∃ t ∈ i.terms, t.denotes x, rank d.values,
    fun x => ∃ y, i.bound.denotes y ∧ x ≤ y, .finite⟩

def solve (d : Domain Rat) (b : Option Rat) : Engine Rat :=
  let score := rank d.values
  let claim := upper b
  ⟨⟨none, d.holds, score, fun x => claim x = true, .finite⟩,
    d.choose, d.single, d.enumerate, d.cardinality, d.optimum score,
    d.optimum (fun x => -score x), d.checkAll claim, d.shape⟩

def run (i : Input) := solve (domain (i.terms.map Term.eval)) i.bound.eval

theorem composable : Composable reference run :=
  certify fun i => by
    unfold reference
    rw [Fraction.exact,show (fun x => ∃ y, i.bound.denotes y ∧ x ≤ y) =
      (fun x => upper i.bound.eval x = true) from funext fun x => propext (upper_exact _ x)]
    rfl

theorem complete : Complete reference run := composable.1

def values (xs : List (Option Rat)) (b : Option Rat) : Spec Rat :=
  ⟨none, fun x => some x ∈ xs, rank (domain xs).values,
    fun x => ∃ y, b = some y ∧ x ≤ y, .finite⟩

theorem agree (xs ys : List (Option Rat)) (b : Option Rat) (h : xs = ys) :
    values xs b = (solve (domain ys) b).model := by
  unfold values
  rw [h, show (fun x => ∃ y, b = some y ∧ x ≤ y) =
    (fun x => upper b x = true) from by
      funext x; simp [upper,Option.any_eq_true]]
  rfl

end Rationals

namespace Events

open Probability Fraction

structure Input where
  weights : List (Option Rat)
  queries : List Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (reading i.weights i.queries) i.bound

def run (i : Input) := Rationals.solve (domain (Probability.solve i.weights i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Probability.exact i.weights i.queries)

theorem complete : Complete reference run := composable.1

end Events

namespace Moments

structure Input where
  weights : Moment.Column
  queries : List Moment.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (Moment.reading i.weights i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Moment.solve i.weights i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Moment.exact i.weights i.queries)

theorem complete : Complete reference run := composable.1

end Moments

namespace Regressions

structure Input where
  weights : Moment.Column
  x : Moment.Column
  y : Moment.Column
  queries : List Regression.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  let xs := Regression.reading i.weights i.x i.y i.queries
  { Rationals.values xs i.bound with
    rule := Regression.denotes i.weights i.x i.y i.queries }

def run (i : Input) :=
  let xs := Regression.solve i.weights i.x i.y i.queries
  Rationals.solve (Fraction.domain xs) i.bound

theorem composable : Composable reference run :=
  certify fun i => by
    unfold reference
    rw [show Regression.denotes i.weights i.x i.y i.queries =
      (fun z => some z ∈ Regression.reading i.weights i.x i.y i.queries) from
        funext fun z => propext (Regression.identified _ _ _ _ z).symm]
    exact Rationals.agree _ _ i.bound (Regression.exact i.weights i.x i.y i.queries)

theorem complete : Complete reference run := composable.1

end Regressions

namespace Estimators

structure Input where
  design : Estimation.Design
  queries : List Estimation.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  let xs := Estimation.reading i.design i.queries
  { Rationals.values xs i.bound with rule := Estimation.denotes i.design i.queries }

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Estimation.solve i.design i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => by
    unfold reference
    rw [show Estimation.denotes i.design i.queries =
      (fun z => some z ∈ Estimation.reading i.design i.queries) from
        funext fun z => propext (Estimation.identified _ _ z).symm]
    exact Rationals.agree _ _ i.bound (Estimation.exact i.design i.queries)

theorem complete : Complete reference run := composable.1

end Estimators

namespace Ratios

structure Input where
  formula : Ratio.Formula
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  ⟨none, i.formula.holds, i.formula.space.cost,
    fun x => Fraction.upper i.bound x = true, .size⟩

def run (i : Input) : Engine Rat :=
  let s := i.formula.space
  ⟨⟨none, s.holds, s.cost, fun x => Fraction.upper i.bound x = true, .size⟩,
    s.choose, s.single, s.enumerate, s.cardinality, s.minimum, s.maximum,
    s.upper i.bound, s.shape⟩

theorem composable : Composable reference run :=
  certify fun i => by
    unfold reference
    rw [i.formula.exact]
    rfl

theorem complete : Complete reference run := composable.1

end Ratios

namespace Squares

def reference (i : Int × Int) := scalar (square i.1) i.2
def run (i : Int × Int) := integer (IntSpace.squares i.1) i.2

theorem composable : Composable reference run :=
  certify fun i => congrArg (fun p => scalar p i.2) (IntSpace.squares_exact i.1)

theorem complete : Complete reference run := composable.1

end Squares

namespace Quadratics

structure Input where
  a : Int
  b : Int
  c : Int
  bound : Int

def reference (i : Input) := scalar (quadratic i.a i.b i.c) i.bound
def run (i : Input) := integer (Quadratic.space i.a i.b i.c) i.bound

theorem composable : Composable reference run :=
  certify fun i => congrArg (fun p => scalar p i.bound) (Quadratic.exact i.a i.b i.c)

theorem complete : Complete reference run := composable.1

end Quadratics

namespace Powers

structure Input where
  exponent : Int
  target : Int
  bound : Int

def reference (i : Input) := scalar (power i.exponent i.target) i.bound
def run (i : Input) := integer (Power.space i.exponent i.target) i.bound

theorem composable : Composable reference run :=
  certify fun i => congrArg (fun p => scalar p i.bound) (Power.exact i.exponent i.target)

theorem complete : Complete reference run := composable.1

end Powers

namespace Products

/-- Finite input syntax. No enumeration of the product or its solutions is
    required from the caller. A leaf listing names distinct labels. -/
inductive Pool : Type → Type 1 where
  | items {X : Type} (xs : List X) (distinct : xs.Nodup) : Pool X
  | range (lo hi : Int) : Pool Int
  | product {X Y : Type} (l : Pool X) (r : Pool Y) : Pool (X × Y)
  | filter {X : Type} (d : Pool X) (test : X → Bool) : Pool X

namespace Pool

def contains : {X : Type} → Pool X → X → Prop
  | _, .items xs _, x => x ∈ xs
  | _, .range l h, x => l ≤ x ∧ x ≤ h
  | _, .product l r, x => l.contains x.1 ∧ r.contains x.2
  | _, .filter d f, x => d.contains x ∧ f x = true

def compile : {X : Type} → Pool X → Domain X
  | _, .items xs h => .ofList xs h
  | _, .range l h => .interval l h
  | _, .product l r => l.compile.product r.compile
  | _, .filter d f => d.compile.restrict f

theorem exact {X : Type} (d : Pool X) : d.contains = d.compile.holds := by
  induction d with
  | items xs h => rfl
  | range l h => rfl
  | product l r hl hr =>
    funext x
    simp only [contains, compile, Domain.product, hl, hr]
  | filter d f hd =>
    funext x
    simp only [contains, compile, Domain.restrict, hd]

end Pool

structure Input (X : Type) where
  pool : Pool X
  test : X → Bool
  cost : X → Int
  claim : X → Bool

variable {X : Type}

def reference (i : Input X) : Spec X :=
  ⟨some i.pool.contains, fun x => i.test x = true, i.cost, fun x => i.claim x = true, .finite⟩

def run (i : Input X) : Engine X :=
  let d := i.pool.compile
  let sol := d.restrict i.test
  ⟨⟨some d.holds, fun x => i.test x = true, i.cost, fun x => i.claim x = true, .finite⟩,
    sol.choose, sol.single, sol.enumerate, sol.cardinality, sol.optimum i.cost,
    sol.optimum (fun x => -i.cost x), sol.checkAll i.claim, sol.shape⟩

theorem composable (X : Type) : Composable (reference (X := X)) run :=
  certify fun i => by unfold reference; rw [i.pool.exact]; rfl

theorem complete (X : Type) : Complete (reference (X := X)) run := (composable X).1

end Products

namespace Lines
open Lattice

/-- Admissibility is geometric and decidable from the equations. No
    elimination certificate, parameterization or answer is an input. -/
structure Input (n m : Nat) where
  system : System n m
  cost : Form n
  claim : List (Form n)
  thin : Thin (equations system.equalities)

variable {n m : Nat}

def spec (p : Row n → Prop) (i : Input n m) : Spec (Row n) :=
  ⟨none, p, i.cost, bounds i.claim, .size⟩

def reference (i : Input n m) := spec i.system.holds i

def engine (i : Input n m) (l : Line i.system.holds) : Engine (Row n) :=
  let b := l.link
  let e := l.region
  let p := Reduction.image e.holds b.forward
  have eq : i.system.holds = p := (funext fun x => propext (b.image_exact x)).symm
  let mapped : Reduction e.holds p :=
    ⟨b.forward, b.inverse, fun k => by rw [← eq]; exact b.exact k,
      fun y hy => b.right y (eq.symm ▸ hy)⟩
  let line : Line p := ⟨l.a, l.b, e, mapped, l.points⟩
  let count := mapped.count e.count
  ⟨spec p i, mapped.one e.choose, mapped.unique e.single, mapped.all, count,
    line.optimum i.cost, Decision.relabel (by
      change Ask.optimize p (i.cost.scale (-1)) = Ask.optimize p (fun x => -i.cost x)
      simp [Form.scale]) (line.optimum (i.cost.scale (-1))),
    line.universal i.claim, count.shape⟩

def run (i : Input n m) := engine i (i.system.solve i.thin)

theorem composable (n m : Nat) : Composable (reference (n := n) (m := m)) run :=
  certify fun i => congrArg (fun p => spec p i)
    (funext fun x => propext ((i.system.solve i.thin).link.image_exact x).symm)

theorem complete (n m : Nat) : Complete (reference (n := n) (m := m)) run :=
  (composable n m).1

end Lines

namespace Booleans
open Logic

/-- All Boolean predicates on n declared bits, including arbitrary
    compositions. The environment outside the declaration is false. -/
structure Input (n : Nat) where
  rule : Test
  weights : List Int
  claim : Test

variable {n : Nat}

def spec (i : Input n) (p : Bits n → Prop) : Spec (Bits n) :=
  ⟨none, p, score n i.weights, holds n i.claim, .size⟩

def reference (i : Input n) := spec i (holds n i.rule)

def run (i : Input n) : Engine (Bits n) :=
  let t := compile n i.rule blank
  let d : Domain (Bits n) := ⟨fun x => t.eval x = true, t.rows, t.member, t.distinct⟩
  let count : Decision (Ask.count d.holds) :=
    ⟨some (some t.size), show Certified _ _ from ⟨trivial, d.count _ t.length⟩⟩
  let cost := score n i.weights
  ⟨spec i d.holds, d.choose, d.single,
    ⟨some d.holds, show Certified (Ask.all d.holds) _ from ⟨trivial, fun _ => Iff.rfl⟩⟩,
    count, d.optimum cost, d.optimum (fun x => -cost x),
    d.checkAll (fun x => i.claim (fill n x blank)), count.shape⟩

theorem composable (n : Nat) : Composable (reference (n := n)) run := by
  apply certify
  intro i
  apply congrArg (spec i)
  funext x
  change holds n i.rule x = ((compile n i.rule blank).eval x = true)
  rw [compiled]
  rfl

theorem complete (n : Nat) : Complete (reference (n := n)) run := (composable n).1

end Booleans
namespace Sets
open Problema.Sets

/-- Inputs range over every finite collection of unary sets and binary
    relations, with any decidable test, integer objective and claim. -/
structure Input (s : Schema) where
  rule : Values s → Bool
  cost : Values s → Int
  claim : Values s → Bool

variable {s : Schema}

def reference (i : Input s) : Spec (Values s) :=
  ⟨none, fun x => i.rule x = true, i.cost, fun x => i.claim x = true, .size⟩

def run (i : Input s) : Engine (Values s) :=
  let d := (layout s).domain.restrict i.rule
  let count := d.cardinality
  ⟨⟨none, d.holds, i.cost, fun x => i.claim x = true, .size⟩,
    d.choose, d.single, d.enumerate, count, d.optimum i.cost,
    d.optimum (fun x => -i.cost x), d.checkAll i.claim, count.shape⟩

theorem composable (s : Schema) : Composable (reference (s := s)) run := by
  apply certify
  intro i
  have eq : (fun x => i.rule x = true) = ((layout s).domain.restrict i.rule).holds := by
    funext x
    exact propext ⟨fun h => ⟨trivial,h⟩, And.right⟩
  unfold reference
  rw [eq]
  rfl

theorem complete (s : Schema) : Complete (reference (s := s)) run := (composable s).1

end Sets

/-- A structural constraint on a finite function, followed by any additional
    filter. The domain contains each function exactly once. -/
def functionEngine {n k : Nat} (valid rule : (Fin n → Fin k) → Bool)
    (cost : (Fin n → Fin k) → Int) (claim : (Fin n → Fin k) → Bool) :
    Engine (Fin n → Fin k) :=
  let d := ((Coloring.functions k n).val.restrict valid).restrict rule
  let count := d.cardinality
  ⟨⟨none, d.holds, cost, fun f => claim f = true, .size⟩,
    d.choose, d.single, d.enumerate, count, d.optimum cost,
    d.optimum (fun x => -cost x), d.checkAll claim, count.shape⟩

namespace Colorings
open Coloring

structure Input (v k : Nat) where
  edges : Problema.Sets.Grid v v
  rule : (Fin v → Fin k) → Bool
  cost : (Fin v → Fin k) → Int
  claim : (Fin v → Fin k) → Bool

variable {v k : Nat}

def reference (i : Input v k) : Spec (Fin v → Fin k) :=
  ⟨none, fun f => Proper i.edges f ∧ i.rule f = true,
    i.cost, fun f => i.claim f = true, .size⟩

def run (i : Input v k) : Engine (Fin v → Fin k) :=
  functionEngine (fun f => check (paint f) i.edges) i.rule i.cost i.claim

theorem composable (v k : Nat) : Composable (reference (v := v) (k := k)) run := by
  apply certify
  intro i
  simp only [reference, run, functionEngine, Domain.restrict, check_paint, (functions k v).property, true_and]

theorem complete (v k : Nat) : Complete (reference (v := v) (k := k)) run :=
  (composable v k).1

end Colorings

namespace Arrangements
open Arrangement

structure Input (n k : Nat) where
  counts : Fin k → Int
  rule : (Fin n → Fin k) → Bool
  cost : (Fin n → Fin k) → Int
  claim : (Fin n → Fin k) → Bool

variable {n k : Nat}

def reference (i : Input n k) : Spec (Fin n → Fin k) :=
  ⟨none, fun f => Matches i.counts f ∧ i.rule f = true,
    i.cost, fun f => i.claim f = true, .size⟩

def run (i : Input n k) : Engine (Fin n → Fin k) :=
  functionEngine (fun f => check (Coloring.paint f) i.counts) i.rule i.cost i.claim

theorem composable (n k : Nat) : Composable (reference (n := n) (k := k)) run := by
  apply certify
  intro i
  simp only [reference, run, functionEngine, Domain.restrict, check_paint,
    (Coloring.functions k n).property, true_and]

theorem complete (n k : Nat) : Complete (reference (n := n) (k := k)) run :=
  (composable n k).1

end Arrangements
namespace Graphs
open Problema.Sets

structure Input (s : Schema) where
  rule : Graph.Test (Values s)
  cost : Values s → Int
  claim : Graph.Test (Values s)

variable {s : Schema}

def reference (i : Input s) : Spec (Values s) :=
  ⟨none, i.rule.holds, i.cost, i.claim.holds, .size⟩

def run (i : Input s) : Engine (Values s) :=
  Sets.run ⟨i.rule.eval, i.cost, i.claim.eval⟩

theorem composable (s : Schema) : Composable (reference (s := s)) run := by
  apply certify
  intro i
  simp only [reference, run, Sets.run, Domain.restrict, Codec.domain, true_and,
    Graph.Test.correct]

theorem complete (s : Schema) : Complete (reference (s := s)) run := (composable s).1

end Graphs
namespace Networks
open Problema.Sets

structure Input (s : Schema) where
  rule : Network.Test (Values s)
  cost : Values s → Int
  claim : Network.Test (Values s)

variable {s : Schema}

def reference (i : Input s) : Spec (Values s) :=
  ⟨none, i.rule.holds, i.cost, i.claim.holds, .size⟩

def run (i : Input s) : Engine (Values s) :=
  Sets.run ⟨i.rule.eval, i.cost, i.claim.eval⟩

theorem composable (s : Schema) : Composable (reference (s := s)) run := by
  apply certify
  intro i
  simp only [reference, run, Sets.run, Domain.restrict, Codec.domain, true_and,
    Network.Test.correct]

theorem complete (s : Schema) : Complete (reference (s := s)) run := (composable s).1

end Networks

end Problema.Standard
