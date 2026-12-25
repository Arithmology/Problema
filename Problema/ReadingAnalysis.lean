import Problema.Reading
import Problema.FunctionLimit
import Problema.Continuous
import Problema.Derivative
import Problema.Integral
import Problema.Convergence
import Problema.ODE
import Problema.PDE
import Problema.Evolution
import Problema.SignChart
import Problema.Piecewise
import Problema.IntegerRegion
import Problema.IntProjection
import Problema.Compact
import Problema.Topology
import Problema.Connected
import Problema.Homeomorphism
import Problema.Measure
/-!
The dictionary for analysis, ordered sets, finite spaces and measures.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-! ### Limits of functions -/

/-- A polynomial or a quotient of two polynomials. -/
def branch : Data → Option FunctionLimit.Branch
  | e!["over", a, b] => do some ⟨← column w!"values" a, ← column w!"values" b⟩
  | p => do some ⟨← column w!"values" p, [some 1]⟩

/-- One formula, or one for the left side and one for the right side. -/
def branches : Items → Option FunctionLimit.Formula
  | i![f] => do some (.single (← branch f))
  | i![l, r] => do some (.split (← branch l) (← branch r))
  | _ => none

def approachQuery : Data → Option FunctionLimit.Query
  | e!["leftlimit", a | fs] => do some ⟨.left, ← fraction a, ← branches fs⟩
  | e!["rightlimit", a | fs] => do some ⟨.right, ← fraction a, ← branches fs⟩
  | e!["limit", a | fs] => do some ⟨.both, ← fraction a, ← branches fs⟩
  | _ => none

def approach (qs : Items) : Option Values := do
  some (FunctionLimit.reading (← each approachQuery qs))

/-! ### Continuity -/

def continuityQuery : Data → Option (Option Continuous.Query)
  | e!["extendat", a | fs] => do some (Continuous.join (← fraction a) (← branches fs) none)
  | e!["continuousat", a, z | fs] => do
    some (Continuous.join (← fraction a) (← branches fs) (some (← fraction z)))
  | e!["pointwise", a, b, p] => do
    some (Continuous.sequence false (← fraction a) (← fraction b) (← column w!"values" p) [] none)
  | e!["pointwise", a, b, p, q] => do
    some (Continuous.sequence false (← fraction a) (← fraction b) (← column w!"values" p)
      (← column w!"values" q) none)
  | e!["uniformly", a, b, p] => do
    some (Continuous.sequence true (← fraction a) (← fraction b) (← column w!"values" p) [] none)
  | e!["uniformly", a, b, p, q] => do
    some (Continuous.sequence true (← fraction a) (← fraction b) (← column w!"values" p)
      (← column w!"values" q) none)
  | e!["pointvalue", a, b, p, q, x] => do
    some (Continuous.sequence false (← fraction a) (← fraction b) (← column w!"values" p)
      (← column w!"values" q) (some (← fraction x)))
  | e!["uniformvalue", a, b, p, q, x] => do
    some (Continuous.sequence true (← fraction a) (← fraction b) (← column w!"values" p)
      (← column w!"values" q) (some (← fraction x)))
  | _ => none

def continuity (qs : Items) : Option Values := do
  some (Continuous.reading (← each continuityQuery qs))

/-! ### Derivatives and integrals of polynomials -/

def derivativesQuery : Data → Option Derivative.Query
  | e!["differentiate", k, a] => do some (.differentiate (← nat k) (← fraction a))
  | e!["tangent", a, b] => do some (.tangent (← fraction a) (← fraction b))
  | e!["stationary"] => some .stationary
  | e!["minima"] => some (.extrema true false)
  | e!["maxima"] => some (.extrema false false)
  | e!["minvalues"] => some (.extrema true true)
  | e!["maxvalues"] => some (.extrema false true)
  | _ => none

def derivatives : Items → Option Values
  | i![p | qs] => do
    some (Derivative.reading (← column w!"values" p) (← each derivativesQuery qs))
  | _ => none

def integral : Data → Option Integral.Query
  | e!["integral", a, b, p] => do
    some (.interval (← fraction a) (← fraction b) (← column w!"values" p))
  | e!["primitive", c, t, p] => do
    some (.anchored (← fraction c) (← fraction t) (← column w!"values" p))
  | e!["add", a, b] => do some (.add (← integral a) (← integral b))
  | e!["sub", a, b] => do some (.sub (← integral a) (← integral b))
  | _ => none
termination_by structural d => d

def integrals (qs : Items) : Option Values := do
  some (Integral.reading (← each integral qs))

/-! ### Limits of sequences and infinite sums -/

/-- The geometric parts of a sequence and its other parts, which have the word `tail`. -/
def parts (tail : Nat) :
    Items → Option (List (Option Convergence.Mode) × List (Option Convergence.Tail))
  | .nil => some ([], [])
  | .cons (.list (.cons (.word w) xs)) rest => do
    let (modes, tails) ← parts tail rest
    match xs with
    | i![c, q] =>
      if w = w!"mode" then some (Convergence.mode (← fraction c) (← fraction q) :: modes, tails)
      else none
    | i![c, b, p] =>
      if w = tail then
        some (modes, Convergence.reciprocalTail (← fraction c) (← fraction b) (← nat p) :: tails)
      else none
    | _ => none
  | _ => none

def convergenceQuery (converges : Bool) : Data → Option (Option Convergence.Query)
  | e!["limit" | xs] => do
    let (modes, tails) ← parts w!"reciprocal" xs
    some (Convergence.query .limit converges modes tails)
  | e!["infinitesum" | xs] => do
    let (modes, tails) ← parts w!"telescope" xs
    some (Convergence.query .series converges modes tails)
  | _ => none

def convergence (qs : Items) : Option Values := do
  some (Convergence.reading (← each
    (fun | e!["converges", q] => convergenceQuery true q | q => convergenceQuery false q) qs))

/-! ### Differential equations -/

def odeCondition : Data → Option (Option ODE.Condition)
  | e!["pin", a, u] => do some (ODE.pin (← fraction a) (← fraction u))
  | e!["ends", a, u, b, v] => do
    some (ODE.ends (← fraction a) (← fraction u) (← fraction b) (← fraction v))
  | _ => none

def odeQuery : Data → Option ODE.Query
  | e!["differentiate", k, t] => do some (.jet (← nat k) (← fraction t))
  | e!["integral", a, b] => do some (.integral (← fraction a) (← fraction b))
  | _ => none

def ode : Items → Option Values
  | i![p, e!["conditions" | cs] | qs] => do
    some (ODE.reading (← column w!"values" p) (← each odeCondition cs) (← each odeQuery qs))
  | _ => none

def pdeQuery : Data → Option PDE.Query
  | e!["value", x, t] => do some (.value, ← fraction x, ← fraction t)
  | e!["partialx", x, t] => do some (.partialx, ← fraction x, ← fraction t)
  | e!["partialt", x, t] => do some (.partialt, ← fraction x, ← fraction t)
  | _ => none

def pde : Items → Option Values
  | i![e!["transport", speed, source], e!["initial", start, profile] | qs] => do
    some (PDE.reading (← column w!"values" speed) (← column w!"values" source)
      (← fraction start) (← column w!"values" profile) (← each pdeQuery qs))
  | _ => none

/-! ### Polynomial evolution systems -/

/-- The place of a name in a list of names. -/
def index (n : Nat) : List Nat → Option Nat
  | [] => none
  | m :: ms => if n = m then some 0 else (index n ms).map (· + 1)

/-- How often to differentiate by t, and by which space variables. -/
def derivative (space : List Nat) : Items → Option (Nat × List Nat)
  | .nil => some (0, [])
  | .cons (.word v) vs => do
    let (k, js) ← derivative space vs
    if v = w!"t" then some (k + 1, js) else some (k, (← index v space) :: js)
  | .cons e!["t", n] vs => do
    let (k, js) ← derivative space vs
    some (k + (← nat n), js)
  | _ => none

/-- An unknown, or a derivative of it as in `d("u", "t", "x")`. -/
def jet (space unknowns : List Nat) : Data → Option Evolution.Jet
  | .word u => do some ⟨← index u unknowns, 0, []⟩
  | e!["d", .word u | vs] => do
    let (k, js) ← derivative space vs
    some ⟨← index u unknowns, k, js⟩
  | _ => none

/-- The time, a space variable, an unknown or a derivative. -/
def symbol (space unknowns : List Nat) : Data → Option Evolution.Symbol
  | .word v =>
    if v = w!"t" then some .time else
    match index v space with
    | some j => some (.space j)
    | none => (jet space unknowns (.word v)).map .jet
  | d => (jet space unknowns d).map .jet

/-- A space variable. -/
def coordinateOf (space : List Nat) : Data → Option Nat
  | .word v => index v space
  | _ => none

/-- A polynomial in the symbols that `atom` reads. A part without symbols is one number. -/
def evolutionExpr {α : Type} (atom : Data → Option α) : Data → Option (Evolution.Expr α)
  | e!["neg", a] =>
    (fraction e!["neg", a]).map .const <|> do
      some (.sub (.const (some 0)) (← evolutionExpr atom a))
  | e!["add", a, b] =>
    (fraction e!["add", a, b]).map .const <|> do
      some (.add (← evolutionExpr atom a) (← evolutionExpr atom b))
  | e!["sub", a, b] =>
    (fraction e!["sub", a, b]).map .const <|> do
      some (.sub (← evolutionExpr atom a) (← evolutionExpr atom b))
  | e!["mul", a, b] =>
    (fraction e!["mul", a, b]).map .const <|> do
      some (.mul (← evolutionExpr atom a) (← evolutionExpr atom b))
  | e!["pow", a, k] => do some (.pow (← evolutionExpr atom a) (← nat k))
  | x => (atom x).map .atom <|> (fraction x).map .const
termination_by structural x => x

/-- The unknown on the left side of an equation. -/
def unknown : Data → Option Nat
  | e!["equation", e!["d", .word u | _], _, _] => some u
  | _ => none

/-- The left side is a time derivative with as many initial expressions as its order. -/
def evolutionEquation (space unknowns : List Nat) : Data → Option Evolution.Equation
  | e!["equation", e!["d", _ | vs], rate, e!["initial" | us]] => do
    let initial ← each (evolutionExpr (coordinateOf space)) us
    if (← derivative [] vs).1 = initial.length then
      some ⟨initial, ← evolutionExpr (symbol space unknowns) rate⟩ else none
  | _ => none

/-- A group of observations at the start or another time, and at a point of space. -/
def station (space unknowns : List Nat) (start : Option Rat) : Data → Option Evolution.Station
  | e!["at", e!["t", t], e!["point" | xs] | us] => do
    some ⟨← fraction t, ← each fraction xs, ← each (evolutionExpr (jet space unknowns)) us⟩
  | e!["at", e!["t", t] | us] => do
    some ⟨← fraction t, [], ← each (evolutionExpr (jet space unknowns)) us⟩
  | e!["at", e!["point" | xs] | us] => do
    some ⟨start, ← each fraction xs, ← each (evolutionExpr (jet space unknowns)) us⟩
  | e!["at" | us] => do some ⟨start, [], ← each (evolutionExpr (jet space unknowns)) us⟩
  | _ => none

def name : Data → Option Nat
  | .word w => some w
  | _ => none

def evolutionSystem (space start equations stations : Items) : Option Values := do
  let space ← each name space
  let i![start] := start | none
  let start ← fraction start
  let unknowns ← each unknown equations
  some (Evolution.reading space.length start (← each (evolutionEquation space unknowns) equations)
    16 (← each (station space unknowns start) stations))

def evolution : Items → Option Values
  | i![e!["system", e!["start" | s], e!["space" | xs] | es] | gs] => evolutionSystem xs s es gs
  | i![e!["system", e!["start" | s] | es] | gs] => evolutionSystem .nil s es gs
  | _ => none

/-! ### Signs of rational functions -/

/-- Roots with their multiplicities, as in `roots(root(1, 2))`. -/
def roots : Data → Option SignChart.Roots
  | e!["roots" | rs] =>
    each (fun | e!["root", r, n] => do some (← fraction r, ← nat n) | _ => none) rs
  | _ => none

def sign (t : Fraction.Test) (c u w : Data) : Option (Option SignChart.Formula) := do
  some (SignChart.ratio t (← fraction c) (← roots u) (← roots w))

def signsExpr : Data → Option (Option SignChart.Formula)
  | e!["line"] => some (some .line)
  | e!["above", x] => do some (SignChart.cut .gt (← fraction x))
  | e!["below", x] => do some (SignChart.cut .lt (← fraction x))
  | e!["at", x] => do some (SignChart.cut .eq (← fraction x))
  | e!["atmost", x] => do some (SignChart.cut .le (← fraction x))
  | e!["atleast", x] => do some (SignChart.cut .ge (← fraction x))
  | e!["zero", c, u, w] => sign .eq c u w
  | e!["nonzero", c, u, w] => sign .ne c u w
  | e!["positive", c, u, w] => sign .gt c u w
  | e!["negative", c, u, w] => sign .lt c u w
  | e!["nonpositive", c, u, w] => sign .le c u w
  | e!["nonnegative", c, u, w] => sign .ge c u w
  | e!["and", p, q] => do some (SignChart.both (← signsExpr p) (← signsExpr q))
  | e!["or", p, q] => do some (SignChart.either (← signsExpr p) (← signsExpr q))
  | e!["not", p] => do some (SignChart.complement (← signsExpr p))
  | _ => none
termination_by structural d => d

/-- `edge` says whether the upper end is meant and whether it has to belong to the set. -/
def signsQuery : Data → Option SignChart.Query
  | e!["least", r] => do some (.edge false true, ← signsExpr r)
  | e!["greatest", r] => do some (.edge true true, ← signsExpr r)
  | e!["infimum", r] => do some (.edge false false, ← signsExpr r)
  | e!["supremum", r] => do some (.edge true false, ← signsExpr r)
  | e!["every", r] => do some (.every, ← signsExpr r)
  | e!["possible", r] => do some (.possible, ← signsExpr r)
  | _ => none

def signs : Items → Option Values
  | i![p | qs] => do some (SignChart.reading (← signsExpr p) (← each signsQuery qs))
  | _ => none

/-! ### Piecewise linear functions -/

def knot : Data → Option (Option Piecewise.Knot)
  | e!["absolute", x, y] => do some (Piecewise.absolute (← fraction x) (← fraction y))
  | e!["bend", x, y, z] => do some (Piecewise.bend (← fraction x) (← fraction y) (← fraction z))
  | _ => none

def piecewiseQuery : Data → Option (Piecewise.Query × Option Rat)
  | e!["roots", y] => do some (.roots, ← fraction y)
  | e!["points", y] => do some (.points, ← fraction y)
  | e!["starts", y] => do some (.starts, ← fraction y)
  | e!["ends", y] => do some (.ends, ← fraction y)
  | e!["flat", y] => do some (.flat, ← fraction y)
  | e!["lefttail", y] => do some (.lefttail, ← fraction y)
  | e!["righttail", y] => do some (.righttail, ← fraction y)
  | _ => none

def piecewise : Items → Option Values
  | i![slope, offset, e!["knots" | ks] | qs] => do
    some (Piecewise.reading (← fraction slope) (← fraction offset) (← each knot ks)
      (← each piecewiseQuery qs))
  | _ => none

/-! ### Integer points of a box between two levels -/

/-- 0 or 1. -/
def flag : Data → Option Bool
  | .int (.ofNat 0) => some false
  | .int (.ofNat 1) => some true
  | _ => none

def regionsQuery (d : Nat) : Data → Option IntegerRegion.Query
  | e!["population"] => some .population
  | e!["position" | xs] => do some (.position (← each fraction xs))
  | e!["unrank", k, j] => do some (.unrank (← fraction k) (← below d j))
  | e!["least" | xs] => do some (.extremum false (← each flag xs))
  | e!["greatest" | xs] => do some (.extremum true (← each flag xs))
  | _ => none

def regions : Items → Option Values
  | i![a, b, u, v | qs] => do
    let a ← column w!"lowers" a
    some (IntegerRegion.reading a (← column w!"uppers" b) (← fraction u) (← fraction v)
      (← each (regionsQuery a.length) qs))
  | _ => none

/-! ### Integers with quantifiers -/

def projectionsTerm : Data → Option (Option IntProjection.Term)
  | e!["axis"] => some (IntProjection.term none (some 1) (some 0))
  | e!["affine", a, b] => do some (IntProjection.term none (← fraction a) (← fraction b))
  | e!["offset", k, a, b] => do
    some (IntProjection.term (some (← nat k)) (← fraction a) (← fraction b))
  | e!["bound", k] => do some (IntProjection.term (some (← nat k)) (some 0) (some 0))
  | x => do some (IntProjection.term none (some 0) (← fraction x))

def comparison (t : Fraction.Test) (a b : Data) : Option (Option IntProjection.Formula) := do
  let a ← projectionsTerm a; let b ← projectionsTerm b
  some (a.bind fun x => b.map fun y => .cmp t x y)

def projectionsExpr : Data → Option (Option IntProjection.Formula)
  | e!["eq", a, b] => comparison .eq a b
  | e!["ne", a, b] => comparison .ne a b
  | e!["le", a, b] => comparison .le a b
  | e!["ge", a, b] => comparison .ge a b
  | e!["lt", a, b] => comparison .lt a b
  | e!["gt", a, b] => comparison .gt a b
  | e!["exists", p] => do let p ← projectionsExpr p; some (p.map .ex)
  | e!["forall", p] => do let p ← projectionsExpr p; some (p.map .univ)
  | e!["not", p] => do let p ← projectionsExpr p; some (p.map .neg)
  | e!["and", p, q] => do
    let p ← projectionsExpr p; let q ← projectionsExpr q
    some (p.bind fun x => q.map fun y => .conj x y)
  | e!["or", p, q] => do
    let p ← projectionsExpr p; let q ← projectionsExpr q
    some (p.bind fun x => q.map fun y => .disj x y)
  | e!["implies", p, q] => do
    let p ← projectionsExpr p; let q ← projectionsExpr q
    some (p.bind fun x => q.map fun y => .disj (.neg x) y)
  | _ => none
termination_by structural d => d

def projectionsQuery : Data → Option IntProjection.Query
  | e!["least"] => some .least
  | e!["greatest"] => some .greatest
  | e!["size"] => some .size
  | e!["possible"] => some .possible
  | e!["necessary"] => some .necessary
  | e!["above", x] => do some (.above (← fraction x))
  | e!["below", x] => do some (.below (← fraction x))
  | e!["among", xs] => do some (.among (← column w!"values" xs))
  | _ => none

def projections : Items → Option Values
  | i![p | qs] => do
    some (IntProjection.reading (← projectionsExpr p) (← each projectionsQuery qs))
  | _ => none

/-! ### Compact sets of points and converging tails -/

def tail : Data → Option (Option Compact.Tail)
  | e!["point", x] => do some (Compact.tail (← fraction x) (some (0 : Rat)))
  | e!["tail", x, y] => do some (Compact.tail (← fraction x) (← fraction y))
  | _ => none

def ball : Data → Option (Option Compact.Ball)
  | e!["ball", c, r] => do some (Compact.ball (← fraction c) (← fraction r))
  | _ => none

def compactnessQuery : Data → Option (Option Compact.Query)
  | e!["iscompact"] => some (some .compact)
  | e!["missinglimits"] => some (some .missing)
  | e!["gaps" | bs] => do let bs ← each ball bs; some ((bs.mapM id).map .gaps)
  | e!["covers" | bs] => do let bs ← each ball bs; some ((bs.mapM id).map .covers)
  | _ => none

def compactness : Items → Option Values
  | i![e!["tails" | ts] | qs] => do
    some (Compact.reading (← each tail ts) (← each compactnessQuery qs))
  | _ => none

/-! ### Finite spaces -/

/-- The points of `points(0, 2)` in a space with n points. -/
def region (n : Nat) (s : Data) : Option (Topology.Region n) := do
  let ids ← labels n w!"points" s
  some fun x => decide (x.val ∈ ids)

/-- The number of points of a space and the sets that generate its open sets. -/
def space : Data → Option ((n : Nat) × Topology.Family n)
  | e!["space", n | gs] => do let n ← nat n; some ⟨n, ← each (region n) gs⟩
  | _ => none

/-- A set of points, all points, or the points where a value is below a level. -/
def subset (n : Nat) : Data → Option (Option (Topology.Region n))
  | e!["sublevel", t, v] => do some (Topology.below (← fraction t) (← column w!"values" v))
  | e!["whole"] => some (some fun _ => true)
  | s => do some (some (← region n s))

def selection (n : Nat) : Data → Option (Topology.Selection n)
  | e!["neighborhood", x] => do some (.neighborhood (← place n x))
  | e!["closure", s] => do some (.closure (← selection n s))
  | e!["interior", s] => do some (.interior (← selection n s))
  | e!["boundary", s] => do some (.boundary (← selection n s))
  | e!["whole"] => none
  | s => do some (.given (← subset n s))
termination_by structural s => s

def topologyQuery (n : Nat) : Data → Option (Topology.Query n)
  | e!["members", s] => do some (.members (← selection n s))
  | e!["size", s] => do some (.size (← selection n s))
  | e!["open", s] => do some (.isOpen (← selection n s))
  | e!["closed", s] => do some (.isClosed (← selection n s))
  | e!["basis" | gs] => do some (.basis (← each (region n) gs))
  | e!["continuous", t, f] => do
    let ⟨m, gs⟩ ← space t
    some (.continuous m gs (← entries (← places m w!"map" f)))
  | _ => none

def topology : Items → Option Values
  | i![s | qs] => do
    let ⟨n, gs⟩ ← space s
    some (Topology.reading n gs (← each (topologyQuery n) qs))
  | _ => none

def componentsQuery (n : Nat) : Data → Option (Connected.Query n)
  | e!["component", x] => do some (.component (← place n x))
  | e!["same", x, y] => do some (.same (← place n x) (← place n y))
  | e!["clopen", s] => do some (.clopen (← region n s))
  | e!["connected"] => some .connected
  | e!["componentcount"] => some .count
  | e!["sizes"] => some .sizes
  | e!["representatives"] => some .representatives
  | e!["clopencount"] => some .clopencount
  | _ => none

def components : Items → Option Values
  | i![s, a | qs] => do
    let ⟨n, gs⟩ ← space s
    some (Connected.reading n gs (← subset n a) (← each (componentsQuery n) qs))
  | _ => none

/-- A space whose generating sets can also be given by levels. -/
def levels : Data → Option ((n : Nat) × Option (Topology.Family n))
  | e!["space", n | gs] => do
    let n ← nat n
    let gs ← each (fun | e!["whole"] => none | g => subset n g) gs
    some ⟨n, gs.mapM id⟩
  | _ => none

def homeomorphismQuery (n : Nat) : Data → Option (Homeomorphism.Query n)
  | e!["homeomorphic", t] => do let ⟨m, gs⟩ ← levels t; some (.homeomorphic m gs)
  | e!["images", t, x] => do let ⟨m, gs⟩ ← levels t; some (.images m gs (← place n x))
  | e!["check", t, f] => do
    let ⟨m, gs⟩ ← levels t
    some (.check m gs (← entries (← places m w!"map" f)))
  | e!["kolmogorov"] => some .kolmogorov
  | e!["profile"] => some .profile
  | e!["frequency", q] => do some (.frequency (← fraction q))
  | _ => none

def homeomorphism : Items → Option Values
  | i![s | qs] => do
    let ⟨n, gs⟩ ← levels s
    some (Homeomorphism.reading n gs (← each (homeomorphismQuery n) qs))
  | _ => none

/-! ### Measures on finite spaces -/

def measureQuery (n : Nat) : Data → Option (Measure.Query n)
  | e!["event", s] => do some (.event (← region n s))
  | e!["mass", s] => do some (.mass (← region n s))
  | e!["inner", s] => do some (.inner (← region n s))
  | e!["outer", s] => do some (.outer (← region n s))
  | e!["atom", x] => do some (.atom (← place n x))
  | e!["measurable", v] => do some (.measurable (← column w!"values" v))
  | e!["integrate", v] => do some (.integrate (← column w!"values" v))
  | _ => none

def measure : Items → Option Values
  | i![s, w | qs] => do
    let ⟨n, gs⟩ ← space s
    some (Measure.reading n gs (← column w!"weights" w) (← each (measureQuery n) qs))
  | _ => none

end Problema.Reading
