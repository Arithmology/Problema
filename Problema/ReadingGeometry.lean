import Problema.Reading
import Problema.Coordinate
import Problema.Plane
import Problema.Triangle
import Problema.Rotation
import Problema.Solid
/-!
The dictionary for geometry.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-! ### Points and lines with coordinates -/

def xy : Data → Option (Option Coordinate.Point)
  | e!["xy", x, y] => do some (Coordinate.xy (← fraction x) (← fraction y))
  | _ => none

/-- A line. The bisector of two points is where two circles of radius 0 have equal power. -/
def locus : Data → Option (Option Coordinate.Locus)
  | e!["through", p, q] => do some (Coordinate.through (← xy p) (← xy q))
  | e!["bisector", p, q] => do
    some (Coordinate.radical (← xy p) (some 0) (← xy q) (some 0))
  | e!["radical", p, r, q, s] => do
    some (Coordinate.radical (← xy p) (← fraction r) (← xy q) (← fraction s))
  | e!["line", a, b, c] => do
    some (Coordinate.line (← fraction a) (← fraction b) (← fraction c))
  | _ => none

def construction : Data → Option Coordinate.Construction
  | e!["intersection", l, m] => do some (.intersection (← locus l) (← locus m))
  | e!["foot", p, l] => do some (.foot (← xy p) (← locus l))
  | e!["midpoint", p, q] => do some (.midpoint (← xy p) (← xy q))
  | p => do some (.given (← xy p))

def coordinateQuery : Data → Option Coordinate.Query
  | e!["abscissa", p] => do some (.abscissa (← construction p))
  | e!["ordinate", p] => do some (.ordinate (← construction p))
  | e!["incident", p, l] => do some (.incident (← construction p) (← locus l))
  | e!["oncircle", p, c, r] => do
    some (.oncircle (← construction p) (← construction c) (← fraction r))
  | e!["distancesquared", p, q] => do
    some (.distancesquared (← construction p) (← construction q))
  | _ => none

def coordinate (qs : Items) : Option Values := do
  some (Coordinate.reading (← each coordinateQuery qs))

/-! ### Plane figures -/

/-- `direct` and `opposite` copy a triangle to a new first side. -/
def planePoint : Data → Option Plane.Construction
  | e!["xy", x, y] => do some (.given (← fraction x) (← fraction y))
  | e!["reflect", p, u, v] => do
    some (.reflect (← planePoint p) (← planePoint u) (← planePoint v))
  | e!["circumcenter", e!["triangle", a, b, c]] => do
    some (.circumcenter (← planePoint a) (← planePoint b) (← planePoint c))
  | e!["direct", e!["triangle", a, b, c], p, q] => do
    some (.transfer false (← planePoint a) (← planePoint b) (← planePoint c)
      (← planePoint p) (← planePoint q))
  | e!["opposite", e!["triangle", a, b, c], p, q] => do
    some (.transfer true (← planePoint a) (← planePoint b) (← planePoint c)
      (← planePoint p) (← planePoint q))
  | _ => none
termination_by structural d => d

def figure : Data → Option Plane.Figure
  | e!["triangle", a, b, c] => do
    some ⟨← planePoint a, ← planePoint b, ← planePoint c⟩
  | _ => none

def planeQuery : Data → Option Plane.Query
  | e!["congruent", a, b] => do some (.congruent (← figure a) (← figure b))
  | e!["similar", a, b] => do some (.similar (← figure a) (← figure b))
  | e!["scalesquared", a, b] => do some (.scalesquared (← figure a) (← figure b))
  | e!["distancesquared", p, q] => do
    some (.distancesquared (← planePoint p) (← planePoint q))
  | e!["abscissa", p] => do some (.abscissa (← planePoint p))
  | e!["ordinate", p] => do some (.ordinate (← planePoint p))
  | _ => none

def plane (qs : Items) : Option Values := do
  some (Plane.reading (← each planeQuery qs))

/-! ### Measurements of one triangle -/

/-- A measurement of the whole triangle, or at one of its vertices 0, 1 and 2. -/
def trianglesQuery : Data → Option Triangle.Query
  | e!["signedarea"] => some ⟨0, .signedarea⟩
  | e!["area"] => some ⟨0, .area⟩
  | e!["circumradius"] => some ⟨0, .circumradius⟩
  | e!["circumradiussquared"] => some ⟨0, .circumradiussquared⟩
  | e!["sine", i] => do some ⟨← place 3 i, .sine⟩
  | e!["cosine", i] => do some ⟨← place 3 i, .cosine⟩
  | e!["spread", i] => do some ⟨← place 3 i, .spread⟩
  | e!["cosinesquared", i] => do some ⟨← place 3 i, .cosinesquared⟩
  | e!["tangent", i] => do some ⟨← place 3 i, .tangent⟩
  | e!["cotangent", i] => do some ⟨← place 3 i, .cotangent⟩
  | e!["altitude", i] => do some ⟨← place 3 i, .altitude⟩
  | e!["altitudesquared", i] => do some ⟨← place 3 i, .altitudesquared⟩
  | e!["side", i] => do some ⟨← place 3 i, .side⟩
  | e!["quadrance", i] => do some ⟨← place 3 i, .quadrance⟩
  | _ => none

def triangles : Items → Option Values
  | i![e!["triangle", a, b, c] | qs] => do
    some (Triangle.reading (Triangle.vertices (← xy a) (← xy b) (← xy c))
      (← each trianglesQuery qs))
  | _ => none

/-! ### Trigonometric equations on an interval -/

/-- The sine or cosine of `rate * x + phase` turns. -/
def wave : Data → Option (Option Rotation.Side)
  | e!["sin", rate, phase] => do some (Rotation.side .sin (← fraction rate) (← fraction phase))
  | e!["cos", rate, phase] => do some (Rotation.side .cos (← fraction rate) (← fraction phase))
  | _ => none

/-- An interval, and whether its left and right ends belong to it. -/
def window : Data → Option (Bool × Bool × Option Rat × Option Rat)
  | e!["open", l, r] => do some (false, false, ← fraction l, ← fraction r)
  | e!["closed", l, r] => do some (true, true, ← fraction l, ← fraction r)
  | e!["leftopen", l, r] => do some (false, true, ← fraction l, ← fraction r)
  | e!["rightopen", l, r] => do some (true, false, ← fraction l, ← fraction r)
  | _ => none

def rotationsEquation : Data → Option (Option Rotation.Equation)
  | e!["eq", l, r] => do some (Rotation.equation (← wave l) (← wave r))
  | _ => none

def rotations : Items → Option Values
  | i![i, e | es] => do
    let (left, right, l, r) ← window i
    some (Rotation.reading (Rotation.problem left right l r (← rotationsEquation e)
      (← each rotationsEquation es)))
  | _ => none

/-! ### Solids made of boxes -/

def solid : Data → Option (Option Solid.Expr)
  | e!["box", x, y, z, u, v, w] => do
    some (Solid.box (← fraction x) (← fraction y) (← fraction z)
      (← fraction u) (← fraction v) (← fraction w))
  | e!["union", s, t] => do some (Solid.combine .union (← solid s) (← solid t))
  | e!["intersection", s, t] => do some (Solid.combine .intersection (← solid s) (← solid t))
  | e!["difference", s, t] => do some (Solid.combine .difference (← solid s) (← solid t))
  | _ => none
termination_by structural d => d

def solidsQuery : Data → Option Solid.Query
  | e!["volume", s] => do some (.volume (← solid s))
  | e!["surface", s] => do some (.surface (← solid s))
  | e!["contains", s, x, y, z] => do
    some (.contains (← solid s) (Solid.point (← fraction x) (← fraction y) (← fraction z)))
  | _ => none

def solids (qs : Items) : Option Values := do
  some (Solid.reading (← each solidsQuery qs))

end Problema.Reading
