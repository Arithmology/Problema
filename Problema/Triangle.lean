import Problema.Standard
import Problema.Plane
import Problema.Spectrum

namespace Problema.Triangle

open Coordinate (Point distanceSq distance_nonneg distance_zero)
open Plane (dot turn)

abbrev Figure := Plane.Triangle

def vertices (a b c : Option Point) : Option Figure := do
  return ⟨← a, ← b, ← c⟩

def cycle (t : Figure) : Fin 3 → Figure
  | 0 => t
  | 1 => ⟨t.b,t.c,t.a⟩
  | _ => ⟨t.c,t.a,t.b⟩

def shoelace (a b c : Point) :=
  a.1*b.2 + b.1*c.2 + c.1*a.2 - (a.2*b.1 + b.2*c.1 + c.2*a.1)

theorem signed_area (a b c : Point) : shoelace a b c = turn a b c := by
  unfold shoelace turn
  grind

theorem cyclic (a b c : Point) : turn b c a = turn a b c := by
  unfold turn
  grind

private theorem flip (a b : Point) : distanceSq a b = distanceSq b a := by
  unfold distanceSq
  grind

/-- Heron's identity in quadrances, including flat triples. -/
theorem heron (a b c : Point) :
    4 * (turn a b c)^2 = 4 * distanceSq a c * distanceSq a b -
      (distanceSq a b + distanceSq a c - distanceSq b c)^2 := by
  rw [← Plane.cosine]
  have := Plane.gram a b c
  grind

def quotient (n d : Rat) : Option Rat := if d = 0 then none else some (n/d)

theorem quotient_exact (n d z : Rat) :
    quotient n d = some z ↔ d ≠ 0 ∧ z*d = n := by
  unfold quotient
  split
  · simp [*]
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => ⟨h,by rw [← e,Rat.div_mul_cancel h]⟩,
      fun e => by rw [← e.2,Rat.mul_div_cancel h]⟩

def root (x : Rat) : Option Rat :=
  let r := Spectrum.radical x
  if r^2 = x then some r else none

theorem root_exact (x r : Rat) : root x = some r ↔ 0 ≤ r ∧ r^2 = x := by
  constructor
  · unfold root
    dsimp only
    split
    · intro e
      rw [← Option.some.inj e]
      exact ⟨Spectrum.radical_nonneg x,by assumption⟩
    · simp
  · rintro ⟨h,rfl⟩
    simp [root,Spectrum.radical_square r h]

def spread (a b c : Point) :=
  quotient ((turn a b c)^2) (distanceSq a c * distanceSq a b)

theorem spread_exact (a b c : Point) (s : Rat) :
    spread a b c = some s ↔ a ≠ b ∧ a ≠ c ∧
      (1-s) * (distanceSq a c * distanceSq a b) = (dot a b c)^2 := by
  rw [spread,quotient_exact]
  have := Plane.gram a b c
  simp only [ne_eq,Rat.mul_eq_zero,distance_zero]
  grind

/-- Squared sine law, with no division by the area or by an angle value. -/
theorem sine_law {a b c : Point} {s t : Rat} (hs : spread a b c = some s)
    (ht : spread b c a = some t) : s * distanceSq c a = t * distanceSq b c := by
  rw [spread,quotient_exact] at hs ht
  rw [cyclic,flip b a] at ht
  rw [flip c a]
  have h : distanceSq a b ≠ 0 := fun hz => hs.1 (Rat.mul_eq_zero.mpr (.inr hz))
  have e := hs.2.trans ht.2.symm
  rw [← Rat.mul_assoc, Rat.mul_comm (distanceSq a b), ← Rat.mul_assoc t] at e
  have g := congrArg (· / distanceSq a b) e
  rwa [Rat.mul_div_cancel h,Rat.mul_div_cancel h] at g

/-- Squared altitude is the minimum squared distance to the full opposite line. -/
def Height (a b c : Point) (z : Rat) :=
  b ≠ c ∧ ∃ p : Point, Coordinate.nearest (fun x => turn b c x = 0) a p ∧ distanceSq a p = z

def height (a b c : Point) := quotient ((turn a b c)^2) (distanceSq b c)

theorem height_exact (a b c : Point) (z : Rat) :
    height a b c = some z ↔ Height a b c z := by
  rw [height,quotient_exact]
  by_cases h : b = c
  · simp [Height,h,distance_zero]
  have hn := mt (distance_zero b c).mp h
  have hp := Rat.lt_of_le_of_ne (distance_nonneg b c) (Ne.symm hn)
  let p := Plane.place b c (dot b c a / distanceSq b c) 0
  have frame := Plane.frame b c (dot b c a / distanceSq b c) 0
  rw [Rat.div_mul_cancel hn,Rat.zero_mul] at frame
  have onLine : turn b c p = 0 := frame.2
  have hd : dot b c p = dot b c a := frame.1
  have e := Plane.separation b c a p
  rw [hd,onLine,cyclic] at e
  have he : distanceSq a p * distanceSq b c = (turn a b c)^2 := by grind
  have near : Coordinate.nearest (fun x => turn b c x = 0) a p := by
    refine ⟨onLine,fun r hr => ?_⟩
    have eq := Plane.separation b c a r
    rw [hr,cyclic] at eq
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_lt_mul_of_pos_right lt hp
    have nn : 0 ≤ (dot b c a - dot b c r)*(dot b c a - dot b c r) := by
      rcases Rat.nonneg_total (dot b c a - dot b c r) with g|g
      · exact Rat.mul_nonneg g g
      · simpa only [Rat.neg_mul,Rat.mul_neg,Rat.neg_neg] using Rat.mul_nonneg g g
    grind
  constructor
  · rintro ⟨_,eq⟩
    have g := congrArg (· / distanceSq b c) (he.trans eq.symm)
    rw [Rat.mul_div_cancel hn,Rat.mul_div_cancel hn] at g
    exact ⟨h,p,near,g⟩
  · rintro ⟨_,r,hr,rfl⟩
    rw [Rat.le_antisymm (hr.2 p onLine) (near.2 r hr.1)]
    exact ⟨hn,he⟩

/-- For any equidistant point, four times the squared circumradius times
    squared twice-area equals the product of the three quadrances. -/
theorem extended_sine_law (t : Figure) (o : Point) (h : Plane.Equidistant t o) :
    distanceSq o t.a * (4 * (turn t.a t.b t.c)^2) =
      distanceSq t.b t.c * (distanceSq t.a t.c * distanceSq t.a t.b) := by
  obtain ⟨a,b,c⟩ := t
  change distanceSq o a * (4 * (turn a b c)^2) =
      distanceSq b c * (distanceSq a c * distanceSq a b)
  have bisect (p : Point) (eq : distanceSq o a = distanceSq o p) :
      2 * dot a p o = distanceSq a p := by
    rw [Plane.cosine,flip a o,flip p o,eq]
    grind
  have e : distanceSq o a * (4 * (turn a b c)^2) =
      distanceSq a c * (2 * dot a b o)^2 + distanceSq a b * (2 * dot a c o)^2 -
        2 * dot a b c * (2 * dot a b o) * (2 * dot a c o) := by
    unfold distanceSq dot turn
    grind
  rw [e,bisect b h.1,bisect c h.2,Plane.cosine]
  grind

/-- A radius must come from a unique circumcenter in the full plane. -/
def Radius (t : Figure) (z : Rat) :=
  ∃ o, Plane.Unique (Plane.Equidistant t) o ∧ distanceSq o t.a = z

def radius (t : Figure) :=
  quotient (distanceSq t.b t.c * (distanceSq t.a t.c * distanceSq t.a t.b))
    (4 * (turn t.a t.b t.c)^2)

theorem radius_exact (t : Figure) (z : Rat) :
    radius t = some z ↔ Radius t z := by
  rw [radius,quotient_exact]
  have det : 2*(t.b.1-t.a.1)*(2*(t.c.2-t.a.2)) - 2*(t.b.2-t.a.2)*(2*(t.c.1-t.a.1)) =
      4 * turn t.a t.b t.c := by unfold turn; grind
  have center : (∃ o, Plane.Unique (Plane.Equidistant t) o) ↔
      4 * (turn t.a t.b t.c)^2 ≠ 0 := by
    simp only [← Plane.center_exact,Plane.center,Coordinate.meet,Coordinate.Locus.compile,det]
    split <;> simp [Rat.mul_eq_zero] <;> grind
  constructor
  · rintro ⟨ne,eq⟩
    obtain ⟨o,h⟩ := center.mpr ne
    have e := (extended_sine_law t o h.1).trans eq.symm
    have g := congrArg (· / (4 * (turn t.a t.b t.c)^2)) e
    rw [Rat.mul_div_cancel ne,Rat.mul_div_cancel ne] at g
    exact ⟨o,h,g⟩
  · rintro ⟨o,h,rfl⟩
    exact ⟨center.mp ⟨o,h⟩,extended_sine_law t o h.1⟩

/-- A rational point (cos θ, sin θ) on the upper unit semicircle. The
    projection follows from the sides, the sine from unsigned twice-area. -/
def Direction (a b c : Point) (v : Point) :=
  v.1^2 + v.2^2 = 1 ∧ ∃ r : Rat, 0 < r ∧
    2 * v.1 * r = distanceSq a b + distanceSq a c - distanceSq b c ∧
    v.2 * r = (shoelace a b c).abs

/-- Normalize the pair together, even when both ray lengths are irrational. -/
def direction (a b c : Point) : Option Point :=
  (root (distanceSq a c * distanceSq a b)).bind fun r =>
    (quotient (dot a b c) r).bind fun x =>
      (quotient (turn a b c).abs r).map fun y => (x,y)

private theorem abs_sq (x : Rat) : x.abs^2 = x^2 := by
  rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with h|h
  · rw [Rat.abs_of_nonneg h]
  · rw [Rat.abs_of_nonpos h]; grind

private theorem scale_sq (a b c : Point) (v : Point) (r : Rat)
    (hx : v.1 * r = dot a b c) (hy : v.2 * r = (turn a b c).abs) :
    (v.1^2 + v.2^2) * r^2 = distanceSq a c * distanceSq a b := by
  rw [show (v.1^2 + v.2^2) * r^2 = (v.1*r)^2 + (v.2*r)^2 by grind,hx,hy,abs_sq]
  have := Plane.gram a b c
  grind

theorem direction_exact (a b c : Point) (v : Point) :
    direction a b c = some v ↔ Direction a b c v := by
  simp only [direction,Option.bind_eq_some_iff,root_exact,quotient_exact,
    Option.map_eq_some_iff,Direction,← Plane.cosine,signed_area]
  constructor
  · rintro ⟨r,⟨h,e⟩,x,⟨ne,hx⟩,y,⟨_,hy⟩,rfl⟩
    have g := scale_sq a b c (x,y) r hx hy
    refine ⟨?_,r,Rat.lt_of_le_of_ne h (Ne.symm ne),by dsimp only; grind,hy⟩
    rw [← e] at g
    have div := congrArg (· / r^2) g
    have nz : r^2 ≠ 0 := by grind
    have one : r^2 / r^2 = (1 : Rat) := by simpa only [Rat.one_mul] using Rat.mul_div_cancel (a := 1) nz
    rw [Rat.mul_div_cancel nz,one] at div
    exact div
  · rintro ⟨unit,r,h,hx,hy⟩
    have nz := (Rat.ne_of_lt h).symm
    have ex : v.1 * r = dot a b c := by grind
    have g := scale_sq a b c v r ex hy
    rw [unit,Rat.one_mul] at g
    exact ⟨r,⟨Rat.le_of_lt h,g⟩,v.1,⟨nz,ex⟩,v.2,⟨nz,hy⟩,rfl⟩

/-- The two adjacent lengths recover the classical cosine law and area formula. -/
theorem cosine_law {a b c v : Point} {u w : Rat} (h : Direction a b c v)
    (hu : root (distanceSq a b) = some u) (hw : root (distanceSq a c) = some w) :
    distanceSq b c = u^2 + w^2 - 2*u*w*v.1 ∧ u*w*v.2 = (turn a b c).abs := by
  rw [root_exact] at hu hw
  obtain ⟨unit,r,pos,hx,hy⟩ := h
  rw [signed_area] at hy
  have eq := scale_sq a b c v r (by rw [← Plane.cosine] at hx; grind) hy
  rw [unit,Rat.one_mul] at eq
  have length : root (distanceSq a c * distanceSq a b) = some r :=
    (root_exact _ _).mpr ⟨Rat.le_of_lt pos,eq⟩
  have product : root (distanceSq a c * distanceSq a b) = some (u*w) :=
    (root_exact _ _).mpr ⟨Rat.mul_nonneg hu.1 hw.1,by grind⟩
  have := Option.some.inj (length.symm.trans product)
  grind

theorem sine_squared {a b c v : Point} (h : Direction a b c v) :
    spread a b c = some (v.2^2) := by
  rw [← direction_exact] at h
  simp only [direction,Option.bind_eq_some_iff,root_exact,quotient_exact,
    Option.map_eq_some_iff] at h
  obtain ⟨r,⟨_,e⟩,x,⟨ne,_⟩,y,⟨_,hy⟩,rfl⟩ := h
  rw [spread,quotient_exact,← e]
  refine ⟨by grind,?_⟩
  change y^2 * r^2 = _
  rw [show y^2 * r^2 = (y*r)^2 by grind,hy,abs_sq]

/-- Sines are proportional to opposite lengths when both unit pairs exist. -/
theorem sines {a b c v w : Point} {x y z : Rat} (ha : Direction a b c v)
    (hb : Direction b c a w) (hx : root (distanceSq b c) = some x)
    (hy : root (distanceSq a c) = some y) (hz : root (distanceSq a b) = some z) :
    v.2*y = w.2*x := by
  have g := (cosine_law ha hz hy).2
  rw [flip a b] at hz
  have k := (cosine_law hb hx hz).2
  rw [cyclic] at k
  have nz : z ≠ 0 := by
    intro e
    have d := (root_exact _ _).mp hz
    have h := ((spread_exact _ _ _ _).mp (sine_squared ha)).1
    exact h ((distance_zero _ _).mp (by rw [flip]; grind))
  have e : (v.2*y)*z = (w.2*x)*z := by grind
  have e' := congrArg (· / z) e
  rwa [Rat.mul_div_cancel nz,Rat.mul_div_cancel nz] at e'

inductive Measure where
  | side | quadrance | signedarea | area
  | sine | cosine | spread | cosinesquared | tangent | cotangent
  | altitude | altitudesquared | circumradius | circumradiussquared

def Measure.answer (t : Figure) : Measure → Option Rat
  | .side => root (distanceSq t.b t.c)
  | .quadrance => some (distanceSq t.b t.c)
  | .signedarea => some (turn t.a t.b t.c / 2)
  | .area => some ((turn t.a t.b t.c).abs / 2)
  | .sine => (direction t.a t.b t.c).map Prod.snd
  | .cosine => (direction t.a t.b t.c).map Prod.fst
  | .spread => Triangle.spread t.a t.b t.c
  | .cosinesquared => (Triangle.spread t.a t.b t.c).map (1 - ·)
  | .tangent => quotient (turn t.a t.b t.c).abs (dot t.a t.b t.c)
  | .cotangent => quotient (dot t.a t.b t.c) (turn t.a t.b t.c).abs
  | .altitude => (height t.a t.b t.c).bind root
  | .altitudesquared => height t.a t.b t.c
  | .circumradius => (radius t).bind root
  | .circumradiussquared => radius t

/-- Measurements are specified by geometric equations, existence of rational
    unit directions, minimization on lines and equidistance in the plane. -/
def Measure.denotes (t : Figure) (z : Rat) : Measure → Prop
  | .side => 0 ≤ z ∧ z^2 = distanceSq t.b t.c
  | .quadrance => distanceSq t.a t.b + distanceSq t.a t.c - 2*dot t.a t.b t.c = z
  | .signedarea => 2*z = shoelace t.a t.b t.c
  | .area => 2*z = (shoelace t.a t.b t.c).abs
  | .sine => ∃ v, Direction t.a t.b t.c v ∧ v.2 = z
  | .cosine => ∃ v, Direction t.a t.b t.c v ∧ v.1 = z
  | .spread => t.a ≠ t.b ∧ t.a ≠ t.c ∧
      (1-z) * (distanceSq t.a t.c * distanceSq t.a t.b) = (dot t.a t.b t.c)^2
  | .cosinesquared => t.a ≠ t.b ∧ t.a ≠ t.c ∧
      z * (distanceSq t.a t.c * distanceSq t.a t.b) = (dot t.a t.b t.c)^2
  | .tangent => let k := distanceSq t.a t.b + distanceSq t.a t.c - distanceSq t.b t.c
                k ≠ 0 ∧ z*k = 2*(shoelace t.a t.b t.c).abs
  | .cotangent => shoelace t.a t.b t.c ≠ 0 ∧
      2*z*(shoelace t.a t.b t.c).abs = distanceSq t.a t.b + distanceSq t.a t.c - distanceSq t.b t.c
  | .altitude => 0 ≤ z ∧ Height t.a t.b t.c (z^2)
  | .altitudesquared => Height t.a t.b t.c z
  | .circumradius => 0 ≤ z ∧ Radius t (z^2)
  | .circumradiussquared => Radius t z

private theorem half (x z : Rat) : x / 2 = z ↔ 2*z = x := by
  have eq := Rat.div_mul_cancel (a := x) (b := 2) (by decide)
  grind

theorem Measure.correct (t : Figure) (m : Measure) (z : Rat) :
    m.answer t = some z ↔ m.denotes t z := by
  cases m <;> simp only [answer,denotes,root_exact,Option.some.injEq,Option.bind_eq_some_iff,
    Option.map_eq_some_iff,direction_exact,spread_exact,quotient_exact,height_exact,radius_exact,
    signed_area,half,ne_eq,Rat.abs_eq_zero_iff,← Plane.cosine]
  case quadrance => have := Plane.cosine t.a t.b t.c; grind
  case cosinesquared =>
    constructor
    · rintro ⟨s,⟨a,b,e⟩,rfl⟩; exact ⟨a,b,e⟩
    · rintro ⟨a,b,e⟩; exact ⟨1-z,⟨a,b,by grind⟩,by grind⟩
  case tangent => grind
  case cotangent => grind
  case altitude => grind
  case circumradius => grind

structure Query where
  vertex : Fin 3
  measure : Measure

def Query.denotes (t : Option Figure) (q : Query) (z : Rat) :=
  ∃ u, t = some u ∧ q.measure.denotes (cycle u q.vertex) z

def Query.answer (t : Option Figure) (q : Query) :=
  t.bind fun u => q.measure.answer (cycle u q.vertex)

theorem Query.correct (t : Option Figure) (q : Query) (z : Rat) :
    q.answer t = some z ↔ q.denotes t z := by
  simp only [answer,denotes,Option.bind_eq_some_iff,Measure.correct]

noncomputable def reading (t : Option Figure) (qs : List Query) :=
  qs.map fun q => Plane.select (q.denotes t)

def solve (t : Option Figure) (qs : List Query) := qs.map (Query.answer t)

theorem exact (t : Option Figure) (qs : List Query) : reading t qs = solve t qs := by
  unfold reading solve
  apply congrArg (fun f => qs.map f)
  funext q
  unfold Plane.select
  split
  · rename_i h
    exact ((q.correct t _).mpr (Classical.choose_spec h)).symm
  · rename_i h
    cases e : q.answer t with
    | none => rfl
    | some z => exact False.elim (h ⟨z,(q.correct t z).mp e⟩)

theorem identified (t : Option Figure) (qs : List Query) (z : Rat) :
    some z ∈ reading t qs ↔ ∃ q ∈ qs, q.denotes t z := by
  simp only [exact,solve,List.mem_map,Query.correct]

end Problema.Triangle

namespace Problema.Standard.Triangles

structure Input where
  figure : Option Triangle.Figure
  queries : List Triangle.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Triangle.reading i.figure i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Triangle.solve i.figure i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Triangle.exact i.figure i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Triangles
