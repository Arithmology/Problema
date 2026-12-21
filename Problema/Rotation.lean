import Problema.Standard

namespace Problema.Rotation

/-- Angles are in turns. The two orientations of a circle arc have
    residues in [0,1). Its shorter length identifies the cosine projection. -/
def residue (t : Rat) := t - t.floor
def arc (t : Rat) := min (residue t) (residue (-t))

def Whole (t : Rat) := ∃ k : Int, t = k

theorem residue_eq (u v : Rat) : residue u = residue v ↔ Whole (u-v) := by
  constructor
  · intro h
    refine ⟨u.floor - v.floor, ?_⟩
    rw [Rat.intCast_sub]
    unfold residue at h
    grind
  · rintro ⟨k,h⟩
    rw [show u = v + k by grind, residue, residue, Rat.floor_add_intCast, Rat.intCast_add]
    grind

theorem arc_period (u : Rat) (k : Int) : arc (u+k) = arc u := by
  have a : residue (u+k) = residue u := (residue_eq _ _).mpr ⟨k,by grind⟩
  have b : residue (-(u+k)) = residue (-u) :=
    (residue_eq _ _).mpr ⟨-k,by rw [Rat.intCast_neg]; grind⟩
  rw [arc,arc,a,b]

theorem arc_even (u : Rat) : arc (-u) = arc u := by
  rw [arc,arc,Rat.neg_neg,Rat.min_def,Rat.min_def]
  grind

/-- Direct and reflected phases exhaust equality, including at the two
    extrema where the branches coincide. -/
theorem arc_eq (u v : Rat) : arc u = arc v ↔ Whole (u-v) ∨ Whole (u+v) := by
  constructor
  · intro h
    rw [arc,arc,Rat.min_def,Rat.min_def] at h
    split at h <;> split at h <;> rw [residue_eq] at h
    · exact .inl h
    · exact .inr (by simpa only [Rat.sub_eq_add_neg,Rat.neg_neg] using h)
    · obtain ⟨k,h⟩ := h
      exact .inr ⟨-k,by rw [Rat.intCast_neg]; grind⟩
    · obtain ⟨k,h⟩ := h
      exact .inl ⟨-k,by rw [Rat.intCast_neg]; grind⟩
  · rintro (⟨k,h⟩ | ⟨k,h⟩)
    · rw [show u = v + k by grind,arc_period]
    · rw [show u = -v + k by grind,arc_period,arc_even]

inductive Wave where
  | cos | sin

def Wave.shift : Wave → Rat
  | .cos => 0
  | .sin => 1/4

structure Side where
  wave : Wave
  rate : Rat
  offset : Rat

def Side.bias (s : Side) := s.offset - s.wave.shift
def Side.phase (s : Side) (x : Rat) := s.rate*x + s.bias

structure Equation where
  lhs : Side
  rhs : Side

def Equation.holds (e : Equation) (x : Rat) :=
  arc (e.lhs.phase x) = arc (e.rhs.phase x)

/-- Every common period of the two rotations preserves the equation.
    The window is applied separately, so a period may cross an endpoint. -/
theorem Equation.period (e : Equation) (x h : Rat)
    (hu : Whole (e.lhs.rate*h)) (hv : Whole (e.rhs.rate*h)) :
    e.holds (x+h) ↔ e.holds x := by
  have shift (s : Side) (hs : Whole (s.rate*h)) : arc (s.phase (x+h)) = arc (s.phase x) := by
    obtain ⟨k,hk⟩ := hs
    rw [show s.phase (x+h) = s.phase x + k by unfold Side.phase; grind,arc_period]
  rw [holds,holds,shift _ hu,shift _ hv]

open Lean.Grind

/-- Connection to coordinates in any faithful unit-circle model of turns.
    Full points repeat precisely at integer translations. -/
structure Circle (K : Type) [Field K] where
  cos : Rat → K
  sin : Rat → K
  unit : ∀ t, cos t * cos t + sin t * sin t = 1
  even : ∀ t, cos (-t) = cos t
  odd : ∀ t, sin (-t) = -sin t
  quarter : ∀ t, cos (t-1/4) = sin t
  faithful : ∀ u v, cos u = cos v ∧ sin u = sin v ↔ Whole (u-v)

variable {K : Type} [Field K]

theorem Circle.cos_eq (c : Circle K) (u v : Rat) : c.cos u = c.cos v ↔ arc u = arc v := by
  rw [arc_eq,← c.faithful,show u+v = u-(-v) by grind,← c.faithful,c.even,c.odd]
  refine ⟨fun h => ?_,by grind⟩
  have hu := c.unit u
  have hv := c.unit v
  have hz : (c.sin u - c.sin v) * (c.sin u + c.sin v) = 0 := by grind
  rcases Field.of_mul_eq_zero hz with he | he <;> grind

def Circle.value (c : Circle K) (s : Side) (x : Rat) :=
  match s.wave with
  | .cos => c.cos (s.rate*x+s.offset)
  | .sin => c.sin (s.rate*x+s.offset)

theorem Circle.phase (c : Circle K) (s : Side) (x : Rat) :
    c.value s x = c.cos (s.phase x) := by
  unfold value Side.phase Side.bias
  cases s.wave
  · rw [Wave.shift,show s.offset - 0 = s.offset by grind]
  · rw [Wave.shift,← c.quarter,show s.rate*x+s.offset-1/4 = s.rate*x+(s.offset-1/4) by grind]

theorem Circle.equation (c : Circle K) (e : Equation) (x : Rat) :
    c.value e.lhs x = c.value e.rhs x ↔ e.holds x := by
  rw [c.phase,c.phase,c.cos_eq,Equation.holds]

structure Window where
  lo : Rat
  hi : Rat
  leftClosed : Bool
  rightClosed : Bool

def Window.contains (w : Window) (x : Rat) :=
  (if w.leftClosed then w.lo ≤ x else w.lo < x) ∧
  (if w.rightClosed then x ≤ w.hi else x < w.hi)

instance (w : Window) (x : Rat) : Decidable (w.contains x) := by
  unfold Window.contains
  infer_instance

theorem Window.bounds {w : Window} {x : Rat} (h : w.contains x) : w.lo ≤ x ∧ x ≤ w.hi := by
  unfold contains at h
  grind

/-- Different absolute frequencies in the first equation make both
    integer-phase branches discrete. Further equations are unrestricted. -/
structure Problem where
  window : Window
  first : Equation
  different : first.lhs.rate ≠ first.rhs.rate
  notOpposite : first.lhs.rate ≠ -first.rhs.rate
  rest : List Equation

def Problem.holds (p : Problem) (x : Rat) :=
  p.window.contains x ∧ ∀ e ∈ p.first :: p.rest, e.holds x

def side (w : Wave) (a b : Option Rat) : Option Side := do
  return ⟨w,← a,← b⟩

def equation (u v : Option Side) : Option Equation := do
  return ⟨← u,← v⟩

def problem (lc rc : Bool) (lo hi : Option Rat) (first : Option Equation)
    (rest : List (Option Equation)) : Option Problem := do
  let e ← first
  if h : e.lhs.rate ≠ e.rhs.rate ∧ e.lhs.rate ≠ -e.rhs.rate then
    return ⟨⟨← lo,← hi,lc,rc⟩,e,h.1,h.2,← rest.mapM id⟩
  else none

def integers (l r : Int) :=
  (List.range (r-l+1).toNat).map fun i : Nat => l + (i : Int)

theorem integers_exact (l r k : Int) : k ∈ integers l r ↔ l ≤ k ∧ k ≤ r := by
  simp only [integers,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,hk⟩
    omega
  · intro h
    exact ⟨(k-l).toNat,by omega,by omega⟩

def branch (w : Window) (a b : Rat) : List Rat :=
  let u := a*w.lo+b
  let v := a*w.hi+b
  (integers (min u v).ceil (max u v).floor).map fun k : Int => ((k : Rat)-b)/a

theorem branch_exact {w : Window} {x a : Rat} (b : Rat)
    (hx : w.contains x) (ha : a ≠ 0) : x ∈ branch w a b ↔ Whole (a*x+b) := by
  simp only [branch,List.mem_map,integers_exact,Rat.ceil_le_iff,Rat.le_floor_iff]
  constructor
  · rintro ⟨k,_,rfl⟩
    refine ⟨k,?_⟩
    rw [Rat.mul_comm a,Rat.div_mul_cancel ha]
    grind
  · rintro ⟨k,hk⟩
    refine ⟨k,?_,?_⟩
    · rw [← hk,Rat.min_def,Rat.max_def]
      have h := Window.bounds hx
      rcases (Rat.le_total (a := 0) (b := a)) with hp|hn
      · have := Rat.mul_le_mul_of_nonneg_left h.1 hp
        have := Rat.mul_le_mul_of_nonneg_left h.2 hp
        grind
      · have hp : 0 ≤ -a := by grind
        have := Rat.mul_le_mul_of_nonneg_left h.1 hp
        have := Rat.mul_le_mul_of_nonneg_left h.2 hp
        grind
    · rw [← hk,show a*x+b-b = x*a by grind,Rat.mul_div_cancel ha]

def Problem.candidates (p : Problem) :=
  let u := p.first.lhs
  let v := p.first.rhs
  if p.window.lo ≤ p.window.hi then
    branch p.window (u.rate-v.rate) (u.bias-v.bias) ++
    branch p.window (u.rate+v.rate) (u.bias+v.bias)
  else []

theorem Problem.coverage (p : Problem) (x : Rat) (h : p.window.contains x) :
    x ∈ p.candidates ↔ p.first.holds x := by
  have a : p.first.lhs.rate - p.first.rhs.rate ≠ 0 := by
    have := p.different
    grind
  have b : p.first.lhs.rate + p.first.rhs.rate ≠ 0 := by
    have := p.notOpposite
    grind
  have hle := Rat.le_trans (Window.bounds h).1 (Window.bounds h).2
  simp only [candidates,hle,ite_true,List.mem_append,branch_exact _ h a,branch_exact _ h b,
    Equation.holds,arc_eq,Side.phase]
  grind

def integral (x : Rat) := decide (x = (x.floor : Rat))

theorem integral_exact (x : Rat) : integral x ↔ Whole x := by
  rw [integral,decide_eq_true_eq]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨k,h⟩ => by rw [h,Rat.floor_intCast]⟩

def Equation.test (x : Rat) (e : Equation) :=
  let u := e.lhs.phase x
  let v := e.rhs.phase x
  integral (u-v) || integral (u+v)

theorem Equation.test_exact (x : Rat) (e : Equation) : test x e ↔ e.holds x := by
  simp only [test,Bool.or_eq_true,integral_exact,holds,arc_eq]

private def insert (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insert x ys

private theorem mem_insert (x z : Rat) (ys : List Rat) :
    z ∈ insert x ys ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp [insert]
  | cons y ys ih => rw [insert]; split <;> simp [*] <;> grind

private theorem ordered_insert (x : Rat) {ys : List Rat} (h : ys.Pairwise (· < ·)) :
    (insert x ys).Pairwise (· < ·) := by
  induction ys with
  | nil => simp [insert]
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp h
    rw [insert]
    split
    · refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · assumption
      · have := hy.1 z hz
        grind
    · split
      · exact h
      · refine List.pairwise_cons.mpr ⟨?_,ih hy.2⟩
        intro z hz
        rcases (mem_insert _ _ _).mp hz with rfl | hz
        · grind
        · exact hy.1 z hz

private theorem ordered (xs : List Rat) :
    (xs.foldr insert []).Pairwise (· < ·) ∧ ∀ x, x ∈ xs.foldr insert [] ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldr_cons]
    exact ⟨ordered_insert y ih.1,fun x => by rw [mem_insert,ih.2,List.mem_cons]⟩

def Problem.roots (p : Problem) :=
  let pass := p.candidates.filter fun x => decide (p.window.contains x) && p.rest.all (Equation.test x)
  pass.foldr insert []

theorem Problem.roots_exact (p : Problem) (x : Rat) : x ∈ p.roots ↔ p.holds x := by
  unfold roots
  rw [(ordered _).2]
  simp only [List.mem_filter,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Equation.test_exact,
    holds,List.forall_mem_cons]
  exact ⟨fun h => ⟨h.2.1,(p.coverage x h.2.1).mp h.1,h.2.2⟩,
    fun h => ⟨(p.coverage x h.1).mpr h.2.1,h.1,h.2.2⟩⟩

theorem Problem.unit_circle (p : Problem) (c : Circle K) (x : Rat) :
    x ∈ p.roots ↔ p.window.contains x ∧
      ∀ e ∈ p.first :: p.rest, c.value e.lhs x = c.value e.rhs x := by
  simp only [p.roots_exact,holds,c.equation]

/-- Reference list specified solely by increasing order and membership
    for every rational point. No grid or phase search enters the definition. -/
def Canonical (p : Problem) (xs : List Rat) :=
  xs.Pairwise (· < ·) ∧ ∀ x, x ∈ xs ↔ p.holds x

theorem Problem.canonical (p : Problem) : Canonical p p.roots :=
  ⟨(ordered _).1,p.roots_exact⟩

theorem canonical_unique {p : Problem} {xs ys : List Rat}
    (hx : Canonical p xs) (hy : Canonical p ys) : xs = ys := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => Rat.le_antisymm)
    (hx.1.imp Rat.le_of_lt) (hy.1.imp Rat.le_of_lt) ?_
  apply (List.perm_ext_iff_of_nodup (hx.1.imp Rat.ne_of_lt) (hy.1.imp Rat.ne_of_lt)).mpr
  exact fun x => (hx.2 x).trans (hy.2 x).symm

open Classical in
noncomputable def reading : Option Problem → List (Option Rat)
  | none => []
  | some p => if h : ∃ xs, Canonical p xs then h.choose.map some else []

def solve : Option Problem → List (Option Rat)
  | none => []
  | some p => p.roots.map some

theorem exact (q : Option Problem) : reading q = solve q := by
  cases q with
  | none => rfl
  | some p =>
    have h : ∃ xs, Canonical p xs := ⟨_,p.canonical⟩
    rw [reading,dite_eq_left h,canonical_unique h.choose_spec p.canonical,solve]

end Problema.Rotation

namespace Problema.Standard.Rotations

structure Input where
  system : Option Rotation.Problem
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Rotation.reading i.system) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Rotation.solve i.system)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Rotation.exact i.system)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Rotations
