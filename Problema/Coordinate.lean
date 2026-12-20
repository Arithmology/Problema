import Problema.Standard

namespace Problema.Coordinate

abbrev Point := Rat × Rat

def distanceSq (p q : Point) := (p.1-q.1)*(p.1-q.1) + (p.2-q.2)*(p.2-q.2)

private theorem square_nonneg (x : Rat) : 0 ≤ x*x := by
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · simpa only [Rat.neg_mul,Rat.mul_neg,Rat.neg_neg] using Rat.mul_nonneg h h

private theorem squares_zero (a b : Rat) (h : a*a + b*b = 0) : a = 0 ∧ b = 0 := by
  have le := Rat.add_le_add_left (c := a*a) |>.mpr (square_nonneg b)
  rw [Rat.add_zero,h] at le
  have az := Rat.le_antisymm le (square_nonneg a)
  rw [az,Rat.zero_add] at h
  simp only [Rat.mul_eq_zero,or_self] at az h
  exact ⟨az,h⟩

theorem distance_nonneg (p q : Point) : 0 ≤ distanceSq p q :=
  Rat.add_nonneg (square_nonneg _) (square_nonneg _)

theorem distance_zero (p q : Point) : distanceSq p q = 0 ↔ p = q := by
  constructor
  · intro h
    obtain ⟨x,y⟩ := squares_zero _ _ h
    apply Prod.ext <;> grind
  · rintro rfl
    unfold distanceSq
    grind

structure Equation where
  a : Rat
  b : Rat
  c : Rat

def Equation.holds (l : Equation) (p : Point) := l.a*p.1 + l.b*p.2 = l.c

def uniqueMeet (l m : Point → Prop) (p : Point) :=
  l p ∧ m p ∧ ∀ q, l q → m q → q = p

def meet (l m : Equation) : Option Point :=
  let d := l.a*m.b - l.b*m.a
  if d = 0 then none
  else some ((l.c*m.b-l.b*m.c)/d, (l.a*m.c-l.c*m.a)/d)

/-- In a singular system every common point can be moved to a second one,
    including when either or both normals vanish. -/
theorem singular (l m : Equation) (h : l.a*m.b - l.b*m.a = 0) (p : Point) :
    ¬ uniqueMeet l.holds m.holds p := by
  rintro ⟨hl,hm,only⟩
  unfold Equation.holds at hl hm only
  have left := only (p.1+l.b,p.2-l.a) (by dsimp; grind) (by dsimp; grind)
  have right := only (p.1+m.b,p.2-m.a) (by dsimp; grind) (by dsimp; grind)
  simp only [Prod.ext_iff] at left right
  have unit := only (p.1+1,p.2) (by dsimp; grind) (by dsimp; grind)
  have := congrArg Prod.fst unit
  dsimp only at this
  grind

/-- Existence and uniqueness are over the entire rational plane. -/
theorem meet_exact (l m : Equation) (p : Point) :
    meet l m = some p ↔ uniqueMeet l.holds m.holds p := by
  unfold meet
  dsimp only
  split
  · rename_i h
    simp [singular l m h p]
  · rename_i h
    let d := l.a*m.b-l.b*m.a
    let x := (l.c*m.b-l.b*m.c)/d
    let y := (l.a*m.c-l.c*m.a)/d
    have cancel (u v : Rat) (eq : u*d = v*d) : u = v := by
      have := congrArg (· / d) eq
      rwa [Rat.mul_div_cancel h,Rat.mul_div_cancel h] at this
    have hx : x*d = l.c*m.b-l.b*m.c := Rat.div_mul_cancel h
    have hy : y*d = l.a*m.c-l.c*m.a := Rat.div_mul_cancel h
    have hl : l.a*x + l.b*y = l.c := by
      apply cancel
      rw [Rat.add_mul,Rat.mul_assoc,Rat.mul_assoc,hx,hy]
      unfold d
      grind
    have hm : m.a*x + m.b*y = m.c := by
      apply cancel
      rw [Rat.add_mul,Rat.mul_assoc,Rat.mul_assoc,hx,hy]
      unfold d
      grind
    have eq (q : Point) (u : l.holds q) (v : m.holds q) : q = (x,y) := by
      unfold Equation.holds at u v
      apply Prod.ext
      · apply cancel
        dsimp only
        rw [hx,← u,← v]
        unfold d
        grind
      · apply cancel
        dsimp only
        rw [hy,← u,← v]
        unfold d
        grind
    change some (x,y) = some p ↔ _
    exact ⟨fun e => Option.some.inj e ▸ (show uniqueMeet l.holds m.holds (x,y) from ⟨hl,hm,eq⟩),
      fun e => congrArg some (eq p e.1 e.2.1).symm⟩

def nearest (l : Point → Prop) (p q : Point) :=
  l q ∧ ∀ r, l r → distanceSq p q ≤ distanceSq p r

def project (p : Point) (l : Equation) : Option Point :=
  let d := l.a*l.a + l.b*l.b
  if d = 0 ∧ l.c ≠ 0 then none
  else
    let t := if d = 0 then 0 else (l.a*p.1 + l.b*p.2 - l.c) / d
    some (p.1-t*l.a,p.2-t*l.b)

/-- The foot minimizes squared distance. An inconsistent equation has no
    nearest point. For the entire plane the projection is the point itself. -/
theorem project_exact (p : Point) (l : Equation) (q : Point) :
    project p l = some q ↔ nearest l.holds p q := by
  let d := l.a*l.a + l.b*l.b
  let t := if d = 0 then 0 else (l.a*p.1 + l.b*p.2 - l.c) / d
  let f : Point := (p.1-t*l.a,p.2-t*l.b)
  unfold project
  dsimp only
  split
  · rename_i h
    obtain ⟨a,b⟩ := squares_zero _ _ h.1
    simp [nearest,Equation.holds,a,b,Rat.zero_add,Ne.symm h.2]
  · rename_i h
    have hf : l.holds f := by
      simp only [Equation.holds,f]
      by_cases hz : d = 0
      · obtain ⟨a,b⟩ := squares_zero _ _ hz
        have hc : l.c = 0 := by grind
        simp [a,b,hc,Rat.zero_add]
      · have ht : t*d = l.a*p.1 + l.b*p.2 - l.c := by
          rw [show t = (l.a*p.1 + l.b*p.2 - l.c) / d from ite_eq_right hz]
          exact Rat.div_mul_cancel hz
        unfold d at ht
        grind
    have orthogonal (r : Point) (hr : l.holds r) :
        distanceSq p r = distanceSq p f + distanceSq f r := by
      have zero : t*(l.a*r.1+l.b*r.2) = t*(l.a*f.1+l.b*f.2) := by
        unfold Equation.holds at hr hf
        rw [hr,hf]
      simp only [distanceSq,f] at zero ⊢
      grind
    change some f = some q ↔ _
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨hf,fun r hr => ?_⟩
      rw [orthogonal r hr]
      simpa only [Rat.add_zero] using
        (Rat.add_le_add_left (c := distanceSq p f)).mpr (distance_nonneg f r)
    · rintro ⟨hq,best⟩
      have le := best f hf
      rw [orthogonal q hq] at le
      have bound : distanceSq f q ≤ 0 := by
        apply (Rat.add_le_add_left (c := distanceSq p f)).mp
        simpa only [Rat.add_zero] using le
      exact (distance_zero f q).mp (Rat.le_antisymm bound (distance_nonneg _ _))

/-- The radical axis compares powers, using squared radii r and s.
    Coincident inputs can give the whole plane or the empty locus. -/
inductive Locus where
  | line (a b c : Rat)
  | through (p q : Point)
  | radical (p : Point) (r : Rat) (q : Point) (s : Rat)

def Locus.value (z : Point) : Locus → Rat
  | .line a b c => a*z.1 + b*z.2 - c
  | .through p q => (q.1-p.1)*(z.2-p.2) - (q.2-p.2)*(z.1-p.1)
  | .radical p r q s => (distanceSq z p - r) - (distanceSq z q - s)

def Locus.holds (l : Locus) (p : Point) := l.value p = 0

def Locus.compile : Locus → Equation
  | .line a b c => ⟨a,b,c⟩
  | .through p q => ⟨p.2-q.2, q.1-p.1, q.1*p.2-p.1*q.2⟩
  | .radical p r q s =>
      ⟨2*(q.1-p.1), 2*(q.2-p.2), q.1*q.1 + q.2*q.2 - s - (p.1*p.1 + p.2*p.2 - r)⟩

theorem Locus.affine (l : Locus) (p : Point) :
    l.value p = l.compile.a*p.1 + l.compile.b*p.2 - l.compile.c := by
  cases l <;> simp only [value,compile,distanceSq] <;> grind

theorem Locus.incidence (l : Locus) : l.compile.holds = l.holds := by
  funext p
  apply propext
  rw [Equation.holds,Locus.holds,l.affine]
  grind

/-- Independently recover the row from the original expression at three points. -/
def Locus.sample (l : Locus) : Equation :=
  let v := l.value (0,0)
  ⟨l.value (1,0) - v,l.value (0,1) - v,-v⟩

theorem Locus.sample_exact (l : Locus) : l.sample = l.compile := by
  simp only [sample,affine]
  cases l.compile
  simp only [Rat.mul_one,Rat.mul_zero,Rat.add_zero,Rat.zero_add]
  congr 1 <;> grind

def xy (x y : Option Rat) : Option Point := x.bind fun a => y.map fun b => (a,b)

def line (a b c : Option Rat) : Option Locus := do return .line (← a) (← b) (← c)

def through (p q : Option Point) : Option Locus := do return .through (← p) (← q)

def radical (p : Option Point) (r : Option Rat) (q : Option Point) (s : Option Rat) :
    Option Locus := do return .radical (← p) (← r) (← q) (← s)

def bisector (p q : Option Point) := radical p (some 0) q (some 0)

theorem equidistant (p q z : Point) :
    (Locus.radical p 0 q 0).holds z ↔ distanceSq z p = distanceSq z q := by
  simp only [Locus.holds,Locus.value]
  grind

inductive Construction where
  | given (p : Option Point)
  | midpoint (p q : Option Point)
  | intersection (l m : Option Locus)
  | foot (p : Option Point) (l : Option Locus)

def Construction.denotes : Construction → Point → Prop
  | .given p, z => p = some z
  | .midpoint p q, z =>
      ∃ u v, p = some u ∧ q = some v ∧ 2*z.1 = u.1+v.1 ∧ 2*z.2 = u.2+v.2
  | .intersection l m, z =>
      ∃ a b, l = some a ∧ m = some b ∧ uniqueMeet a.holds b.holds z
  | .foot p l, z =>
      ∃ u a, p = some u ∧ l = some a ∧ nearest a.holds u z

def Construction.eval (row : Locus → Equation) : Construction → Option Point
  | .given p => p
  | .midpoint p q => p.bind fun u => q.map fun v => ((u.1+v.1)/2,(u.2+v.2)/2)
  | .intersection l m => l.bind fun a => m.bind fun b => meet (row a) (row b)
  | .foot p l => p.bind fun u => l.bind fun a => project u (row a)

theorem Construction.correct (c : Construction) (z : Point) :
    c.eval Locus.compile = some z ↔ c.denotes z := by
  have two : (2 : Rat) ≠ 0 := by decide
  have half (x y : Rat) : x / 2 = y ↔ 2*y = x := by
    rw [Rat.mul_comm]
    exact ⟨fun h => h ▸ Rat.div_mul_cancel two,
      fun h => by rw [← h,Rat.mul_div_cancel two]⟩
  cases c <;>
    simp only [eval,denotes,Option.bind_eq_some_iff,Option.map_eq_some_iff,
      meet_exact,project_exact,Locus.incidence,Prod.ext_iff,half] <;> grind

inductive Query where
  | abscissa (p : Construction)
  | ordinate (p : Construction)
  | distancesquared (p q : Construction)
  | incident (p : Construction) (l : Option Locus)
  | oncircle (p center : Construction) (radiusSq : Option Rat)

def Query.denotes : Query → Rat → Prop
  | .abscissa p, z => ∃ u, p.denotes u ∧ u.1 = z
  | .ordinate p, z => ∃ u, p.denotes u ∧ u.2 = z
  | .distancesquared p q, z =>
      ∃ u v, p.denotes u ∧ q.denotes v ∧ distanceSq u v = z
  | .incident p l, z =>
      ∃ u a, p.denotes u ∧ l = some a ∧ (if a.value u = 0 then 1 else 0) = z
  | .oncircle p c r, z =>
      ∃ u v t, p.denotes u ∧ c.denotes v ∧ r = some t ∧
        (if distanceSq u v = t then 1 else 0) = z

def Query.eval (row : Locus → Equation) (hit : Point → Locus → Rat) : Query → Option Rat
  | .abscissa p => (p.eval row).map Prod.fst
  | .ordinate p => (p.eval row).map Prod.snd
  | .distancesquared p q => (p.eval row).bind fun u => (q.eval row).map (distanceSq u)
  | .incident p l => (p.eval row).bind fun u => l.map (hit u)
  | .oncircle p c r => (p.eval row).bind fun u => (c.eval row).bind fun v =>
      r.map fun t => if distanceSq u v = t then 1 else 0

def Query.read := eval Locus.sample (fun p l => if l.value p = 0 then 1 else 0)

def Query.answer := eval Locus.compile (fun p l =>
  if l.compile.a*p.1 + l.compile.b*p.2 = l.compile.c then 1 else 0)

theorem Query.read_exact : Query.read = Query.answer := by
  unfold read answer
  congr 1
  · exact funext Locus.sample_exact
  · funext p l
    rw [l.affine]
    grind

theorem Query.correct (q : Query) (z : Rat) : q.read = some z ↔ q.denotes z := by
  have eq : Locus.sample = Locus.compile := funext Locus.sample_exact
  cases q <;>
    simp only [read,eq,eval,denotes,Option.bind_eq_some_iff,Option.map_eq_some_iff,
      Construction.correct] <;> grind

def reading (qs : List Query) := qs.map Query.read

def solve (qs : List Query) := qs.map Query.answer

theorem exact (qs : List Query) : reading qs = solve qs := by
  rw [reading,solve,Query.read_exact]

def denotes (qs : List Query) (z : Rat) := ∃ q ∈ qs, q.denotes z

theorem identified (qs : List Query) (z : Rat) : some z ∈ reading qs ↔ denotes qs z := by
  simp only [reading,denotes,List.mem_map,Query.correct]

end Problema.Coordinate

namespace Problema.Standard.Coordinates

structure Input where
  queries : List Coordinate.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  let xs := Coordinate.reading i.queries
  { Rationals.values xs i.bound with rule := Coordinate.denotes i.queries }

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Coordinate.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => by
    unfold reference
    rw [show Coordinate.denotes i.queries = (fun z => some z ∈ Coordinate.reading i.queries)
      from funext fun z => propext (Coordinate.identified _ z).symm]
    exact Rationals.agree _ _ i.bound (Coordinate.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Coordinates
