import Problema.Standard

/-!
Finite limits of rational functions, including distinct branches on the two
sides of a rational point. All quantification is over the rationals. Offsets
exclude zero, and every sufficiently close input on the chosen side must
have a defined value.
-/
namespace Problema.FunctionLimit

inductive Side where
  | left | right | both

def Side.accepts : Side → Rat → Prop
  | .left, h => h < 0
  | .right, h => 0 < h
  | .both, h => h ≠ 0

def Tends (s : Side) (f : Rat → Option Rat) (z : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ h : Rat, s.accepts h → h.abs < δ → ∃ y, f h = some y ∧ (y-z).abs < ε

private theorem Side.ne {s : Side} {h : Rat} (a : s.accepts h) : h ≠ 0 := by
  cases s <;> simp only [accepts] at a <;> grind

private theorem Side.near (s : Side) {d : Rat} (hd : 0 < d) :
    ∃ h : Rat, s.accepts h ∧ h.abs < d := by
  have pos : 0 < d/2 := by grind
  have lt : (d/2).abs < d := by rw [Rat.abs_of_nonneg (Rat.le_of_lt pos)]; grind
  cases s with
  | left => exact ⟨-(d/2),show -(d/2) < 0 by grind, by rw [Rat.abs_neg]; exact lt⟩
  | right => exact ⟨d/2,pos,lt⟩
  | both => exact ⟨d/2,Rat.ne_of_gt pos,lt⟩

private theorem abs_mul (a b : Rat) : (a*b).abs = a.abs * b.abs := by
  rcases Rat.nonneg_total a with ha|ha <;> rcases Rat.nonneg_total b with hb|hb <;>
    have h := Rat.mul_nonneg ha hb <;> simp only [Rat.abs] <;> grind

private theorem triangle (a b : Rat) : (a+b).abs ≤ a.abs + b.abs := by
  simp only [Rat.abs]
  grind

/-- Coefficients in order of increasing exponent. -/
def poly (x : Rat) : List Rat → Rat
  | [] => 0
  | c :: cs => c + x * poly x cs

private def extend (a c : Rat) : List Rat → List Rat
  | [] => [c]
  | b::bs => (c+a*b) :: extend a b bs

private theorem extend_eq (a c h : Rat) (p : List Rat) :
    poly h (extend a c p) = c + (a+h)*poly h p := by
  induction p generalizing c with
  | nil => simp [poly,extend]
  | cons b bs ih =>
    rw [extend,poly,ih,poly]
    grind

def shift (a : Rat) : List Rat → List Rat
  | [] => []
  | c::cs => extend a c (shift a cs)

theorem shift_eq (a h : Rat) (p : List Rat) :
    poly h (shift a p) = poly (a+h) p := by
  induction p <;> simp [poly,shift,extend_eq, *]

private def mass : List Rat → Rat
  | [] => 0
  | b::bs => b.abs + mass bs

private theorem bound {h : Rat} (small : h.abs < 1) (p : List Rat) :
    (poly h p).abs ≤ mass p := by
  induction p with
  | nil => simp [poly,mass]
  | cons b bs ih =>
    rw [poly,mass]
    apply Rat.le_trans (triangle _ _)
    rw [abs_mul]
    have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt small)
      (Rat.abs_nonneg (x := poly h bs))
    grind

private def head (p : List Rat) := p.headD 0

private theorem expand (h : Rat) (p : List Rat) :
    poly h p = head p + h * poly h p.tail := by
  cases p <;> simp [poly,head,Rat.add_zero]

private theorem mass_nonneg (p : List Rat) : 0 ≤ mass p :=
  Rat.le_trans Rat.abs_nonneg (bound (h := 0) (by decide) p)

/-- A bound for the error in a polynomial on the unit interval about zero. -/
private theorem error {h : Rat} (small : h.abs < 1) (p : List Rat) :
    (poly h p - head p).abs ≤ h.abs * mass p.tail := by
  rw [show poly h p - head p = h*poly h p.tail by rw [expand h p]; grind, abs_mul]
  exact Rat.mul_le_mul_of_nonneg_left (bound small _) Rat.abs_nonneg

private theorem near_head (p : List Rat) {e : Rat} (he : 0 < e) :
    ∃ d : Rat, 0 < d ∧ ∀ h : Rat, h.abs < d → (poly h p - head p).abs < e := by
  have nonneg := mass_nonneg p.tail
  have pos : 0 < mass p.tail + 1 := by grind
  have r : 0 < e/(mass p.tail + 1) := by
    rw [Rat.div_def]
    exact Rat.mul_pos he (Rat.inv_pos.mpr pos)
  refine ⟨min 1 (e/(mass p.tail + 1)),by grind,?_⟩
  intro h hs
  have b := error (h := h) (by grind) p
  have u := Rat.mul_lt_mul_of_pos_right
    (show h.abs < e/(mass p.tail + 1) by grind) pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)] at u
  have := Rat.abs_nonneg (x := h)
  grind

private def diff (z : Rat) : List Rat → List Rat → List Rat
  | [], [] => []
  | p::ps, [] => p::ps
  | [], q::qs => (-z*q) :: diff z [] qs
  | p::ps, q::qs => (p-z*q) :: diff z ps qs

private theorem diff_eq (z h : Rat) (p q : List Rat) :
    poly h (diff z p q) = poly h p - z * poly h q := by
  induction q generalizing p with
  | nil => cases p <;> simp only [diff,poly] <;> grind
  | cons b bs ih =>
    cases p <;> simp only [diff,poly,ih] <;> grind

private theorem head_diff (z : Rat) (p q : List Rat) :
    head (diff z p q) = head p - z * head q := by
  have h := diff_eq z 0 p q
  have base (r : List Rat) : poly 0 r = head r := by rw [expand]; grind
  simpa only [base] using h

/-- This inequality also enforces a nonzero denominator, even when both
polynomials vanish. -/
private def Close (s : Side) (p q : List Rat) (z : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ h : Rat, s.accepts h → h.abs < δ →
      (poly h p - z * poly h q).abs < ε * (poly h q).abs

private theorem necessary {s : Side} {p q : List Rat} {z : Rat}
    (l : Close s p q z) : head p = z * head q := by
  apply Classical.byContradiction
  intro bad
  let a := head p - z*head q
  have pos := Rat.abs_pos_iff.mpr (show a ≠ 0 by unfold a; grind)
  have half : 0 < a.abs/2 := by grind
  have gain : 0 < mass q + 1 := by have := mass_nonneg q; grind
  let e := (a.abs/2)/(mass q + 1)
  have ep : 0 < e := by
    unfold e
    rw [Rat.div_def]
    exact Rat.mul_pos half (Rat.inv_pos.mpr gain)
  obtain ⟨d,hd,hd'⟩ := l e ep
  obtain ⟨r,hr,hr'⟩ := near_head (diff z p q) half
  obtain ⟨h,hs,hh⟩ := s.near (show 0 < min 1 (min d r) by grind)
  have hu := hd' h hs (by grind)
  have hl := hr' h (by grind)
  rw [diff_eq,head_diff] at hl
  change (poly h p - z*poly h q - a).abs < _ at hl
  have bound' := Rat.mul_le_mul_of_nonneg_left (bound (h := h) (by grind) q)
    (Rat.le_of_lt ep)
  have eq : e * (mass q+1) = a.abs/2 := Rat.div_mul_cancel (Rat.ne_of_gt gain)
  have t := triangle (poly h p - z*poly h q) (a - (poly h p - z*poly h q))
  rw [show poly h p - z*poly h q + (a - (poly h p - z*poly h q)) = a by grind,
    Rat.abs_sub_comm (x := a)] at t
  grind

private theorem sufficient (s : Side) {p q : List Rat} {z : Rat}
    (nz : head q ≠ 0) (eq : head p = z * head q) : Close s p q z := by
  intro ε he
  have pos := Rat.abs_pos_iff.mpr nz
  have half : 0 < (head q).abs/2 := by grind
  obtain ⟨d,hd,hd'⟩ := near_head q half
  obtain ⟨r,hr,hr'⟩ := near_head (diff z p q) (Rat.mul_pos he half)
  refine ⟨min d r,by grind,?_⟩
  intro h _ hh
  have hu := hd' h (by grind)
  have hl := hr' h (by grind)
  rw [diff_eq,head_diff,eq,Rat.sub_self,show ∀ x : Rat, x-0=x by grind] at hl
  have t := triangle (poly h q) (head q - poly h q)
  rw [show poly h q + (head q - poly h q) = head q by grind,
    Rat.abs_sub_comm (x := head q)] at t
  have := Rat.mul_lt_mul_of_pos_left (show (head q).abs/2 < (poly h q).abs by grind) he
  grind

private theorem cancel (s : Side) (p q : List Rat) (z : Rat)
    (hp : head p = 0) (hq : head q = 0) :
    Close s p q z ↔ Close s p.tail q.tail z := by
  unfold Close
  have step (e h : Rat) (a : s.accepts h) :
      (poly h p - z * poly h q).abs < e * (poly h q).abs ↔
      (poly h p.tail - z * poly h q.tail).abs < e * (poly h q.tail).abs := by
    rw [expand h p,expand h q,hp,hq,Rat.zero_add,Rat.zero_add,
      show h*poly h p.tail - z*(h*poly h q.tail) =
        h*(poly h p.tail - z*poly h q.tail) by grind,
      abs_mul,abs_mul,show e*(h.abs*(poly h q.tail).abs) =
        h.abs*(e*(poly h q.tail).abs) by grind]
    exact Rat.mul_lt_mul_left (Rat.abs_pos_iff.mpr (Side.ne a))
  constructor
  · intro l e he
    obtain ⟨d,hd,H⟩ := l e he
    exact ⟨d,hd,fun h a hd' => (step e h a).mp (H h a hd')⟩
  · intro l e he
    obtain ⟨d,hd,H⟩ := l e he
    exact ⟨d,hd,fun h a hd' => (step e h a).mpr (H h a hd')⟩

/-- Drop common factors of the offset. An exhausted denominator gives
no limit. A surviving constant term in the numerator alone is a pole. -/
def reduce (p : List Rat) : List Rat → Option Rat
  | [] => none
  | b::bs =>
    if b = 0 then
      if head p = 0 then reduce p.tail bs else none
    else some (head p / b)

private theorem reduce_iff (s : Side) (p q : List Rat) (z : Rat) :
    reduce p q = some z ↔ Close s p q z := by
  induction q generalizing p with
  | nil =>
    constructor
    · simp [reduce]
    · intro l
      obtain ⟨d,hd,H⟩ := l 1 (by decide)
      obtain ⟨h,hs,hh⟩ := s.near hd
      have u := H h hs hh
      rw [poly,Rat.abs_zero,Rat.mul_zero,Rat.mul_zero] at u
      exact False.elim (Rat.not_lt.mpr Rat.abs_nonneg u)
  | cons b bs ih =>
    rw [reduce]
    have hb : head (b::bs) = b := rfl
    split
    · rename_i e
      split
      · rename_i hp
        rw [ih, cancel s p (b::bs) z hp (hb.trans e)]
        rfl
      · rename_i hp
        constructor
        · simp
        · intro l
          have u := necessary l
          rw [hb,e,Rat.mul_zero] at u
          contradiction
    · rename_i ne
      rw [Option.some.injEq]
      constructor
      · intro e
        apply sufficient _ (hb ▸ ne)
        rw [← e,hb,Rat.div_mul_cancel ne]
      · intro l
        rw [necessary l,hb,Rat.mul_div_cancel ne]

def quotient (p q : Rat) : Option Rat := if q = 0 then none else some (p/q)

private theorem close_iff (p q z ε : Rat) :
    (p-z*q).abs < ε * q.abs ↔
      ∃ y, quotient p q = some y ∧ (y-z).abs < ε := by
  by_cases h : q = 0
  · subst q
    simp only [Rat.abs_zero,Rat.mul_zero,quotient,ite_true]
    have := Rat.abs_nonneg (x := p-z*0)
    grind
  · simp only [quotient,h,ite_false,Option.some.injEq,exists_eq_left']
    rw [← Rat.mul_lt_mul_right (a := (p/q-z).abs) (Rat.abs_pos_iff.mpr h),← abs_mul,
      show (p/q - z)*q = p-z*q by have := Rat.div_mul_cancel (a := p) h; grind]

theorem rational_limit (s : Side) (a : Rat) (p q : List Rat) (z : Rat) :
    reduce (shift a p) (shift a q) = some z ↔
      Tends s (fun h => quotient (poly (a+h) p) (poly (a+h) q)) z := by
  rw [reduce_iff s]
  simp only [Close,Tends,shift_eq,close_iff]

def pieces (f g : Rat → Option Rat) (h : Rat) := if h < 0 then f h else g h

theorem left_iff (f g : Rat → Option Rat) (z : Rat) :
    Tends .left (pieces f g) z ↔ Tends .left f z := by
  unfold Tends
  constructor <;> intro l e he <;> obtain ⟨d,hd,H⟩ := l e he <;>
    refine ⟨d,hd,fun h a hh => ?_⟩ <;>
    simpa only [pieces,show h < 0 from a,ite_true] using H h a hh

theorem right_iff (f g : Rat → Option Rat) (z : Rat) :
    Tends .right (pieces f g) z ↔ Tends .right g z := by
  unfold Tends
  constructor <;> intro l e he <;> obtain ⟨d,hd,H⟩ := l e he <;>
    refine ⟨d,hd,fun h a hh => ?_⟩ <;>
    simpa only [pieces,show ¬h < 0 by have : 0 < h := a; grind,ite_false] using H h a hh

theorem both_iff (f g : Rat → Option Rat) (z : Rat) :
    Tends .both (pieces f g) z ↔ Tends .left f z ∧ Tends .right g z := by
  rw [← left_iff f g,← right_iff f g]
  constructor
  · intro l
    constructor <;> intro e he <;> obtain ⟨d,hd,H⟩ := l e he <;>
      exact ⟨d,hd,fun h a => H h (Side.ne a)⟩
  · rintro ⟨l,r⟩ e he
    obtain ⟨d,hd,H⟩ := l e he
    obtain ⟨b,hb,B⟩ := r e he
    refine ⟨min d b,by grind,?_⟩
    intro h a hh
    by_cases hn : h < 0
    · exact H h hn (by grind)
    · exact B h (show 0 < h by have : h ≠ 0 := a; grind) (by grind)

structure Branch where
  numerator : List (Option Rat)
  denominator : List (Option Rat)

def Branch.eval (b : Branch) (a : Option Rat) (h : Rat) : Option Rat := do
  let x ← a
  let p ← b.numerator.mapM id
  let q ← b.denominator.mapM id
  quotient (poly (x+h) p) (poly (x+h) q)

def Branch.limit (b : Branch) (a : Option Rat) : Option Rat := do
  let x ← a
  let p ← b.numerator.mapM id
  let q ← b.denominator.mapM id
  reduce (shift x p) (shift x q)

private theorem undefined (s : Side) (z : Rat) : ¬Tends s (fun _ => none) z := by
  intro l
  obtain ⟨d,hd,H⟩ := l 1 (by decide)
  obtain ⟨h,hs,hh⟩ := s.near hd
  obtain ⟨y,e,_⟩ := H h hs hh
  contradiction

theorem Branch.limit_iff (b : Branch) (s : Side) (a : Option Rat) (z : Rat) :
    b.limit a = some z ↔ Tends s (b.eval a) z := by
  unfold limit eval
  cases a <;> cases b.numerator.mapM id <;> cases b.denominator.mapM id <;>
    simp [undefined,rational_limit s]

inductive Formula where
  | single (b : Branch)
  | split (l r : Branch)

structure Query where
  side : Side
  point : Option Rat
  formula : Formula

def Query.eval (q : Query) : Rat → Option Rat :=
  match q.formula with
  | .single b => b.eval q.point
  | .split l r => pieces (l.eval q.point) (r.eval q.point)

def Query.limit (q : Query) : Option Rat :=
  match q.formula with
  | .single b => b.limit q.point
  | .split l r =>
    match q.side with
    | .left => l.limit q.point
    | .right => r.limit q.point
    | .both =>
      let y := l.limit q.point
      if y = r.limit q.point then y else none

theorem Query.limit_iff (q : Query) (z : Rat) :
    q.limit = some z ↔ Tends q.side q.eval z := by
  rcases q with ⟨s,a,b|⟨l,r⟩⟩
  · exact b.limit_iff s a z
  cases s
  · exact (l.limit_iff .left a z).trans (left_iff _ (r.eval a) _).symm
  · exact (r.limit_iff .right a z).trans (right_iff (l.eval a) _ _).symm
  · simp only [limit,eval,both_iff,← Branch.limit_iff]
    split <;> grind

noncomputable def Query.read (q : Query) : Option Rat := by
  classical
  exact if h : ∃ z, Tends q.side q.eval z then some (Classical.choose h) else none

theorem Query.correct (q : Query) : q.read = q.limit := by
  unfold read
  split
  · rename_i h
    exact ((q.limit_iff _).mpr (Classical.choose_spec h)).symm
  · rename_i h
    cases e : q.limit with
    | none => rfl
    | some z => exact False.elim (h ⟨z,(q.limit_iff z).mp e⟩)

noncomputable def reading (qs : List Query) := qs.map Query.read
def solve (qs : List Query) := qs.map Query.limit

theorem exact (qs : List Query) : reading qs = solve qs := by
  rw [reading,solve,show Query.read = Query.limit from funext Query.correct]

end Problema.FunctionLimit

namespace Problema.Standard.FunctionLimits

structure Input where
  queries : List FunctionLimit.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (FunctionLimit.reading i.queries) i.bound

def run (i : Input) := Rationals.solve (Fraction.domain (FunctionLimit.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (FunctionLimit.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.FunctionLimits
