import Problema.Standard
import Problema.Spectrum

namespace Problema.Radical

/-- Coordinates in the algebra Q[T]/(T² - d), even when d is a square. -/
abbrev Pair := Rat × Rat
abbrev Action := Pair → Pair

def plus (x y : Pair) : Pair := (x.1 + y.1, x.2 + y.2)
def minus (x y : Pair) : Pair := (x.1 - y.1, x.2 - y.2)
def flip (x : Pair) : Pair := (x.1, -x.2)
def times (d : Rat) (x y : Pair) : Pair :=
  (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def power (d : Rat) (x : Pair) : Nat → Pair
  | 0 => (1, 0)
  | n+1 => times d x (power d x n)

theorem power_add (d : Rat) (x : Pair) (n m : Nat) :
    power d x (n + m) = times d (power d x n) (power d x m) := by
  induction m with
  | zero => simp [power,times,Rat.add_zero,Rat.zero_add]
  | succ m ih =>
    rw [Nat.add_succ,power,power,ih]
    simp only [times,Prod.mk.injEq]
    grind

def fast (d : Rat) (x : Pair) (n : Nat) : Pair :=
  if h : n = 0 then (1, 0)
  else
    let y := fast d x (n / 2)
    let z := times d y y
    if n % 2 = 0 then z else times d x z
termination_by n
decreasing_by omega

theorem fast_exact (d : Rat) (x : Pair) (n : Nat) : power d x n = fast d x n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [fast]
    split
    · subst n; rfl
    · dsimp only
      split <;> simp only [← ih (n/2) (by omega), ← power_add]
      · exact congrArg (power d x) (by omega)
      · rw [← power]; exact congrArg (power d x) (by omega)

/-- The regular representation. Multiplication by T swaps the coordinates
    and scales the new constant by d. Products compose linear maps. -/
def action (d : Rat) (x : Pair) : Action := fun v =>
  plus (x.1*v.1, x.1*v.2) (x.2*(d*v.2), x.2*v.1)

def repeatMap (f : Action) : Nat → Action
  | 0 => id
  | n+1 => f ∘ repeatMap f n

theorem times_action (d : Rat) (x y : Pair) :
    action d (times d x y) = action d x ∘ action d y := by
  funext v
  simp only [action,Function.comp_apply,plus,times,Prod.mk.injEq]
  grind

theorem power_action (d : Rat) (x : Pair) (n : Nat) :
    action d (fast d x n) = repeatMap (action d x) n := by
  rw [← fast_exact]
  induction n with
  | zero => funext v; simp [action,plus,power,repeatMap,Rat.add_zero]
  | succ n ih => rw [power,repeatMap,times_action,ih]

inductive Expr where
  | surd (a b : Option Rat)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | conjugate (x : Expr)
  | power (x : Expr) (n : Nat)

def Expr.read (d : Rat) : Expr → Option Action
  | .surd a b => do return action d (← a, ← b)
  | .add x y => do
    let u ← x.read d
    let v ← y.read d
    return fun p => plus (u p) (v p)
  | .sub x y => do
    let u ← x.read d
    let v ← y.read d
    return fun p => minus (u p) (v p)
  | .mul x y => do return (← x.read d) ∘ (← y.read d)
  | .conjugate x => do return flip ∘ (← x.read d) ∘ flip
  | .power x n => do return repeatMap (← x.read d) n

def Expr.eval (d : Rat) : Expr → Option Pair
  | .surd a b => do return (← a, ← b)
  | .add x y => do return plus (← x.eval d) (← y.eval d)
  | .sub x y => do return minus (← x.eval d) (← y.eval d)
  | .mul x y => do return times d (← x.eval d) (← y.eval d)
  | .conjugate x => do return flip (← x.eval d)
  | .power x n => do return fast d (← x.eval d) n

theorem Expr.correct (d : Rat) (e : Expr) :
    e.read d = (e.eval d).map (action d) := by
  induction e with
  | surd a b => cases a <;> cases b <;> rfl
  | power x n ih =>
    rw [read,eval,ih]
    cases x.eval d <;> simp [power_action]
  | conjugate x ih =>
    rw [read,eval,ih]
    cases x.eval d <;> simp
    funext p
    simp only [action,plus,Function.comp_apply,flip,Prod.mk.injEq]
    grind
  | add x y ix iy | sub x y ix iy | mul x y ix iy =>
    rw [read,eval,ix,iy]
    cases x.eval d <;> cases y.eval d <;> simp [times_action]
    all_goals
      funext p
      simp only [action,plus,minus,Prod.mk.injEq]
      grind

/-- Rational cuts for the magnitude |b|√d. A nonnegative lower bound
    witnesses a+b√d ≥ 0 for b ≥ 0, an upper bound for b < 0. -/
def Above (d : Rat) (x : Pair) : Prop :=
  ∃ q : Rat, 0 ≤ q ∧
    if 0 ≤ x.2 then q*q ≤ x.2*x.2*d ∧ 0 ≤ x.1 + q
    else x.2*x.2*d ≤ q*q ∧ 0 ≤ x.1 - q

def nonnegative (d : Rat) (x : Pair) : Prop :=
  if 0 ≤ x.2 then 0 ≤ x.1 ∨ x.1*x.1 ≤ x.2*x.2*d
  else 0 ≤ x.1 ∧ x.2*x.2*d ≤ x.1*x.1

instance (d : Rat) (x : Pair) : Decidable (nonnegative d x) := by
  unfold nonnegative
  infer_instance

private theorem squares {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : a*a ≤ b*b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h ha)
    (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans ha h))

theorem above_iff {d : Rat} (hd : 0 ≤ d) (x : Pair) :
    Above d x ↔ nonnegative d x := by
  unfold Above nonnegative
  by_cases b : 0 ≤ x.2
  · simp only [ite_eq_left b]
    constructor
    · rintro ⟨q,hq,h,ha⟩
      by_cases a : 0 ≤ x.1
      · exact Or.inl a
      have hh := squares (a := -x.1) (b := q) (by grind) (by grind)
      exact Or.inr (Rat.le_trans (by grind : x.1*x.1 ≤ q*q) h)
    · intro ha
      by_cases a : 0 ≤ x.1
      · exact ⟨0,Rat.le_refl,by simpa using Rat.mul_nonneg (Rat.mul_nonneg b b) hd,by grind⟩
      exact ⟨-x.1,by grind,by grind,by grind⟩
  · simp only [ite_eq_right b]
    constructor
    · rintro ⟨q,hq,h,ha⟩
      exact ⟨by grind, Rat.le_trans h (squares hq (by grind))⟩
    · rintro ⟨ha,h⟩
      exact ⟨x.1,ha,h,by grind⟩

noncomputable def direction (d : Rat) (x : Pair) : Rat := by
  classical
  exact if Above d x then (if Above d (-x.1,-x.2) then 0 else 1) else -1

def sign (d : Rat) (x : Pair) : Rat :=
  if nonnegative d x then (if nonnegative d (-x.1,-x.2) then 0 else 1) else -1

theorem direction_exact {d : Rat} (hd : 0 ≤ d) (x : Pair) : direction d x = sign d x := by
  simp only [direction,sign,above_iff hd]

/-- Rational projection exists for a zero radical coefficient or a
    rational nonnegative root. This definition searches no bounded grid. -/
noncomputable def rational (d : Rat) (x : Pair) : Option Rat := by
  classical
  exact if x.2 = 0 then some x.1
    else if h : ∃ t : Rat, 0 ≤ t ∧ t ^ 2 = d then some (x.1 + x.2 * h.choose)
    else none

def value (d : Rat) (x : Pair) : Option Rat :=
  if x.2 = 0 then some x.1
  else
    let r := Spectrum.radical d
    if r ^ 2 = d then some (x.1 + x.2*r) else none

theorem value_exact (d : Rat) (x : Pair) : rational d x = value d x := by
  unfold rational value
  split
  · rfl
  · split
    · rename_i h
      have eq : Spectrum.radical d = h.choose := by
        exact (congrArg Spectrum.radical h.choose_spec.2.symm).trans
          (Spectrum.radical_square h.choose h.choose_spec.1)
      simp [eq,h.choose_spec.2]
    · rename_i h
      have ne : (Spectrum.radical d)^2 ≠ d := fun he =>
        h ⟨_, Spectrum.radical_nonneg d, he⟩
      simp [ne]

section

open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R]

/-- Any linearly ordered commutative ring with an order embedding of Q
    and a chosen nonnegative square root of the radicand. -/
structure Root (R : Type) [CommRing R] [LE R] (d : Rat) where
  embed : Rat → R
  zero : embed 0 = 0
  one : embed 1 = 1
  add : ∀ a b, embed (a + b) = embed a + embed b
  sub : ∀ a b, embed (a - b) = embed a - embed b
  mul : ∀ a b, embed (a * b) = embed a * embed b
  order : ∀ a b, embed a ≤ embed b ↔ a ≤ b
  r : R
  pos : 0 ≤ r
  sq : r*r = embed d

variable {d : Rat} (s : Root R d)

def Root.eval (x : Pair) : R := s.embed x.1 + s.embed x.2 * s.r

theorem Root.product (x y : Pair) :
    s.eval (times d x y) = s.eval x * s.eval y := by
  simp only [eval,times,s.add,s.mul]
  have := s.sq
  grind

theorem Root.linear (x v : Pair) :
    s.eval (action d x v) = s.eval x * s.eval v := by
  rw [← s.product]
  congr 1
  simp only [action,plus,times,Prod.mk.injEq]
  grind

variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem sqle {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*x ≤ y*y ↔ x ≤ y := by
  constructor
  · intro h
    by_cases hxy : y < x
    · have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt hxy) hy
      have h₂ := OrderedRing.mul_lt_mul_of_pos_right hxy (Std.lt_of_le_of_lt hy hxy)
      exact False.elim ((Std.not_le.mpr (Std.lt_of_le_of_lt h₁ h₂)) h)
    · exact Std.not_lt.mp hxy
  · intro h
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left h hx)
      (OrderedRing.mul_le_mul_of_nonneg_right h hy)

theorem Root.nonnegative_iff (x : Pair) :
    nonnegative d x ↔ 0 ≤ s.eval x := by
  have b : 0 ≤ s.embed x.2 ↔ 0 ≤ x.2 := by rw [← s.zero,s.order]
  have a : 0 ≤ s.embed x.1 ↔ 0 ≤ x.1 := by rw [← s.zero,s.order]
  have h : s.embed (x.2*x.2*d) = s.embed x.2*s.r*(s.embed x.2*s.r) := by
    rw [s.mul,s.mul,← s.sq]
    grind
  unfold nonnegative eval
  rw [← a,← s.order (x.1*x.1),← s.order (x.2*x.2*d),h,s.mul]
  split
  · rename_i hb
    have hbr := OrderedRing.mul_nonneg (b.mpr hb) s.pos
    by_cases ha : 0 ≤ s.embed x.1
    · grind
    have hle := sqle (x := -s.embed x.1) (by grind) hbr
    rw [Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg] at hle
    grind
  · rename_i hb
    have hbr := OrderedRing.mul_nonpos_of_nonpos_of_nonneg (Std.le_of_lt (Std.not_le.mp (mt b.mp hb))) s.pos
    by_cases ha : 0 ≤ s.embed x.1
    · have hle := sqle (x := -(s.embed x.2*s.r)) (by grind) ha
      rw [Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg] at hle
      grind
    · grind

theorem Root.sign_exact [DecidableLE R] (x : Pair) : sign d x =
    if 0 ≤ s.eval x then (if s.eval x ≤ 0 then 0 else 1) else -1 := by
  have neg (a : Rat) : s.embed (-a) = -s.embed a := by
    rw [show -a = 0-a by grind,s.sub,s.zero]
    grind
  have hn : s.eval (-x.1,-x.2) = -s.eval x := by simp only [eval,neg]; grind
  simp only [sign,s.nonnegative_iff,hn,OrderedAdd.neg_nonneg_iff]

theorem Root.compare_exact [DecidableLE R] (x y : Pair) : sign d (minus x y) =
    if s.eval y ≤ s.eval x then (if s.eval x ≤ s.eval y then 0 else 1) else -1 := by
  have h : s.eval (minus x y) = s.eval x - s.eval y := by
    simp only [eval,minus,s.sub]
    grind
  rw [s.sign_exact,h]
  split <;> split <;> grind

theorem Root.value_iff (x : Pair) (z : Rat) :
    value d x = some z ↔ s.eval x = s.embed z := by
  have inj (u v : Rat) : s.embed u = s.embed v ↔ u = v := by
    refine ⟨fun h => Rat.le_antisymm ((s.order u v).mp ?_) ((s.order v u).mp ?_),
      congrArg s.embed⟩ <;> rw [h] <;> exact Std.le_refl _
  have unique (t : Rat) (ht : 0 ≤ t) (he : t ^ 2 = d) : s.embed t = s.r := by
    have pos : 0 ≤ s.embed t := by rw [← s.zero,s.order]; exact ht
    have eq : s.embed t * s.embed t = s.r*s.r := by
      rw [Rat.pow_succ,Rat.pow_one] at he
      rw [s.sq,← s.mul,he]
    exact Std.le_antisymm ((sqle pos s.pos).mp (Std.le_of_eq eq))
      ((sqle s.pos pos).mp (Std.le_of_eq eq.symm))
  rw [← value_exact]
  unfold rational eval
  split
  · rename_i h
    rw [h,s.zero,Semiring.zero_mul,Semiring.add_zero,inj]
    simp
  split
  · rename_i h
    rw [Option.some.injEq,← inj (x.1+x.2*h.choose),s.add,s.mul,
      unique _ h.choose_spec.1 h.choose_spec.2]
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    intro he
    let t := (z-x.1)/x.2
    have ht : s.embed t = s.r := by
      have h₁ : s.embed t * s.embed x.2 = s.embed z - s.embed x.1 := by
        rw [← s.mul,Rat.div_mul_cancel (by assumption),s.sub]
      have h₂ : s.embed x.2 * s.embed x.2⁻¹ = 1 := by
        rw [← s.mul,Rat.mul_inv_cancel _ (by assumption),s.one]
      grind
    apply h
    refine ⟨t,?_,?_⟩
    · rw [← s.order,s.zero,ht]
      exact s.pos
    · rw [← inj,Rat.pow_succ,Rat.pow_one,s.mul,ht,s.sq]

end

inductive Query where
  | sign (x : Expr)
  | compare (x y : Expr)
  | value (x : Expr)
  | constant (x : Expr)
  | coefficient (x : Expr)
  | trace (x : Expr)
  | norm (x : Expr)

/-- The reference reads the columns on the standard basis. Trace and
    norm are the trace and determinant of multiplication by the element. -/
noncomputable def Query.read (d : Rat) : Query → Option Rat
  | .sign x => (x.read d).map fun f => direction d (f (1,0))
  | .compare x y => do
    let f ← x.read d
    let g ← y.read d
    return direction d (minus (f (1,0)) (g (1,0)))
  | .value x => (x.read d).bind fun f => rational d (f (1,0))
  | .constant x => (x.read d).map fun f => (f (1,0)).1
  | .coefficient x => (x.read d).map fun f => (f (1,0)).2
  | .trace x => (x.read d).map fun f => (f (1,0)).1 + (f (0,1)).2
  | .norm x => (x.read d).map fun f =>
    (f (1,0)).1 * (f (0,1)).2 - (f (0,1)).1 * (f (1,0)).2

def Query.eval (d : Rat) : Query → Option Rat
  | .sign x => (x.eval d).map (Radical.sign d)
  | .compare x y => (Expr.sub x y).eval d |>.map (Radical.sign d)
  | .value x => (x.eval d).bind (Radical.value d)
  | .constant x => (x.eval d).map Prod.fst
  | .coefficient x => (x.eval d).map Prod.snd
  | .trace x => (x.eval d).map fun p => 2 * p.1
  | .norm x => (x.eval d).map fun p => p.1*p.1 - p.2*p.2*d

theorem Query.correct {d : Rat} (hd : 0 ≤ d) (q : Query) : q.read d = q.eval d := by
  have unit (p : Pair) : action d p (1,0) = p := by
    simp [action,plus,Rat.add_zero,Rat.zero_add]
  cases q with
  | compare x y =>
    rw [read,eval,Expr.eval,Expr.correct,Expr.correct]
    cases x.eval d <;> cases y.eval d <;> simp [unit,direction_exact hd]
  | sign x | value x | constant x | coefficient x | trace x | norm x =>
    rw [read,eval,Expr.correct]
    cases x.eval d <;> simp [unit,direction_exact hd,value_exact]
    all_goals simp only [action,plus]; grind

noncomputable def reading (d : Option Rat) (qs : List Query) : List (Option Rat) :=
  match d with
  | none => []
  | some t => if 0 ≤ t then qs.map (Query.read t) else []

def solve (d : Option Rat) (qs : List Query) : List (Option Rat) :=
  match d with
  | none => []
  | some t => if t < 0 then [] else qs.map (Query.eval t)

theorem exact (d : Option Rat) (qs : List Query) : reading d qs = solve d qs := by
  cases d with
  | none => rfl
  | some t =>
    rw [reading,solve]
    by_cases h : 0 ≤ t
    · rw [ite_eq_left h,ite_eq_right (Rat.not_lt.mpr h)]
      exact congrArg (fun f => qs.map f) (funext (Query.correct h))
    · rw [ite_eq_right h,ite_eq_left (Rat.not_le.mp h)]

end Problema.Radical

namespace Problema.Standard.Radicals

structure Input where
  radicand : Option Rat
  queries : List Radical.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Radical.reading i.radicand i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Radical.solve i.radicand i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Radical.exact i.radicand i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Radicals
