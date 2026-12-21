import Problema.Standard
import Problema.PolynomialRoot

namespace Problema.Equation

open PolynomialRoot

/-- The displayed equation A/B = C/D, with constant coefficients first. -/
structure Equality (α : Type) where
  a : List α
  b : List α
  c : List α
  d : List α

def quotient (p q : List Rat) (x : Rat) : Option Rat :=
  if eval x q = 0 then none else some (eval x p / eval x q)

def Holds (e : Equality Rat) (x : Rat) :=
  ∃ y, quotient e.a e.b x = some y ∧ quotient e.c e.d x = some y

def Infinite (e : Equality Rat) (integral : Bool) :=
  ∀ xs : List Rat, ∃ x ∉ xs, inDomain integral x ∧ Holds e x

private def plus : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

private def scale (a : Rat) (p : List Rat) := p.map (a * ·)

def times (q : List Rat) : List Rat → List Rat
  | [] => []
  | a :: p => plus (scale a q) (0 :: times q p)

private theorem add_eval (x : Rat) (p q : List Rat) :
    eval x (plus p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [plus,eval,Rat.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,eval,Rat.add_zero]
    | cons b q =>
      rw [plus,eval,ih,eval,eval]
      grind

private theorem scale_eval (x a : Rat) (p : List Rat) :
    eval x (scale a p) = a * eval x p := by
  induction p with
  | nil => simp [scale,eval,Rat.mul_zero]
  | cons b p ih =>
    change eval x (a*b :: scale a p) = _
    rw [eval,ih,eval]
    grind

theorem product_eval (x : Rat) (p q : List Rat) :
    eval x (times q p) = eval x p * eval x q := by
  induction p with
  | nil => simp [times,eval,Rat.zero_mul]
  | cons a p ih =>
    rw [times,add_eval,scale_eval,eval,ih,eval]
    grind

def residual (e : Equality Rat) :=
  plus (times e.d e.a) (scale (-1) (times e.b e.c))

theorem residual_eval (e : Equality Rat) (x : Rat) :
    eval x (residual e) = eval x e.a * eval x e.d - eval x e.c * eval x e.b := by
  rw [residual,add_eval,scale_eval,product_eval,product_eval]
  grind

/-- Both original denominators survive clearing, including removable singularities. -/
theorem clearing (e : Equality Rat) (x : Rat) :
    Holds e x ↔ eval x (residual e) = 0 ∧ eval x e.b ≠ 0 ∧ eval x e.d ≠ 0 := by
  by_cases hb : eval x e.b = 0
  · simp [Holds,quotient,hb]
  by_cases hd : eval x e.d = 0
  · simp [Holds,quotient,hd]
  simp only [Holds,quotient,hb,hd,↓reduceIte,Option.some.injEq,residual_eval]
  have h₁ := Rat.div_mul_cancel (a := eval x e.a) hb
  have h₂ := Rat.div_mul_cancel (a := eval x e.c) hd
  constructor
  · rintro ⟨_,rfl,h⟩
    grind
  · intro h
    refine ⟨_,rfl,?_⟩
    grind

private theorem vanishes {p : List Rat} (h : allZero p) (x : Rat) : eval x p = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [allZero,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [eval,h.1,ih h.2,Rat.mul_zero,Rat.zero_add]

def infiniteFlag (e : Equality Rat) :=
  allZero (residual e) && !allZero e.b && !allZero e.d

/-- A polynomial identity leaves infinitely many solutions in either domain
    exactly when neither denominator vanishes identically. -/
theorem infinite_iff (e : Equality Rat) (integral : Bool) :
    infiniteFlag e ↔ Infinite e integral := by
  simp only [infiniteFlag,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hz,hb⟩,hd⟩ xs
    obtain ⟨x,hx,domain,h⟩ := (PolynomialRoot.infinite_iff integral _).mp hz
      (xs ++ PolynomialRoot.roots integral e.b ++ PolynomialRoot.roots integral e.d)
    simp only [List.mem_append,not_or] at hx
    refine ⟨x,hx.1.1,domain,(clearing e x).mpr ⟨h,?_,?_⟩⟩
    · exact fun z => hx.1.2 ((roots_iff ..).mpr ⟨hb,domain,z⟩)
    · exact fun z => hx.2 ((roots_iff ..).mpr ⟨hd,domain,z⟩)
  · intro h
    obtain ⟨x,_,_,hx⟩ := h []
    obtain ⟨_,hb,hd⟩ := (clearing e x).mp hx
    refine ⟨⟨(PolynomialRoot.infinite_iff integral _).mpr ?_,?_⟩,?_⟩
    · intro xs
      obtain ⟨y,hy,domain,sol⟩ := h xs
      exact ⟨y,hy,domain,((clearing e y).mp sol).1⟩
    · exact Bool.eq_false_iff.mpr fun z => hb (vanishes z x)
    · exact Bool.eq_false_iff.mpr fun z => hd (vanishes z x)

def agrees (e : Equality Rat) (x : Rat) :=
  (quotient e.a e.b x).any fun y => quotient e.c e.d x == some y

theorem agrees_iff (e : Equality Rat) (x : Rat) : agrees e x ↔ Holds e x := by
  unfold agrees Holds
  cases quotient e.a e.b x <;> simp

/-- Use the divisor order for listing, but compare the original partial quotients. -/
def listing (e : Equality Rat) (integral : Bool) :=
  if allZero (residual e) then [] else
    (candidates integral (clearDen (residual e))).filter fun x =>
      inDomain integral x && agrees e x

def allowed (e : Equality Rat) (x : Rat) := eval x e.b != 0 && eval x e.d != 0

def search (e : Equality Rat) (integral : Bool) :=
  (compute (if integral then .integral else .rational) (residual e)).filter (allowed e)

private theorem filtered (e : Equality Rat) (integral : Bool) :
    search e integral = (PolynomialRoot.roots integral (residual e)).filter (allowed e) := by
  rw [search,← computed]
  cases integral <;> rfl

theorem listing_exact (e : Equality Rat) (integral : Bool) :
    listing e integral = search e integral := by
  rw [listing,filtered,PolynomialRoot.roots]
  split
  · rfl
  · rw [List.filter_filter]
    congr 1
    funext x
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,beq_iff_eq,agrees_iff,clearing,allowed,
      bne_iff_ne,and_assoc,and_comm]

/-- An unrestricted membership theorem, independent of the enumeration order. -/
theorem listing_iff (e : Equality Rat) (integral : Bool) (x : Rat) :
    x ∈ listing e integral ↔ ¬ Infinite e integral ∧ inDomain integral x ∧ Holds e x := by
  rw [listing_exact,filtered,List.mem_filter,PolynomialRoot.roots_iff,← infinite_iff,clearing]
  simp only [allowed,Bool.and_eq_true,bne_iff_ne,infiniteFlag,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h,dom,hx⟩,hb,hd⟩
    exact ⟨fun z => by simp [h] at z,dom,hx,hb,hd⟩
  · rintro ⟨h,dom,hx,hb,hd⟩
    refine ⟨⟨Bool.eq_false_iff.mpr fun hz => h ⟨⟨hz,?_⟩,?_⟩,dom,hx⟩,hb,hd⟩
    · exact Bool.eq_false_iff.mpr fun z => hb (vanishes z x)
    · exact Bool.eq_false_iff.mpr fun z => hd (vanishes z x)

abbrev Query := Kind × Equality (Option Rat)

def resolve (e : Equality (Option Rat)) : Option (Equality Rat) := do
  return ⟨← e.a.mapM id, ← e.b.mapM id, ← e.c.mapM id, ← e.d.mapM id⟩

open scoped Classical in
noncomputable def direct (e : Equality Rat) : Kind → List Rat
  | .rational => listing e false
  | .integral => listing e true
  | .infinite => [if Infinite e false then 1 else 0]

def evaluate (e : Equality Rat) : Kind → List Rat
  | .rational => search e false
  | .integral => search e true
  | .infinite => [if infiniteFlag e then 1 else 0]

theorem direct_exact (e : Equality Rat) (k : Kind) : direct e k = evaluate e k := by
  cases k with
  | rational => exact listing_exact e false
  | integral => exact listing_exact e true
  | infinite =>
    have h := infinite_iff e false
    by_cases hz : Infinite e false <;> simp [direct,evaluate,h,hz]

def results (f : Equality Rat → Kind → List Rat) (qs : List Query) :=
  qs.flatMap fun (k,ts) => match resolve ts with
    | none => []
    | some e => (f e k).map some

noncomputable def reading (qs : List Query) := results direct qs
def solve (qs : List Query) := results evaluate qs

theorem exact (qs : List Query) : reading qs = solve qs := by
  rw [reading,solve,show direct = evaluate from funext fun e => funext (direct_exact e)]

open scoped Classical in
def denotes (qs : List Query) (x : Rat) : Prop :=
  ∃ q ∈ qs, ∃ e, resolve q.2 = some e ∧
    match q.1 with
    | .rational => ¬ Infinite e false ∧ inDomain false x ∧ Holds e x
    | .integral => ¬ Infinite e true ∧ inDomain true x ∧ Holds e x
    | .infinite => x = if Infinite e false then 1 else 0

theorem identified (qs : List Query) (x : Rat) :
    some x ∈ reading qs ↔ denotes qs x := by
  rw [reading,results,List.mem_flatMap,denotes]
  apply exists_congr
  rintro ⟨k,ts⟩
  cases h : resolve ts with
  | none => simp [h]
  | some e => cases k <;> simp [h,direct,listing_iff]

end Problema.Equation

namespace Problema.Standard.Equations

structure Input where
  queries : List Equation.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  { Rationals.values (Equation.reading i.queries) i.bound with
    rule := Equation.denotes i.queries }

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Equation.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => by
    unfold reference
    rw [show Equation.denotes i.queries =
      (fun z => some z ∈ Equation.reading i.queries) from
        funext fun z => propext (Equation.identified _ z).symm]
    exact Rationals.agree _ _ i.bound (Equation.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Equations
