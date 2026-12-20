import Problema.Standard
import Problema.PolynomialRoot

namespace Problema.Derivative

open PolynomialRoot (eval)
abbrev Poly := List Rat

/-- Two-sided limit of the difference quotient over the rationals. -/
def HasDerivative (f : Rat → Rat) (x d : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h → h < δ →
    let s := (f (x+h) - f x) / h
    d - ε < s ∧ s < d + ε

private theorem intersect {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    ∃ h : Rat, 0 < h ∧ h < a ∧ h < b := by
  by_cases hab : a < b
  · exact ⟨a/2, by grind⟩
  · exact ⟨b/2, by grind⟩

theorem unique {f : Rat → Rat} {x a b : Rat}
    (ha : HasDerivative f x a) (hb : HasDerivative f x b) : a = b := by
  suffices ∀ ε : Rat, 0 < ε → a - ε < b + ε ∧ b - ε < a + ε by
    by_cases h : a = b
    · exact h
    by_cases h' : a < b
    · have := this ((b-a)/2) (by grind)
      grind
    · have := this ((a-b)/2) (by grind)
      grind
  intro ε he
  obtain ⟨δ,hd,p⟩ := ha ε he
  obtain ⟨η,hn,q⟩ := hb ε he
  obtain ⟨h,hp,hd',hn'⟩ := intersect hd hn
  specialize p h (by grind) (by grind) hd'
  specialize q h (by grind) (by grind) hn'
  grind

/-- Coefficients of c + (x+H) p(H), in ascending powers of H. -/
def linear (x c : Rat) : Poly → Poly
  | [] => [c]
  | d :: ds => (c + x*d) :: linear x d ds

def translate (x : Rat) : Poly → Poly
  | [] => []
  | c :: cs => linear x c (translate x cs)

theorem translation (x h : Rat) (p : Poly) :
    eval h (translate x p) = eval (x+h) p := by
  have aux (c : Rat) (q : Poly) : eval h (linear x c q) = c + (x+h)*eval h q := by
    induction q generalizing c with
    | nil => simp [linear,eval,Rat.mul_zero,Rat.add_zero]
    | cons d ds ih => rw [linear,eval,ih,eval]; grind
  induction p with
  | nil => rfl
  | cons c cs ih => rw [translate,aux,ih,eval]

def weighted (k : Rat) : Poly → Poly
  | [] => []
  | c :: cs => k*c :: weighted (k+1) cs

def diff (p : Poly) : Poly := weighted 1 p.tail

theorem product_step (c x : Rat) (p : Poly) :
    eval x (diff (c :: p)) = eval x p + x * eval x (diff p) := by
  have aux (k : Rat) (q : Poly) :
      eval x (weighted k q) = k * eval x q + x * eval x (diff q) := by
    induction q generalizing k with
    | nil => simp [diff,weighted,eval,Rat.mul_zero,Rat.add_zero]
    | cons d ds ih =>
      change eval x (weighted k (d :: ds)) = k * eval x (d :: ds) + x * eval x (weighted 1 ds)
      rw [weighted,eval,eval,ih,ih 1]
      grind
  simpa only [Rat.one_mul] using! aux 1 p

def quotient (x : Rat) (p : Poly) := (translate x p).tail

theorem difference (p : Poly) (x h : Rat) :
    eval (x+h) p - eval x p = h * eval h (quotient x p) := by
  have h0 := translation x 0 p
  rw [Rat.add_zero] at h0
  rw [← translation, ← h0, quotient]
  cases translate x p <;> simp only [eval,List.tail_nil,List.tail_cons] <;> grind

theorem slope (p : Poly) (x : Rat) : eval 0 (quotient x p) = eval x (diff p) := by
  have aux (c : Rat) (q : Poly) :
      eval 0 (linear x c q).tail = eval 0 q + x * eval 0 q.tail := by
    cases q with
    | nil => simp [linear,eval,Rat.mul_zero,Rat.add_zero]
    | cons d ds =>
      cases ds <;> simp only [linear, List.tail_cons,eval] <;> grind
  induction p with
  | nil => rfl
  | cons c cs ih =>
    rw [quotient,translate,aux,translation, Rat.add_zero, product_step, ← ih]
    rfl

private theorem small_product (ε b h y : Rat) (hb : 0 < b)
    (hy : -b < y) (hy' : y < b) (hh : -(ε/b) < h) (hh' : h < ε/b) :
    -ε < h*y ∧ h*y < ε := by
  have p := (Rat.lt_div_iff hb).mp hh'
  have n := (Rat.lt_div_iff hb).mp (show -h < ε/b by grind)
  by_cases hp : 0 < h
  · have := Rat.mul_lt_mul_of_pos_left hy hp
    have := Rat.mul_lt_mul_of_pos_left hy' hp
    grind
  by_cases hn : 0 < -h
  · have := Rat.mul_lt_mul_of_pos_left hy hn
    have := Rat.mul_lt_mul_of_pos_left hy' hn
    grind
  have hz : h = 0 := by grind
  subst h
  rw [Rat.zero_mul] at p ⊢
  grind

/-- At the origin only the constant term survives in the limit. -/
theorem continuous_zero (p : Poly) (ε : Rat) (he : 0 < ε) :
    ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, -δ < h → h < δ →
      eval 0 p - ε < eval h p ∧ eval h p < eval 0 p + ε := by
  induction p generalizing ε with
  | nil => exact ⟨1,by grind,fun h _ _ => by rw [eval,eval]; grind⟩
  | cons c cs ih =>
    obtain ⟨δ,hd,f⟩ := ih 1 (by decide)
    let b := Rat.abs (eval 0 cs) + 1
    have bounds : 0 < b ∧ -b ≤ eval 0 cs - 1 ∧ eval 0 cs + 1 ≤ b := by
      unfold b
      by_cases hh : 0 ≤ eval 0 cs
      · rw [Rat.abs_of_nonneg hh]; grind
      · rw [Rat.abs_of_nonpos (by grind)]; grind
    obtain ⟨η,hn,le,lt⟩ := intersect hd ((Rat.lt_div_iff bounds.1).mpr (by grind : 0*b < ε))
    refine ⟨η,hn,?_⟩
    intro h hl hu
    specialize f h (by grind) (by grind)
    have := small_product ε b h (eval h cs) bounds.1 (by grind) (by grind) (by grind) (by grind)
    rw [eval,eval]
    grind

theorem derivative (p : Poly) (x : Rat) :
    HasDerivative (fun t => eval t p) x (eval x (diff p)) := by
  intro ε he
  obtain ⟨δ,hd,f⟩ := continuous_zero (quotient x p) ε he
  refine ⟨δ,hd,?_⟩
  intro h hn hl hu
  dsimp only
  rw [difference,Rat.mul_comm h,Rat.mul_div_cancel hn,← slope]
  exact f h hl hu

theorem derivative_iff (p : Poly) (x d : Rat) :
    HasDerivative (fun t => eval t p) x d ↔ eval x (diff p) = d :=
  ⟨unique (derivative p x), fun h => h ▸ derivative p x⟩

/-- The order-n derivative is formed by iterating the analytic operation. -/
noncomputable def derive (f : Rat → Rat) (x : Rat) : Rat := by
  classical
  exact if h : ∃ d, HasDerivative f x d then Classical.choose h else 0

noncomputable def nth (f : Rat → Rat) : Nat → Rat → Rat
  | 0 => f
  | k+1 => nth (derive f) k

def differentiate (p : Poly) : Nat → Poly
  | 0 => p
  | k+1 => differentiate (diff p) k

theorem iterate (p : Poly) (n : Nat) :
    nth (fun t => eval t p) n = fun t => eval t (differentiate p n) := by
  have step (p : Poly) : derive (fun t => eval t p) = fun t => eval t (diff p) := by
    funext x
    have ex : ∃ d, HasDerivative (fun t => eval t p) x d := ⟨_, derivative p x⟩
    rw [derive,dite_eq_left ex]
    exact unique (Classical.choose_spec ex) (derivative p x)
  induction n generalizing p with
  | zero => rfl
  | succ k ih => rw [nth,step,ih,differentiate]

/-- The first nonzero term determines the sign on either side. Each
    removed factor reverses the sign only on the left. -/
def lead (left : Bool) : Poly → Rat
  | [] => 0
  | c :: cs => if c = 0 then if left then -lead left cs else lead left cs else c

def SameSign (a b : Rat) : Prop := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

private theorem signs {a b h : Rat} (hp : 0 < h) (hs : SameSign a b) :
    SameSign (h*a) b ∧ SameSign (-h*a) (-b) := by
  have t := Rat.mul_lt_mul_left (a := 0) (b := a) hp
  have u := Rat.mul_lt_mul_left (a := a) (b := 0) hp
  rw [Rat.mul_zero] at t u
  unfold SameSign at *
  grind

theorem signs_near (p : Poly) :
    ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, 0 < h → h < δ →
      SameSign (eval h p) (lead false p) ∧ SameSign (eval (-h) p) (lead true p) := by
  induction p with
  | nil => exact ⟨1,by decide,fun h _ _ => by simp [eval,lead,SameSign]⟩
  | cons c cs ih =>
    by_cases hc : c = 0
    · obtain ⟨δ,hd,f⟩ := ih
      refine ⟨δ,hd,?_⟩
      intro h hp hl
      obtain ⟨r,l⟩ := f h hp hl
      simp only [hc,eval,lead,↓reduceIte,Rat.zero_add,Bool.false_eq_true]
      exact ⟨(signs hp r).1,(signs hp l).2⟩
    obtain ⟨δ,hd,f⟩ := continuous_zero (c :: cs) c.abs (Rat.abs_pos_iff.mpr hc)
    refine ⟨δ,hd,?_⟩
    intro h hp hl
    have r := f h (by grind) hl
    have l := f (-h) (by grind) (by grind)
    simp only [lead,hc,↓reduceIte,SameSign]
    have hz : eval 0 (c :: cs) = c := by rw [eval,Rat.zero_mul,Rat.add_zero]
    rw [hz] at r l
    by_cases hh : 0 ≤ c
    · rw [Rat.abs_of_nonneg hh] at r l; grind
    · rw [Rat.abs_of_nonpos (by grind)] at r l; grind

/-- Strict comparison with all distinct points of a two-sided neighborhood.
    A minimum has both nearby values above the value at the center. -/
def StrictLocal (minimum : Bool) (f : Rat → Rat) (x : Rat) : Prop :=
  ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, 0 < h → h < δ →
    if minimum then f x < f (x+h) ∧ f x < f (x-h)
    else f (x+h) < f x ∧ f (x-h) < f x

def turns (minimum : Bool) (p : Poly) (x : Rat) : Bool :=
  let q := quotient x p
  if minimum then 0 < lead false q && lead true q < 0
  else lead false q < 0 && 0 < lead true q

theorem turns_iff (minimum : Bool) (p : Poly) (x : Rat) :
    turns minimum p x ↔ StrictLocal minimum (fun t => eval t p) x := by
  obtain ⟨δ,hd,f⟩ := signs_near (quotient x p)
  have both (h : Rat) (hp : 0 < h) (hl : h < δ) :
      turns minimum p x ↔
        if minimum then eval x p < eval (x+h) p ∧ eval x p < eval (x-h) p
        else eval (x+h) p < eval x p ∧ eval (x-h) p < eval x p := by
    obtain ⟨r,l⟩ := f h hp hl
    have a := (signs hp r).1
    have b := (signs hp l).2
    rw [← difference] at a
    rw [← difference,← Rat.sub_eq_add_neg] at b
    unfold SameSign at a b
    cases minimum <;> simp only [turns,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,
      decide_eq_true_eq] <;> grind
  constructor
  · exact fun ht => ⟨δ,hd,fun h hp hl => (both h hp hl).mp ht⟩
  · rintro ⟨η,hn,g⟩
    obtain ⟨h,hp,hl,hr⟩ := intersect hd hn
    exact (both h hp hl).mpr (g h hp hr)

theorem fermat {minimum : Bool} {p : Poly} {x : Rat}
    (h : StrictLocal minimum (fun t => eval t p) x) :
    HasDerivative (fun t => eval t p) x 0 := by
  rw [derivative_iff, ← slope]
  rw [← turns_iff, turns] at h
  cases hx : quotient x p with
  | nil => rfl
  | cons c cs =>
    rw [eval,Rat.zero_mul,Rat.add_zero]
    rw [hx] at h
    apply Classical.byContradiction
    intro hn
    cases minimum <;> simp [lead,hn] at h <;> grind

private theorem weighted_zero (p : Poly) (k x : Rat) (hk : 0 < k)
    (h : PolynomialRoot.allZero (weighted k p)) : eval x p = 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons c cs ih =>
    simp only [weighted, PolynomialRoot.allZero,List.all_cons,Bool.and_eq_true,beq_iff_eq,
      Rat.mul_eq_zero, Rat.ne_of_gt hk, false_or] at h
    rw [eval,ih (k+1) (by grind) h.2, h.1,Rat.mul_zero,Rat.zero_add]

def Nonconstant (f : Rat → Rat) : Prop := ∃ y, f y ≠ f 0

theorem nonconstant_iff (p : Poly) :
    Nonconstant (fun t => eval t p) ↔ PolynomialRoot.allZero (diff p) = false := by
  constructor
  · rintro ⟨y,h⟩
    cases hz : PolynomialRoot.allZero (diff p) with
    | false => rfl
    | true =>
      apply False.elim
      apply h
      dsimp only
      cases p with
      | nil => rfl
      | cons c cs =>
        change PolynomialRoot.allZero (weighted 1 cs) = true at hz
        rw [eval,eval,weighted_zero cs 1 y (by decide) hz,Rat.mul_zero,Rat.zero_mul]
  · intro hn
    apply Classical.byContradiction
    intro h
    have he (y : Rat) : eval y p = eval 0 p := by
      exact Classical.byContradiction fun hy => h ⟨y,hy⟩
    have flat (x : Rat) : HasDerivative (fun t => eval t p) x 0 := by
      intro ε hp
      refine ⟨1,by decide,?_⟩
      intro t _ _ _
      dsimp only
      rw [he (x+t),he x,Rat.sub_self,Rat.div_def,Rat.zero_mul]
      grind
    have hz : PolynomialRoot.allZero (diff p) := by
      apply (PolynomialRoot.infinite_iff false (diff p)).mpr
      intro xs
      obtain ⟨x,hx,hd,_⟩ := (PolynomialRoot.infinite_iff false []).mp rfl xs
      exact ⟨x,hx,hd,(derivative_iff p x 0).mp (flat x)⟩
    grind

/-- The order of the finite list follows the rational root theorem.
    A constant has infinitely many stationary points and yields no list. -/
noncomputable def stationary (p : Poly) : List Rat := by
  classical
  exact if Nonconstant (fun t => eval t p) then
    (PolynomialRoot.candidates false (PolynomialRoot.clearDen (diff p))).filter
      fun x => decide (HasDerivative (fun t => eval t p) x 0)
  else []

def critical (p : Poly) := PolynomialRoot.compute .rational (diff p)

theorem stationary_eq (p : Poly) : stationary p = critical p := by
  classical
  have check (x : Rat) :
      decide (HasDerivative (fun t => eval t p) x 0) = (eval x (diff p) == 0) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq,derivative_iff]
  rw [critical,← PolynomialRoot.computed]
  unfold stationary
  have neq : (PolynomialRoot.Kind.rational == PolynomialRoot.Kind.integral) = false := rfl
  cases h : PolynomialRoot.allZero (diff p) <;>
    simp [nonconstant_iff,check,PolynomialRoot.interpret,PolynomialRoot.roots,
      PolynomialRoot.inDomain,h,neq]

theorem stationary_iff (p : Poly) (x : Rat) :
    x ∈ critical p ↔ Nonconstant (fun t => eval t p) ∧ HasDerivative (fun t => eval t p) x 0 := by
  rw [critical,← PolynomialRoot.computed]
  simp [PolynomialRoot.interpret,PolynomialRoot.roots_iff,PolynomialRoot.inDomain,
    nonconstant_iff,derivative_iff]

def extrema (minimum : Bool) (p : Poly) := (critical p).filter (turns minimum p)

/-- Complete over all rationals, even when several derivatives vanish. -/
theorem extrema_iff (minimum : Bool) (p : Poly) (x : Rat) :
    x ∈ extrema minimum p ↔ StrictLocal minimum (fun t => eval t p) x := by
  rw [extrema,List.mem_filter,stationary_iff,turns_iff]
  refine ⟨And.right,fun h => ⟨⟨?_,fermat h⟩,h⟩⟩
  obtain ⟨δ,hd,f⟩ := h
  obtain ⟨t,hp,ht,_⟩ := intersect hd hd
  specialize f t hp ht
  by_cases hn : eval x p = eval 0 p
  · refine ⟨x+t,?_⟩
    cases minimum <;> simp only [Bool.false_eq_true,↓reduceIte] at f <;> grind
  · exact ⟨x, hn⟩

inductive Query where
  | differentiate (order : Nat) (x : Option Rat)
  | tangent (x y : Option Rat)
  | stationary
  | extrema (minimum values : Bool)

noncomputable def Query.read (p : Poly) : Query → List (Option Rat)
  | .differentiate n x => [x.map (nth (fun t => eval t p) n)]
  | .tangent x y => [do
      let a ← x
      return eval a p + derive (fun t => eval t p) a * ((← y)-a)]
  | .stationary => (Derivative.stationary p).map some
  | .extrema m values => by
    classical
    exact ((Derivative.stationary p).filter (fun x =>
      decide (StrictLocal m (fun t => eval t p) x))).map fun x =>
        some (if values then eval x p else x)

def Query.run (p : Poly) : Query → List (Option Rat)
  | .differentiate n x => [x.map fun a => eval a (Derivative.differentiate p n)]
  | .tangent x y => [do
      let a ← x
      return eval a p + eval a (diff p) * ((← y)-a)]
  | .stationary => (critical p).map some
  | .extrema m values =>
    (Derivative.extrema m p).map fun x => some (if values then eval x p else x)

theorem Query.correct (p : Poly) (q : Query) : q.read p = q.run p := by
  classical
  have check (m : Bool) (x : Rat) :
      decide (StrictLocal m (fun t => eval t p) x) = turns m p x := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,turns_iff]
  have first : derive (fun t => eval t p) = fun t => eval t (diff p) := iterate p 1
  cases q <;> simp only [read,run,iterate,first,stationary_eq,check,Derivative.extrema]

abbrev Column := List (Option Rat)

noncomputable def reading (cs : Column) (qs : List Query) :=
  match cs.mapM id with
  | some p => qs.flatMap (Query.read p)
  | none => []

def solve (cs : Column) (qs : List Query) :=
  match cs.mapM id with
  | some p => qs.flatMap (Query.run p)
  | none => []

theorem exact (cs : Column) (qs : List Query) : reading cs qs = solve cs qs := by
  have h (p : Poly) : Query.read p = Query.run p := funext (Query.correct p)
  simp only [reading, solve, h]

end Problema.Derivative

namespace Problema.Standard.Derivatives

structure Input where
  coefficients : Derivative.Column
  queries : List Derivative.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Derivative.reading i.coefficients i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Derivative.solve i.coefficients i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Derivative.exact i.coefficients i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Derivatives
