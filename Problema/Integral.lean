import Problema.Standard

namespace Problema.Integral

/-- All tagged sums over finite partitions with subinterval widths at most d.
    Indices are the endpoints and the actual sum, all rational. -/
inductive Tagged (f : Rat → Rat) (d : Rat) : Rat → Rat → Rat → Prop
  | nil (x) : Tagged f d x x 0
  | cons {x t y z s} : x ≤ t → t ≤ y → y-x ≤ d →
      Tagged f d y z s → Tagged f d x z ((y-x) * f t + s)

/-- Convergence as the mesh tends to zero, uniformly in the choice of tags. -/
def Converges (f : Rat → Rat) (a b v : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ d : Rat, 0 < d ∧
    ∀ h s, h ≤ d → Tagged f h a b s → (s-v).abs < ε

def HasIntegral (f : Rat → Rat) (a b v : Rat) : Prop :=
  if a ≤ b then Converges f a b v else Converges f b a (-v)

noncomputable def integral (f : Rat → Rat) (a b : Rat) : Option Rat :=
  open Classical in
  if h : ∃ v, HasIntegral f a b v then some h.choose else none

private theorem abs_add (x y : Rat) : (x+y).abs ≤ x.abs + y.abs := by
  simp only [Rat.abs]
  grind

private theorem abs_mul (x y : Rat) : (x*y).abs = x.abs * y.abs := by
  rcases (show 0 ≤ x ∨ x ≤ 0 from Rat.le_total) with hx | hx <;>
    rcases (show 0 ≤ y ∨ y ≤ 0 from Rat.le_total) with hy | hy
  · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy, Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
  · have := Rat.mul_le_mul_of_nonneg_left hy hx
    rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonpos hy, Rat.abs_of_nonpos (by grind)]
    grind
  · have := Rat.mul_le_mul_of_nonneg_right hx hy
    rw [Rat.abs_of_nonpos hx, Rat.abs_of_nonneg hy, Rat.abs_of_nonpos (by grind)]
    grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)
    rw [Rat.abs_of_nonpos hx, Rat.abs_of_nonpos hy, Rat.abs_of_nonneg (by grind)]
    grind

theorem Tagged.ordered {f d a b s} (h : Tagged f d a b s) : a ≤ b := by
  induction h with
  | nil => exact Rat.le_refl
  | cons => grind

/-- Every positive mesh bound admits an actual partition. -/
theorem partition (f : Rat → Rat) {a b d : Rat} (hab : a ≤ b) (hd : 0 < d) :
    ∃ s, Tagged f d a b s := by
  have aux (n : Nat) (x : Rat) (hx : x ≤ b) (hn : b-x ≤ n*d) : ∃ s, Tagged f d x b s := by
    induction n generalizing x with
    | zero =>
      simp only [Rat.natCast_ofNat, Rat.zero_mul] at hn
      have : x = b := by grind
      subst x
      exact ⟨_, .nil b⟩
    | succ n ih =>
      by_cases last : b-x ≤ d
      · exact ⟨_, .cons Rat.le_refl hx last (.nil b)⟩
      rw [Rat.natCast_add,Rat.natCast_ofNat] at hn
      obtain ⟨_, hs⟩ := ih (x+d) (by grind) (by grind)
      exact ⟨_, .cons Rat.le_refl (by grind) (by grind) hs⟩
  let q := (b-a) / d
  have hu : q < (q.floor.toNat + 1 : Nat) := by
    rw [← Rat.intCast_natCast, ← Rat.floor_lt_iff]
    omega
  have bound := Rat.mul_lt_mul_of_pos_right hu hd
  unfold q at bound
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)] at bound
  exact aux _ a hab (Rat.le_of_lt bound)

theorem unique {f : Rat → Rat} {a b x y : Rat} (hx : HasIntegral f a b x)
    (hy : HasIntegral f a b y) : x = y := by
  have aux {a b x y} (hab : a ≤ b) (hx : Converges f a b x) (hy : Converges f a b y) :
      x = y := by
    apply Classical.byContradiction
    intro ne
    have pos := Rat.abs_pos_iff.mpr (show x-y ≠ 0 by grind)
    let e := (x-y).abs / 2
    have twice : e * 2 = (x-y).abs := Rat.div_mul_cancel (by decide)
    have he : 0 < e := by grind
    obtain ⟨u, hu, ux⟩ := hx e he
    obtain ⟨v, hv, vy⟩ := hy e he
    obtain ⟨s, hs⟩ := partition f hab (show 0 < min u v by grind)
    have lx := ux _ _ (by grind) hs
    have ly := vy _ _ (by grind) hs
    rw [Rat.abs_sub_comm] at lx
    have tri := abs_add (x-s) (s-y)
    rw [show x-s + (s-y) = x-y by grind] at tri
    grind
  unfold HasIntegral at hx hy
  split at hx <;> rename_i h
  · exact aux h hx (by rwa [ite_eq_left h] at hy)
  · rw [ite_eq_right h] at hy
    have := aux (by grind) hx hy
    grind

/-- Ordinary power coefficients, constant term first. -/
def poly : List Rat → Rat → Rat
  | [], _ => 0
  | c :: cs, x => c + x * poly cs x

private def divide (n : Nat) : List Rat → List Rat
  | [] => []
  | c :: cs => (c / ((n : Rat)+1)) :: divide (n+1) cs

def primitive (cs : List Rat) (C : Rat) := C :: divide 0 cs

/-- A polynomial expression for the secant slope, defined even on the diagonal. -/
def slope : List Rat → Rat → Rat → Rat
  | [], _, _ => 0
  | _ :: cs, x, y => poly cs x + y * slope cs x y

theorem secant (cs : List Rat) (x y : Rat) :
    poly cs y - poly cs x = (y-x) * slope cs x y := by
  induction cs with
  | nil => simp [poly,slope,Rat.sub_self]
  | cons c cs ih => rw [poly,poly,slope]; grind

theorem power_rule (cs : List Rat) (C x : Rat) :
    slope (primitive cs C) x x = poly cs x := by
  have aux (n : Nat) : ((n : Rat)+1) * poly (divide n cs) x +
      x * slope (divide n cs) x x = poly cs x := by
    induction cs generalizing n with
    | nil => simp [divide,poly,slope,Rat.add_zero]
    | cons c cs ih =>
      have nz : (n : Rat)+1 ≠ 0 := by
        have := Rat.natCast_nonneg (a := n)
        grind
      have step := ih (n+1)
      rw [Rat.natCast_add,Rat.natCast_ofNat] at step
      have := Rat.div_mul_cancel (a := c) nz
      rw [divide,poly,slope,poly]
      grind
  simpa [primitive,slope,Rat.zero_add,Rat.one_mul] using aux 0

/-- On a bounded square, control values on the diagonal and variation from
    the diagonal. The same induction works for both poly and slope. -/
private def Regular (M : Rat) (g : Rat → Rat → Rat) : Prop :=
  ∃ A B : Rat, ∀ {x y t d : Rat}, x.abs ≤ M → y.abs ≤ M → t.abs ≤ M →
    (x-t).abs ≤ d → (y-t).abs ≤ d →
    (g t t).abs ≤ A ∧ (g x y - g t t).abs ≤ B*d

private theorem constant (M c : Rat) : Regular M (fun _ _ => c) :=
  ⟨c.abs,0,fun _ _ _ _ _ => by simp [Rat.sub_self]⟩

private theorem Regular.add {M f g} (hf : Regular M f) (hg : Regular M g) :
    Regular M (fun x y => f x y + g x y) := by
  obtain ⟨A,B,F⟩ := hf
  obtain ⟨C,D,G⟩ := hg
  refine ⟨A+C,B+D,?_⟩
  intro x y t d hx hy ht dx dy
  obtain ⟨fa,fb⟩ := F hx hy ht dx dy
  obtain ⟨gc,gd⟩ := G hx hy ht dx dy
  constructor
  · have := abs_add (f t t) (g t t)
    grind
  · rw [show f x y + g x y - (f t t + g t t) = (f x y - f t t) + (g x y - g t t) by grind]
    have := abs_add (f x y - f t t) (g x y - g t t)
    grind

private theorem mul_bound {x y a b : Rat} (hx : x.abs ≤ a) (hy : y.abs ≤ b) :
    (x*y).abs ≤ a*b := by
  rw [abs_mul]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx Rat.abs_nonneg)
    (Rat.mul_le_mul_of_nonneg_left hy (Rat.le_trans Rat.abs_nonneg hx))

private theorem Regular.axis {M f} (hf : Regular M f) (left : Bool) :
    Regular M (fun x y => (if left then x else y) * f x y) := by
  obtain ⟨A,B,F⟩ := hf
  refine ⟨M*A,M*B+A,?_⟩
  intro x y t d hx hy ht dx dy
  obtain ⟨fa,fb⟩ := F hx hy ht dx dy
  let z := if left then x else y
  have hz : z.abs ≤ M := by unfold z; split <;> assumption
  have dz : (z-t).abs ≤ d := by unfold z; split <;> assumption
  simp only [ite_self]
  refine ⟨mul_bound ht fa,?_⟩
  rw [show z * f x y - t * f t t = z * (f x y - f t t) + (z-t) * f t t by grind]
  have h₁ := mul_bound hz fb
  have h₂ := mul_bound dz fa
  have := abs_add (z * (f x y - f t t)) ((z-t) * f t t)
  grind

private theorem regular (cs : List Rat) (M : Rat) :
    Regular M (fun x _ => poly cs x) ∧ Regular M (slope cs) := by
  induction cs with
  | nil => exact ⟨constant M 0,constant M 0⟩
  | cons c cs ih =>
    exact ⟨(constant M c).add (ih.1.axis true), ih.1.add (ih.2.axis false)⟩

private theorem small {ε : Rat} (h : 0 < ε) (K : Rat) :
    ∃ d : Rat, 0 < d ∧ K*d < ε := by
  have hn := Rat.abs_nonneg (x := K)
  have hk : 0 < K.abs + 1 := by grind
  let d := ε / (K.abs + 1)
  have hd : 0 < d := by
    unfold d
    rw [Rat.div_def]
    exact Rat.mul_pos h (Rat.inv_pos.mpr hk)
  refine ⟨d,hd,?_⟩
  have he : d * (K.abs+1) = ε := Rat.div_mul_cancel (Rat.ne_of_gt hk)
  have := Rat.mul_lt_mul_of_pos_right (show K < K.abs + 1 by unfold Rat.abs; grind) hd
  grind

/-- Two-sided derivative in the rational metric. -/
def HasDerivative (F : Rat → Rat) (x v : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ d : Rat, 0 < d ∧ ∀ y, y ≠ x → (y-x).abs ≤ d →
    ((F y - F x)/(y-x) - v).abs < ε

private theorem smaller {a b c : Rat} (h : a ≤ b) (h' : b < c) : a < c := by grind

theorem antiderivative (cs : List Rat) (C x : Rat) :
    HasDerivative (poly (primitive cs C)) x (poly cs x) := by
  intro ε he
  obtain ⟨_,K,H⟩ := (regular (primitive cs C) (x.abs+1)).2
  obtain ⟨d,hd,bound⟩ := small he K
  have hmin : min d 1 ≤ d ∧ min d 1 ≤ 1 := by rw [Rat.min_def]; split <;> grind
  refine ⟨min d 1,by rw [Rat.min_def]; split <;> grind,?_⟩
  intro y ne hy
  rw [secant, Rat.mul_comm, Rat.mul_div_cancel (show y-x ≠ 0 by grind), ← power_rule cs C x]
  have hx : x.abs ≤ x.abs+1 := by grind
  have hy' : y.abs ≤ x.abs+1 := by
    have := abs_add x (y-x)
    rw [show x + (y-x) = y by grind] at this
    exact Rat.le_trans this (Rat.add_le_add_left.mpr (Rat.le_trans hy hmin.2))
  have hxx : (x-x).abs ≤ d := by rw [Rat.sub_self, Rat.abs_zero]; exact Rat.le_of_lt hd
  exact smaller (H hx hy' hx hxx (Rat.le_trans hy hmin.1)).2 bound

/-- The diagonal of the secant polynomial gives the integral by telescoping
    with error controlled uniformly on every tagged partition. -/
theorem fundamental (cs : List Rat) {a b : Rat} (hab : a ≤ b) :
    Converges (fun x => slope cs x x) a b (poly cs b - poly cs a) := by
  intro ε he
  let M := max a.abs b.abs
  have inside {x : Rat} (lo : a ≤ x) (hi : x ≤ b) : x.abs ≤ M := by
    unfold M Rat.abs
    grind
  obtain ⟨_,K,H⟩ := (regular cs M).2
  obtain ⟨d,hd,bound⟩ := small he ((b-a)*K)
  refine ⟨d,hd,?_⟩
  intro h s hh hs
  have aux {x z u} (p : Tagged (fun t => slope cs t t) h x z u)
      (lo : a ≤ x) (hi : z ≤ b) :
      (u - (poly cs z - poly cs x)).abs ≤ (z-x)*K*d := by
    induction p with
    | nil => simp [Rat.sub_self]
    | @cons x t y z v xt ty narrow tail ih =>
      have yz := tail.ordered
      have ih' := ih (by grind) hi
      have dx : (x-t).abs ≤ d := by rw [Rat.abs_of_nonpos (by grind)]; grind
      have dy : (y-t).abs ≤ d := by rw [Rat.abs_of_nonneg (by grind)]; grind
      have localError := (H (inside lo (by grind)) (inside (by grind) (by grind))
        (inside (by grind) (by grind)) dx dy).2
      rw [Rat.abs_sub_comm] at localError
      have step := mul_bound (show (y-x).abs ≤ y-x by
        rw [Rat.abs_of_nonneg (by grind)]; exact Rat.le_refl) localError
      have eq : (y-x)*slope cs t t + v - (poly cs z - poly cs x) =
          (y-x)*(slope cs t t - slope cs x y) + (v - (poly cs z - poly cs y)) := by
        have := secant cs x y
        grind
      rw [eq]
      apply Rat.le_trans (abs_add _ _)
      grind
  exact smaller (aux hs Rat.le_refl Rat.le_refl) bound

def evaluate (cs : List Rat) (a b : Rat) :=
  poly (primitive cs 0) b - poly (primitive cs 0) a

theorem integrates (cs : List Rat) (a b : Rat) :
    HasIntegral (poly cs) a b (evaluate cs a b) := by
  have eq : (fun x => slope (primitive cs 0) x x) = poly cs :=
    funext (power_rule cs 0)
  unfold HasIntegral
  split
  · rw [← eq]
    exact fundamental _ (by assumption)
  · rw [← eq, evaluate, Rat.neg_sub]
    exact fundamental _ (by grind)

theorem hasIntegral_iff (cs : List Rat) (a b v : Rat) :
    HasIntegral (poly cs) a b v ↔ v = evaluate cs a b :=
  ⟨fun h => unique h (integrates cs a b), fun h => h.symm ▸ integrates cs a b⟩

theorem orientation (cs : List Rat) (a b v : Rat) :
    HasIntegral (poly cs) b a (-v) ↔ HasIntegral (poly cs) a b v := by
  rw [hasIntegral_iff,hasIntegral_iff]
  unfold evaluate
  grind

theorem additive {cs : List Rat} {a b c u v : Rat}
    (left : HasIntegral (poly cs) a b u) (right : HasIntegral (poly cs) b c v) :
    HasIntegral (poly cs) a c (u+v) := by
  simp only [hasIntegral_iff,evaluate] at left right ⊢
  grind

theorem integral_eq (cs : List Rat) (a b : Rat) :
    integral (poly cs) a b = some (evaluate cs a b) := by
  have h := integrates cs a b
  unfold integral
  split
  · rename_i e
    exact congrArg some (unique e.choose_spec h)
  · rename_i ne
    exact (ne ⟨_,h⟩).elim

theorem anchored (cs : List Rat) (C x : Rat) :
    (integral (poly cs) 0 x).map (C + ·) = some (poly (primitive cs C) x) := by
  rw [integral_eq,Option.map_some]
  simp only [evaluate,primitive,poly]
  grind

inductive Query where
  | interval (a b : Option Rat) (cs : List (Option Rat))
  | anchored (C x : Option Rat) (cs : List (Option Rat))
  | add (p q : Query)
  | sub (p q : Query)

/-- Require every operand to be defined, even on a point interval. -/
noncomputable def specification : Query → Option Rat
  | .interval a b cs => do integral (poly (← cs.mapM id)) (← a) (← b)
  | .anchored C x cs => do
    let c ← C
    (integral (poly (← cs.mapM id)) 0 (← x)).map (c + ·)
  | .add p q => do return (← specification p) + (← specification q)
  | .sub p q => do return (← specification p) - (← specification q)

def compute : Query → Option Rat
  | .interval a b cs => do return evaluate (← cs.mapM id) (← a) (← b)
  | .anchored C x cs => do return poly (primitive (← cs.mapM id) (← C)) (← x)
  | .add p q => do return (← compute p) + (← compute q)
  | .sub p q => do return (← compute p) - (← compute q)

noncomputable def reading (qs : List Query) := qs.map specification
def solve (qs : List Query) := qs.map compute

theorem exact (qs : List Query) : reading qs = solve qs := by
  have eq : specification = compute := by
    funext q
    induction q with
    | add p q hp hq | sub p q hp hq => simp only [specification,compute,hp,hq]
    | interval a b cs =>
      cases h : cs.mapM id <;> cases a <;> cases b <;>
        simp [specification,compute,h,integral_eq]
    | anchored C x cs =>
      cases h : cs.mapM id <;> cases C <;> cases x <;>
        simp [specification,compute,h,anchored]
  rw [reading,eq,solve]

end Problema.Integral

namespace Problema.Standard.Integrals

structure Input where
  queries : List Integral.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Integral.reading i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Integral.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Integral.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Integrals
