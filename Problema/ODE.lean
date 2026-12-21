import Problema.Standard
import Problema.Derivative
import Problema.Integral

namespace Problema.ODE

open Integral (poly primitive)
open Derivative (derive nth)

/-- A pin prescribes the current derivative at one point. Two endpoint
    values instead consume two orders and leave the intervening slope free. -/
inductive Condition where
  | pin (a u : Rat)
  | ends (a u b v : Rat) (distinct : b ≠ a)

/-- Read from the unknown function upwards. At the top the derivative
    must equal the forcing function on the entire rational line. -/
def Meets (forcing : Rat → Rat) : List Condition → (Rat → Rat) → Prop
  | [], f => f = forcing
  | .pin a u :: ks, f => f a = u ∧ Meets forcing ks (derive f)
  | .ends a u b v _ :: ks, f =>
    f a = u ∧ f b = v ∧ Meets forcing ks (derive (derive f))

def Solves (p : List Rat) (ks : List Condition) (f : Rat → Rat) : Prop :=
  (∃ q, f = poly q) ∧ Meets (poly p) ks f

def order : List Condition → Nat
  | [] => 0
  | .pin .. :: ks => order ks + 1
  | .ends .. :: ks => order ks + 2

theorem equation {p ks f} (h : Solves p ks f) : nth f (order ks) = poly p := by
  have hm := h.2
  clear h
  induction ks generalizing f with
  | nil => exact hm
  | cons k ks ih =>
    cases k with
    | pin => exact ih hm.2
    | ends => exact ih hm.2.2

private theorem horner (p : List Rat) : poly p = fun x => PolynomialRoot.eval x p := by
  induction p with
  | nil => rfl
  | cons c cs ih => funext x; rw [poly,ih,PolynomialRoot.eval]

theorem derivative (p : List Rat) : derive (poly p) = poly (Derivative.diff p) := by
  rw [horner,horner (Derivative.diff p)]
  exact Derivative.iterate p 1

theorem slope (p : List Rat) :
    derive (poly p) = fun x => Integral.slope p x x := by
  rw [derivative]
  induction p with
  | nil => rfl
  | cons c cs ih =>
    funext x
    rw [Integral.slope,← congrFun ih x,horner,horner cs,horner (Derivative.diff cs)]
    exact Derivative.product_step c x cs

theorem primitive_derivative (p : List Rat) (c : Rat) :
    derive (poly (primitive p c)) = poly p := by
  rw [slope]
  exact funext (Integral.power_rule p c)

/-- Recover increments from the analytic derivative using tagged sums.
    Restricting to polynomials matters over the incomplete rational line. -/
theorem increment (p : List Rat) (a b : Rat) :
    Integral.HasIntegral (derive (poly p)) a b (poly p b - poly p a) := by
  rw [slope]
  unfold Integral.HasIntegral
  split
  · exact Integral.fundamental p (by assumption)
  · rw [Rat.neg_sub]
    exact Integral.fundamental p (by grind)

theorem parallel {p q : List Rat} (h : derive (poly p) = derive (poly q)) (a x : Rat) :
    poly p x - poly p a = poly q x - poly q a := by
  have hp := increment p a x
  rw [h] at hp
  exact Integral.unique hp (increment q a x)

/-- Add c + m t to the two lowest coefficients. -/
def affine (c m : Rat) : List Rat → List Rat
  | [] => [c,m]
  | [u] => [u+c,m]
  | u :: v :: qs => (u+c) :: (v+m) :: qs

theorem affine_eval (c m : Rat) (p : List Rat) (x : Rat) :
    poly (affine c m p) x = poly p x + c + m*x := by
  match p with
  | [] | [_] | _ :: _ :: _ => simp only [affine,poly]; grind

theorem affine_derivative (c m : Rat) (p : List Rat) :
    derive (poly (affine c m p)) = fun x => derive (poly p) x + m := by
  rw [slope,slope p]
  funext x
  match p with
  | [] | [_] | _ :: _ :: _ => simp only [affine,Integral.slope,poly]; grind

theorem affine_second (c m : Rat) (p : List Rat) :
    derive (derive (poly (affine c m p))) = derive (derive (poly p)) := by
  have h : (fun x => derive (poly p) x + m) = poly (affine m 0 (Derivative.diff p)) := by
    funext x
    rw [derivative,affine_eval,Rat.zero_mul,Rat.add_zero]
  rw [affine_derivative,h,affine_derivative,derivative p]
  simp only [Rat.add_zero]

theorem two_point_unique {p q : List Rat} {a b : Rat} (ne : b ≠ a)
    (ha : poly p a = poly q a) (hb : poly p b = poly q b)
    (h : derive (derive (poly p)) = derive (derive (poly q))) : poly p = poly q := by
  rw [derivative p,derivative q] at h
  let m := poly (Derivative.diff p) a - poly (Derivative.diff q) a
  have hd : derive (poly p) = derive (poly (affine 0 m q)) := by
    rw [affine_derivative,derivative p,derivative q]
    funext x
    have := parallel h a x
    unfold m
    grind
  have linear (x : Rat) : poly p x - poly q x = m * (x-a) := by
    have h' := parallel hd a x
    rw [affine_eval,affine_eval] at h'
    grind
  have hz : m = 0 := by
    have := (Rat.mul_eq_zero.mp (show m * (b-a) = 0 by rw [← linear,hb,Rat.sub_self]))
    grind
  funext x
  have := linear x
  grind

/-- Integrate down from the forcing polynomial. The two-point correction
    interpolates the residuals left at the endpoints by a double primitive. -/
def lift (p : List Rat) : Condition → List Rat
  | .pin a u =>
    let w := primitive p 0
    affine (u - poly w a) 0 w
  | .ends a u b v _ =>
    let w := primitive (primitive p 0) 0
    let m := (v - poly w b - (u - poly w a)) / (b-a)
    affine (u - poly w a - m*a) m w

def build (p : List Rat) : List Condition → List Rat
  | [] => p
  | k :: ks => lift (build p ks) k

theorem exists_solution (p : List Rat) (ks : List Condition) :
    Solves p ks (poly (build p ks)) := by
  refine ⟨⟨_,rfl⟩,?_⟩
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | pin a u =>
      rw [Meets,build,lift,affine_eval,affine_derivative,primitive_derivative]
      simp only [Rat.add_zero]
      exact ⟨by grind,ih⟩
    | ends a u b v ne =>
      let w := primitive (primitive (build p ks) 0) 0
      have := Rat.div_mul_cancel (a := v - poly w b - (u - poly w a)) (b := b-a) (by grind)
      rw [Meets,build,lift,affine_eval,affine_eval,affine_second,
        primitive_derivative,primitive_derivative]
      exact ⟨by grind,by unfold w at this; grind,ih⟩

theorem unique_solution {p ks f} (h : Solves p ks f) : f = poly (build p ks) := by
  obtain ⟨⟨q,rfl⟩,h⟩ := h
  induction ks generalizing q with
  | nil => exact h
  | cons k ks ih =>
    have hw := (exists_solution p (k :: ks)).2
    cases k with
    | pin a u =>
      rw [Meets,derivative] at h hw
      have hd : derive (poly q) = derive (poly (build p (.pin a u :: ks))) := by
        rw [derivative,derivative,ih _ h.2,ih _ hw.2]
      funext x
      have := parallel hd a x
      grind
    | ends a u b v ne =>
      rw [Meets,derivative,derivative] at h hw
      apply two_point_unique ne (h.1.trans hw.1.symm) (h.2.1.trans hw.2.1.symm)
      rw [derivative,derivative,derivative,derivative,ih _ h.2.2,ih _ hw.2.2]

theorem solves_iff (p ks f) : Solves p ks f ↔ f = poly (build p ks) :=
  ⟨unique_solution, fun h => h.symm ▸ exists_solution p ks⟩

theorem unique {p ks f g} (hf : Solves p ks f) (hg : Solves p ks g) : f = g :=
  (unique_solution hf).trans (unique_solution hg).symm

/-- Choose by the differential equation and side conditions alone. -/
noncomputable def solution (p : List Rat) (ks : List Condition) : Rat → Rat := by
  classical
  exact if h : ∃ f, Solves p ks f then h.choose else fun _ => 0

theorem solution_eq (p : List Rat) (ks : List Condition) :
    solution p ks = poly (build p ks) := by
  unfold solution
  split
  · rename_i h
    exact unique_solution h.choose_spec
  · rename_i h
    exact (h ⟨_,exists_solution p ks⟩).elim

inductive Query where
  | jet (order : Nat) (x : Option Rat)
  | integral (a b : Option Rat)

noncomputable def Query.read (f : Rat → Rat) : Query → Option Rat
  | .jet n x => x.map (nth f n)
  | .integral a b => do Integral.integral f (← a) (← b)

def Query.run (p : List Rat) : Query → Option Rat
  | .jet n x => x.map (poly (Derivative.differentiate p n))
  | .integral a b => do return Integral.evaluate p (← a) (← b)

theorem Query.correct (p : List Rat) (q : Query) :
    q.read (poly p) = q.run p := by
  cases q with
  | jet n x =>
    rw [read,run,horner p,Derivative.iterate,horner]
  | integral a b =>
    cases a <;> cases b <;> simp [read,run,Integral.integral_eq]

def pin (a u : Option Rat) : Option Condition := do return .pin (← a) (← u)

def ends (a u b v : Option Rat) : Option Condition := do
  let a ← a
  let b ← b
  if ne : b ≠ a then return .ends a (← u) b (← v) ne else none

abbrev Column := List (Option Rat)
abbrev Data := List (Option Condition)

noncomputable def reading (cs : Column) (ks : Data) (qs : List Query) :=
  match cs.mapM id, ks.mapM id with
  | some p, some bs => qs.map (Query.read (solution p bs))
  | _, _ => []

def solve (cs : Column) (ks : Data) (qs : List Query) :=
  match cs.mapM id, ks.mapM id with
  | some p, some bs => qs.map (Query.run (build p bs))
  | _, _ => []

theorem exact (cs : Column) (ks : Data) (qs : List Query) : reading cs ks qs = solve cs ks qs := by
  have h (p : List Rat) : Query.read (poly p) = Query.run p := funext (Query.correct p)
  simp only [reading,solve,solution_eq,h]

end Problema.ODE

namespace Problema.Standard.ODEs

structure Input where
  forcing : ODE.Column
  conditions : ODE.Data
  queries : List ODE.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (ODE.reading i.forcing i.conditions i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (ODE.solve i.forcing i.conditions i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (ODE.exact i.forcing i.conditions i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.ODEs
