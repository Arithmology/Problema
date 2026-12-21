import Problema.Standard
import Problema.Derivative
import Problema.Integral

namespace Problema.PDE

open PolynomialRoot (eval)
open Derivative (HasDerivative diff)

abbrev Poly := List Rat
abbrev Field := Rat → Rat → Rat

/-- Bivariate polynomial functions on the entire rational plane. -/
inductive Bivariate : Field → Prop where
  | const (c : Rat) : Bivariate (fun _ _ => c)
  | space : Bivariate (fun x _ => x)
  | time : Bivariate (fun _ t => t)
  | add {u v} : Bivariate u → Bivariate v → Bivariate (fun x t => u x t + v x t)
  | mul {u v} : Bivariate u → Bivariate v → Bivariate (fun x t => u x t * v x t)

structure Data where
  speed : Poly
  source : Poly
  start : Rat
  profile : Poly

/-- The trace and the transport equation are imposed at every rational point.
    Both partials are two-sided limits of difference quotients. -/
def Solves (d : Data) (u : Field) : Prop :=
  Bivariate u ∧ (∀ x, u x d.start = eval x d.profile) ∧
  ∀ x t, ∃ dx dt, HasDerivative (fun z => u z t) x dx ∧ HasDerivative (u x) t dt ∧
    dt + eval t d.speed * dx = eval t d.source

private theorem sum_poly (p q : Poly) :
    ∃ r : Poly, ∀ h, eval h r = eval h p + eval h q := by
  induction p generalizing q with
  | nil => exact ⟨q, fun h => by rw [eval, Rat.zero_add]⟩
  | cons a p ih =>
    cases q with
    | nil => exact ⟨a :: p, fun h => by simp [eval, Rat.add_zero]⟩
    | cons b q =>
      obtain ⟨r, hr⟩ := ih q
      exact ⟨(a+b) :: r, fun h => by rw [eval, hr, eval, eval]; grind⟩

private theorem scale_poly (a : Rat) (p : Poly) :
    ∃ r : Poly, ∀ h, eval h r = a * eval h p := by
  induction p with
  | nil => exact ⟨[], fun h => by rw [eval, Rat.mul_zero]⟩
  | cons b p ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨(a*b) :: r, fun h => by rw [eval, hr, eval]; grind⟩

private theorem product_poly (p q : Poly) :
    ∃ r : Poly, ∀ h, eval h r = eval h p * eval h q := by
  induction p with
  | nil => exact ⟨[], fun h => by rw [eval, Rat.zero_mul]⟩
  | cons a p ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := scale_poly a q
    obtain ⟨w, hw⟩ := sum_poly s (0 :: r)
    exact ⟨w, fun h => by rw [hw, hs, eval, hr, eval]; grind⟩

/-- Exact expansion with polynomial difference quotient. This extra property
    matters over ℚ, where derivative zero alone need not imply constancy. -/
def Expansion (f : Rat → Rat) (a d : Rat) : Prop :=
  ∃ p : Poly, (∀ h, f (a+h) = f a + h * eval h p) ∧ eval 0 p = d

namespace Expansion

variable {f g : Rat → Rat} {a s v : Rat}

theorem derivative (hf : Expansion f a s) : HasDerivative f a s := by
  obtain ⟨p, hp, rfl⟩ := hf
  intro ε he
  obtain ⟨δ, hd, hq⟩ := Derivative.continuous_zero p ε he
  refine ⟨δ, hd, ?_⟩
  intro h hn hl hu
  dsimp only
  rw [hp, show f a + h * eval h p - f a = h * eval h p by grind,
    Rat.mul_comm h, Rat.mul_div_cancel hn]
  exact hq h hl hu

theorem const (a c : Rat) : Expansion (fun _ => c) a 0 :=
  ⟨[], fun h => by rw [eval, Rat.mul_zero, Rat.add_zero], rfl⟩

theorem identity (a : Rat) : Expansion (fun y => y) a 1 :=
  ⟨[1], fun h => by simp [eval, Rat.add_zero, Rat.mul_one], by simp [eval, Rat.add_zero]⟩

theorem add (hf : Expansion f a s) (hg : Expansion g a v) :
    Expansion (fun z => f z + g z) a (s+v) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  obtain ⟨r, hr⟩ := sum_poly p q
  exact ⟨r, fun h => by dsimp only; rw [hp, hq, hr]; grind, hr 0⟩

theorem mul (hf : Expansion f a s) (hg : Expansion g a v) :
    Expansion (fun z => f z * g z) a (s*g a + f a*v) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  obtain ⟨r, hr⟩ := product_poly p (g a :: q)
  obtain ⟨w, hw⟩ := scale_poly (f a) q
  obtain ⟨b, hb⟩ := sum_poly r w
  refine ⟨b, fun h => ?_, ?_⟩
  · dsimp only
    rw [hp, hq, hb, hr, hw, eval]; grind
  · rw [hb, hr, hw, eval, Rat.zero_mul, Rat.add_zero]

theorem sub (hf : Expansion f a s) (hg : Expansion g a v) :
    Expansion (fun z => f z - g z) a (s-v) := by
  simpa only [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul, Rat.zero_mul, Rat.zero_add]
    using hf.add ((const a (-1)).mul hg)

theorem compose (hf : Expansion f a s) (p : Poly) :
    Expansion (fun z => eval (f z) p) a (s * eval (f a) (diff p)) := by
  induction p with
  | nil => simpa [eval, Derivative.diff, Derivative.weighted] using const a 0
  | cons c p ih =>
    rw [Derivative.product_step]
    have h := (const a c).add (hf.mul ih)
    rw [show 0 + (s * eval (f a) p + f a * (s * eval (f a) (diff p))) =
      s * (eval (f a) p + f a * eval (f a) (diff p)) by grind] at h
    exact h

theorem constant (hf : ∀ a, Expansion f a 0) (a b : Rat) : f a = f b := by
  obtain ⟨p, hp, _⟩ := hf 0
  have he : f = fun h => eval h (f 0 :: p) := by
    funext h
    simpa only [Rat.zero_add, eval] using hp h
  generalize f 0 :: p = q at he
  rw [he] at hf ⊢
  have hz : PolynomialRoot.allZero (diff q) := by
    apply (PolynomialRoot.infinite_iff false (diff q)).mpr
    intro xs
    obtain ⟨x,hx,hd,_⟩ := (PolynomialRoot.infinite_iff false []).mp rfl xs
    exact ⟨x,hx,hd,(Derivative.derivative_iff q x 0).mp (hf x).derivative⟩
  have h (x : Rat) : eval x q = eval 0 q := by
    exact Classical.byContradiction fun hn =>
      Bool.noConfusion (hz.symm.trans ((Derivative.nonconstant_iff q).mp ⟨x, hn⟩))
  exact (h a).trans (h b).symm

end Expansion

/-- The chain rule along polynomial paths, with an exact remainder. -/
def Gradient (u : Field) (x t dx dt : Rat) : Prop :=
  ∀ {X T : Rat → Rat} {a s v : Rat}, X a = x → T a = t →
    Expansion X a s → Expansion T a v →
    Expansion (fun z => u (X z) (T z)) a (s*dx + v*dt)

theorem Bivariate.gradient {u : Field} (hu : Bivariate u) (x t : Rat) :
    ∃ dx dt, Gradient u x t dx dt := by
  induction hu with
  | const c =>
    refine ⟨0,0,?_⟩
    intro X T a s v _ _ _ _
    rw [Rat.mul_zero, Rat.mul_zero, Rat.add_zero]
    exact Expansion.const a c
  | space =>
    refine ⟨1,0,?_⟩
    intro X T a s v _ _ hs _
    rw [Rat.mul_zero, Rat.mul_one, Rat.add_zero]
    exact hs
  | time =>
    refine ⟨0,1,?_⟩
    intro X T a s v _ _ _ hv
    rw [Rat.mul_zero, Rat.mul_one, Rat.zero_add]
    exact hv
  | add _ _ h₁ h₂ =>
    obtain ⟨p,q,h⟩ := h₁
    obtain ⟨r,w,k⟩ := h₂
    refine ⟨p+r,q+w,?_⟩
    intro X T a s v hx ht hs hv
    rw [show s*(p+r) + v*(q+w) = (s*p+v*q) + (s*r+v*w) by grind]
    exact (h hx ht hs hv).add (k hx ht hs hv)
  | @mul f g _ _ h₁ h₂ =>
    obtain ⟨p,q,h⟩ := h₁
    obtain ⟨r,w,k⟩ := h₂
    refine ⟨p*g x t + f x t*r,q*g x t + f x t*w,?_⟩
    intro X T a s v hx ht hs hv
    have hg := (h hx ht hs hv).mul (k hx ht hs hv)
    rw [hx, ht, show (s*p+v*q)*g x t + f x t*(s*r+v*w) =
      s*(p*g x t + f x t*r) + v*(q*g x t + f x t*w) by grind] at hg
    exact hg

theorem Gradient.partials {u : Field} {x t dx dt : Rat} (h : Gradient u x t dx dt) :
    HasDerivative (fun z => u z t) x dx ∧ HasDerivative (u x) t dt := by
  have hx := (h rfl rfl (Expansion.identity x) (Expansion.const x t)).derivative
  have ht := (h rfl rfl (Expansion.const t x) (Expansion.identity t)).derivative
  rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero] at hx
  rw [Rat.zero_mul, Rat.one_mul, Rat.zero_add] at ht
  exact ⟨hx,ht⟩

private theorem poly_eval (p : Poly) (x : Rat) : Integral.poly p x = eval x p := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [Integral.poly, ih, eval]

private theorem diff_eval (p : Poly) (x : Rat) :
    eval x (diff p) = Integral.slope p x x := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [Derivative.product_step, ih, Integral.slope, poly_eval]

private theorem sub_zero (y : Rat) : y - 0 = y := by grind

theorem Expansion.integrate {f : Rat → Rat} {a s : Rat} (hf : Expansion f a s)
    (p : Poly) (b : Rat) :
    Expansion (fun z => Integral.evaluate p b (f z)) a (s * eval (f a) p) := by
  have h := (hf.compose (Integral.primitive p 0)).sub
    (Expansion.const a (Integral.poly (Integral.primitive p 0) b))
  rw [diff_eval, Integral.power_rule, sub_zero] at h
  simp only [Integral.evaluate, poly_eval] at h ⊢
  exact h

theorem Bivariate.sub {u v : Field} (hu : Bivariate u) (hv : Bivariate v) :
    Bivariate (fun x t => u x t - v x t) := by
  simpa only [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]
    using hu.add ((Bivariate.const (-1)).mul hv)

theorem Bivariate.compose {u : Field} (hu : Bivariate u) (p : Poly) :
    Bivariate (fun x t => eval (u x t) p) := by
  induction p with
  | nil => exact .const 0
  | cons c p ih => exact .add (.const c) (hu.mul ih)

theorem Bivariate.integrate (p : Poly) (b : Rat) :
    Bivariate (fun _ t => Integral.evaluate p b t) := by
  simp only [Integral.evaluate, poly_eval]
  exact (Bivariate.time.compose _).sub (.const _)

/-- Backtrack the characteristic to the trace line and integrate the source. -/
def solution (d : Data) (x t : Rat) : Rat :=
  eval (x - Integral.evaluate d.speed d.start t) d.profile + Integral.evaluate d.source d.start t

def spatial (d : Data) (x t : Rat) : Rat :=
  eval (x - Integral.evaluate d.speed d.start t) (diff d.profile)

def temporal (d : Data) (x t : Rat) : Rat :=
  eval t d.source - eval t d.speed * spatial d x t

theorem solution_gradient (d : Data) (x t : Rat) :
    Gradient (solution d) x t (spatial d x t) (temporal d x t) := by
  intro X T a s v hx ht hs hv
  have h := ((hs.sub (hv.integrate d.speed d.start)).compose d.profile).add
    (hv.integrate d.source d.start)
  rw [hx, ht] at h
  rw [temporal, show s*spatial d x t + v*(eval t d.source - eval t d.speed * spatial d x t) =
    (s - v*eval t d.speed)*spatial d x t + v*eval t d.source by grind]
  exact h

theorem existence (d : Data) : Solves d (solution d) := by
  refine ⟨?_,?_,?_⟩
  · exact ((Bivariate.space.sub (.integrate d.speed d.start)).compose d.profile).add
      (.integrate d.source d.start)
  · intro x
    simp only [solution, Integral.evaluate, Rat.sub_self, sub_zero, Rat.add_zero]
  · intro x t
    obtain ⟨hx,ht⟩ := Gradient.partials (solution_gradient d x t)
    exact ⟨_,_,hx,ht,by unfold temporal; grind⟩

/-- Along a characteristic the source accounts for the full change in u. -/
theorem characteristic {d : Data} {u : Field} (h : Solves d u) (y t : Rat) :
    u (y + Integral.evaluate d.speed d.start t) t =
      eval y d.profile + Integral.evaluate d.source d.start t := by
  let X := fun z => y + Integral.evaluate d.speed d.start z
  let f := fun z => u (X z) z - Integral.evaluate d.source d.start z
  have flat (a : Rat) : Expansion f a 0 := by
    obtain ⟨dx,dt,hg⟩ := h.1.gradient (X a) a
    obtain ⟨hx,ht⟩ := Gradient.partials hg
    obtain ⟨r,s,hr,hs,eq⟩ := h.2.2 (X a) a
    rw [← Derivative.unique hx hr, ← Derivative.unique ht hs] at eq
    have path := (Expansion.const a y).add
      ((Expansion.identity a).integrate d.speed d.start)
    have along := (hg rfl rfl path (Expansion.identity a)).sub
      ((Expansion.identity a).integrate d.source d.start)
    rw [show (0 + 1 * eval a d.speed) * dx + 1 * dt - 1 * eval a d.source = 0 by grind] at along
    exact along
  have hc := Expansion.constant flat t d.start
  have zero (p : Poly) : Integral.evaluate p d.start d.start = 0 := by
    rw [Integral.evaluate, Rat.sub_self]
  simp only [f, X, zero, Rat.add_zero, h.2.1] at hc
  grind

theorem solves_iff (d : Data) (u : Field) : Solves d u ↔ u = solution d := by
  refine ⟨fun h => ?_, fun h => h ▸ existence d⟩
  funext x t
  have eq := characteristic h (x - Integral.evaluate d.speed d.start t) t
  rw [show x - Integral.evaluate d.speed d.start t + Integral.evaluate d.speed d.start t = x
    by grind] at eq
  exact eq

theorem unique {d : Data} {u v : Field} (hu : Solves d u) (hv : Solves d v) : u = v :=
  ((solves_iff d u).mp hu).trans ((solves_iff d v).mp hv).symm

noncomputable def model (d : Data) : Field :=
  Classical.choose (show ∃ u, Solves d u from ⟨_, existence d⟩)

theorem model_solves (d : Data) : Solves d (model d) :=
  Classical.choose_spec (show ∃ u, Solves d u from ⟨_, existence d⟩)

inductive Kind where
  | value
  | partialx
  | partialt

noncomputable def observe (u : Field) (x t : Rat) : Kind → Rat
  | .value => u x t
  | .partialx => Derivative.derive (fun z => u z t) x
  | .partialt => Derivative.derive (u x) t

def evaluate (d : Data) (x t : Rat) : Kind → Rat
  | .value => solution d x t
  | .partialx => spatial d x t
  | .partialt => temporal d x t

theorem observe_exact {d : Data} {u : Field} (h : Solves d u) (x t : Rat) (k : Kind) :
    observe u x t k = evaluate d x t k := by
  have derive {f : Rat → Rat} {a s : Rat} (hd : HasDerivative f a s) :
      Derivative.derive f a = s := by
    have ex : ∃ v, HasDerivative f a v := ⟨_, hd⟩
    rw [Derivative.derive, dite_eq_left ex]
    exact Derivative.unique (Classical.choose_spec ex) hd
  rw [(solves_iff d u).mp h]
  obtain ⟨hx,ht⟩ := Gradient.partials (solution_gradient d x t)
  cases k with
  | value => rfl
  | partialx => exact derive hx
  | partialt => exact derive ht

abbrev Column := List (Option Rat)
abbrev Query := Kind × Option Rat × Option Rat

def input (v q : Column) (a : Option Rat) (p : Column) : Option Data := do
  return ⟨← v.mapM id, ← q.mapM id, ← a, ← p.mapM id⟩

noncomputable def reading (v q : Column) (a : Option Rat) (p : Column) (qs : List Query) : Column :=
  match input v q a p with
  | none => []
  | some d => qs.map fun (k, x, t) => do return observe (model d) (← x) (← t) k

def solve (v q : Column) (a : Option Rat) (p : Column) (qs : List Query) : Column :=
  match input v q a p with
  | none => []
  | some d => qs.map fun (k, x, t) => do return evaluate d (← x) (← t) k

theorem exact (v q : Column) (a : Option Rat) (p : Column) (qs : List Query) :
    reading v q a p qs = solve v q a p qs := by
  have eq (d : Data) (x t : Rat) (k : Kind) := observe_exact (model_solves d) x t k
  simp only [reading, solve, eq]

end Problema.PDE

namespace Problema.Standard.PDEs

structure Input where
  speed : PDE.Column
  source : PDE.Column
  start : Option Rat
  profile : PDE.Column
  queries : List PDE.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (PDE.reading i.speed i.source i.start i.profile i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (PDE.solve i.speed i.source i.start i.profile i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound
    (PDE.exact i.speed i.source i.start i.profile i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.PDEs
