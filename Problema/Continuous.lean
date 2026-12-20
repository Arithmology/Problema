import Problema.Standard
import Problema.FunctionLimit
import Problema.Convergence
import Problema.Derivative

namespace Problema.Continuous

open PolynomialRoot (eval allZero)
open Convergence (Tends)
abbrev Poly := List Rat

/-- Continuity at the origin in offset coordinates. Partial functions must
    be defined on a full neighborhood, including the center. -/
def ContinuousAt (f : Rat → Option Rat) : Prop :=
  ∃ z, f 0 = some z ∧ ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ h : Rat, h.abs < δ → ∃ y, f h = some y ∧ (y-z).abs < ε

def patch (f : Rat → Option Rat) (z h : Rat) := if h = 0 then some z else f h

theorem patch_iff (f : Rat → Option Rat) (z : Rat) :
    ContinuousAt (patch f z) ↔ FunctionLimit.Tends .both f z := by
  constructor
  · rintro ⟨y,h,F⟩
    simp only [patch,ite_true,Option.some.injEq] at h
    subst y
    intro ε he
    obtain ⟨δ,hd,H⟩ := F ε he
    refine ⟨δ,hd,fun h hn hh => ?_⟩
    simpa only [patch,show h ≠ 0 from hn,ite_false] using H h hh
  · intro F
    refine ⟨z,by simp [patch],?_⟩
    intro ε he
    obtain ⟨δ,hd,H⟩ := F ε he
    refine ⟨δ,hd,fun h hh => ?_⟩
    by_cases hz : h = 0
    · exact ⟨z,by simp [patch,hz],by rwa [Rat.sub_self,Rat.abs_zero]⟩
    · simpa only [patch,hz,ite_false] using H h hz hh

/-- The extension is characterized by continuity of the filled function. -/
theorem extension_iff (a : Rat) (f : FunctionLimit.Formula) (z : Rat) :
    let q : FunctionLimit.Query := ⟨.both, some a, f⟩
    ContinuousAt (patch q.eval z) ↔ q.limit = some z :=
  (patch_iff _ _).trans (FunctionLimit.Query.limit_iff ⟨.both,some a,f⟩ z).symm

/-- Uniform convergence quantifies over all rational arguments in the
    domain after choosing one common natural threshold. -/
def Uniform (D : Rat → Prop) (f : Nat → Rat → Rat) (g : Rat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, ∀ x, D x → (f n x - g x).abs < ε

def ContinuousOn (D : Rat → Prop) (g : Rat → Rat) : Prop :=
  ∀ x, D x → ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ y, D y → (y-x).abs < δ → (g y - g x).abs < ε

theorem Uniform.tends {D f g} (h : Uniform D f g) {x : Rat} (hx : D x) :
    Tends (fun n => f n x) (g x) := by
  intro ε he
  obtain ⟨N,hN⟩ := h ε he
  exact ⟨N,fun n hn => hN n hn x hx⟩

private theorem close {x e : Rat} : x.abs < e ↔ -e < x ∧ x < e := by
  simp only [Rat.abs]
  grind

/-- Uniform limits preserve continuity on arbitrary rational subspaces. -/
theorem Uniform.continuous {D f g} (h : Uniform D f g) (hf : ∀ n, ContinuousOn D (f n)) :
    ContinuousOn D g := by
  intro x hx ε he
  have ep : 0 < ε/3 := by grind
  obtain ⟨N,hN⟩ := h _ ep
  obtain ⟨δ,hd,H⟩ := hf N x hx _ ep
  refine ⟨δ,hd,fun y hy hh => close.mpr ?_⟩
  have := close.mp (hN N (Nat.le_refl _) x hx)
  have := close.mp (hN N (Nat.le_refl _) y hy)
  have := close.mp (H y hy hh)
  grind

private theorem poly_near (p : Poly) (x ε : Rat) (he : 0 < ε) :
    ∃ δ : Rat, 0 < δ ∧ ∀ y : Rat, (y-x).abs < δ → (eval y p - eval x p).abs < ε := by
  obtain ⟨δ,hd,h⟩ := Derivative.continuous_zero (Derivative.translate x p) ε he
  refine ⟨δ,hd,fun y hy => close.mpr ?_⟩
  obtain ⟨hl,hu⟩ := close.mp hy
  specialize h _ hl hu
  rw [Derivative.translation,Derivative.translation,Rat.add_zero,
    show x + (y-x) = y by grind] at h
  grind

def powers (p : Poly) (n : Nat) (x : Rat) := eval x p * x^n

theorem continuous_powers (p : Poly) (n : Nat) (D : Rat → Prop) : ContinuousOn D (powers p n) := by
  have rep : ∃ q : Poly, powers p n = fun x => eval x q := by
    induction n with
    | zero => exact ⟨p,by funext x; simp [powers,Rat.pow_zero]⟩
    | succ n ih =>
      obtain ⟨q,h⟩ := ih
      refine ⟨0::q,?_⟩
      funext x
      have e : powers p n x = eval x q := congrFun h x
      rw [eval,← e,powers,powers,Rat.pow_succ]
      grind
  obtain ⟨q,hq⟩ := rep
  rw [hq]
  intro x _ ε he
  obtain ⟨δ,hd,H⟩ := poly_near q x ε he
  exact ⟨δ,hd,fun y _ => H y⟩

def interval (a b x : Rat) := a ≤ x ∧ x ≤ b

def profile (p : Poly) (x : Rat) := if x = 1 then eval x p else 0

def Pointwise (a b : Rat) (f : Nat → Rat → Rat) : Prop :=
  ∀ x, interval a b x → ∃ y, Tends (fun n => f n x) y

theorem at_point (p : Poly) (x y : Rat) :
    Tends (fun n => powers p n x) y ↔
      (eval x p = 0 ∨ (-1 < x ∧ x ≤ 1)) ∧ y = profile p x := by
  let m : Convergence.Mode := ⟨eval x p,x⟩
  have ok : m.allowed .limit ↔ eval x p = 0 ∨ (-1 < x ∧ x ≤ 1) := by
    simp only [Convergence.Mode.allowed,m,decide_eq_true_eq,close]
    grind
  have val (h : m.allowed .limit) : Tends (fun n => powers p n x) (profile p x) :=
    Convergence.mode_value .limit m h
  constructor
  · intro h
    have e : Tends (Convergence.Kind.limit.observe (Convergence.wave [m])) y := by
      change Tends (Convergence.wave [m]) y
      simpa only [Convergence.wave,Rat.add_zero,m,powers] using h
    have hm : m.allowed .limit := by
      simpa using Convergence.necessary .limit [m] (by simp) e
    exact ⟨ok.mp hm,h.unique (val hm)⟩
  · rintro ⟨h,rfl⟩
    exact val (ok.mpr h)

/-- A polynomial that vanishes throughout an open interval is identically zero. -/
theorem zero_on_interval {p : Poly} {a b : Rat} (hab : a < b)
    (h : ∀ x, a < x → x < b → eval x p = 0) : allZero p := by
  have fresh (xs : List Rat) (l : Rat) (hl : l < b) : ∃ x ∉ xs, l < x ∧ x < b := by
    induction xs generalizing l with
    | nil => exact ⟨(l+b)/2,by simp,by grind⟩
    | cons t ts ih =>
      by_cases ht : t < b
      · obtain ⟨x,hx,lo,hi⟩ := ih (max t l) (by grind)
        exact ⟨x,by grind,by grind⟩
      · obtain ⟨x,hx,lo,hi⟩ := ih l hl
        exact ⟨x,by grind,lo,hi⟩
  apply (PolynomialRoot.infinite_iff false p).mpr
  intro xs
  obtain ⟨x,hx,lo,hi⟩ := fresh xs a hab
  exact ⟨x,hx,by simp [PolynomialRoot.inDomain],h x lo hi⟩

private theorem zero_eval {p : Poly} (h : allZero p) (x : Rat) : eval x p = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp [allZero] at h
    rw [eval,h.1,ih (by simpa [allZero] using h.2),Rat.mul_zero,Rat.zero_add]

def pointTest (a b : Rat) (p : Poly) : Bool :=
  if a = b then decide (eval a p = 0 ∨ (-1 < a ∧ a ≤ 1))
  else allZero p || decide (-1 ≤ a ∧ b ≤ 1 ∧ (a = -1 → eval (-1) p = 0))

theorem pointwise_iff {a b : Rat} (hab : a ≤ b) (p : Poly) :
    Pointwise a b (powers p) ↔ pointTest a b p := by
  simp only [Pointwise,at_point,exists_eq_right,interval,pointTest]
  split
  · simp only [decide_eq_true_eq]
    grind
  · rename_i hne
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · intro h
      by_cases lo : a < -1
      · left
        refine zero_on_interval (p := p) (a := a) (b := min b (-1)) (by grind) ?_
        intro x hl hu
        have := h x (by grind)
        grind
      by_cases hi : 1 < b
      · left
        refine zero_on_interval (p := p) (a := max a 1) (b := b) (by grind) ?_
        intro x hl hu
        have := h x (by grind)
        grind
      right
      have := h a ⟨Rat.le_refl,hab⟩
      grind
    · rintro (h|h) x hx
      · exact .inl (zero_eval h x)
      · grind

private theorem abs_mul (a b : Rat) : (a*b).abs = a.abs * b.abs := by
  rcases Rat.nonneg_total a with ha|ha <;> rcases Rat.nonneg_total b with hb|hb <;>
    have h := Rat.mul_nonneg ha hb <;> simp only [Rat.abs] <;> grind

private theorem abs_pow_le {x r : Rat} (h : x.abs ≤ r) (n : Nat) : (x^n).abs ≤ r^n := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero,Rat.abs_of_nonneg (by decide : (0 : Rat) ≤ 1)]
            exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ,abs_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_right ih (Rat.le_trans Rat.abs_nonneg h))

private theorem bounded (p : Poly) :
    ∃ B : Rat, 0 ≤ B ∧ ∀ x : Rat, x.abs ≤ 1 → (eval x p).abs ≤ B := by
  induction p with
  | nil => exact ⟨0,Rat.le_refl,fun x _ => by simp [eval]⟩
  | cons c p ih =>
    obtain ⟨B,hB,H⟩ := ih
    refine ⟨c.abs + B,by have := Rat.abs_nonneg (x := c); grind,fun x hx => ?_⟩
    have hu := Rat.mul_le_mul_of_nonneg_right hx (Rat.abs_nonneg (x := eval x p))
    have ht (a b : Rat) : (a+b).abs ≤ a.abs + b.abs := by simp only [Rat.abs]; grind
    rw [eval]
    apply Rat.le_trans (ht _ _)
    rw [abs_mul]
    have := H x hx
    grind

/-- Near either endpoint of modulus one the amplitude is small. Away
    from both endpoints the geometric ratio is uniformly bounded below one. -/
private theorem interior {a b : Rat} {p : Poly} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hl : a = -1 → eval (-1) p = 0) (hr : b = 1 → eval 1 p = 0)
    {ε : Rat} (he : 0 < ε) :
    ∃ r : Rat, 0 ≤ r ∧ r < 1 ∧ ∀ x, interval a b x → ε ≤ (eval x p).abs → x.abs ≤ r := by
  obtain ⟨δ,hd,L⟩ := poly_near p (-1) ε he
  obtain ⟨η,hn,R⟩ := poly_near p 1 ε he
  have lower : ∃ l : Rat, -1 < l ∧
      ∀ x, interval a b x → ε ≤ (eval x p).abs → l ≤ x := by
    by_cases h : a = -1
    · refine ⟨-1+δ,by grind,fun x hx hx' => ?_⟩
      specialize L x
      rw [hl h,Rat.sub_eq_add_neg (a := eval x p),Rat.neg_zero,Rat.add_zero,close] at L
      unfold interval at hx
      grind
    · exact ⟨a,by grind,fun x hx _ => hx.1⟩
  have upper : ∃ u : Rat, u < 1 ∧
      ∀ x, interval a b x → ε ≤ (eval x p).abs → x ≤ u := by
    by_cases h : b = 1
    · refine ⟨1-η,by grind,fun x hx hx' => ?_⟩
      specialize R x
      rw [hr h,Rat.sub_eq_add_neg (a := eval x p),Rat.neg_zero,Rat.add_zero,close] at R
      unfold interval at hx
      grind
    · exact ⟨b,by grind,fun x hx _ => hx.2⟩
  obtain ⟨l,hl,L'⟩ := lower
  obtain ⟨u,hu,R'⟩ := upper
  refine ⟨max 0 (max (-l) u),by grind,by grind,fun x hx hx' => ?_⟩
  have := L' x hx hx'
  have := R' x hx hx'
  simp only [Rat.abs]
  grind

theorem uniform_zero {a b : Rat} {p : Poly} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hl : a = -1 → eval (-1) p = 0) (hr : b = 1 → eval 1 p = 0) :
    Uniform (interval a b) (powers p) (fun _ => 0) := by
  intro ε he
  obtain ⟨r,h0,h1,H⟩ := interior ha hb hl hr he
  obtain ⟨B,hB,M⟩ := bounded p
  have geo := (Convergence.geometric (q := r) (by rwa [Rat.abs_of_nonneg h0])).scale B
  obtain ⟨N,hN⟩ := geo ε he
  refine ⟨N,fun n hn x hx => ?_⟩
  have hx1 : x.abs ≤ 1 := by unfold interval at hx; simp only [Rat.abs]; grind
  rw [powers,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero,abs_mul]
  by_cases small : (eval x p).abs < ε
  · have one : (1 : Rat)^n = 1 := by
      clear hn
      induction n with
      | zero => rw [Rat.pow_zero]
      | succ n ih => rw [Rat.pow_succ,ih,Rat.mul_one]
    have u := Rat.mul_le_mul_of_nonneg_left (abs_pow_le hx1 n) (Rat.abs_nonneg (x := eval x p))
    rw [one,Rat.mul_one] at u
    grind
  have j := abs_pow_le (H x hx (by grind)) n
  have g := hN n hn
  dsimp only at g
  rw [Rat.mul_zero,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero,
    Rat.abs_of_nonneg (Rat.mul_nonneg hB (Rat.pow_nonneg h0))] at g
  have u := Rat.mul_le_mul_of_nonneg_right (M x hx1) (Rat.abs_nonneg (x := x^n))
  have v := Rat.mul_le_mul_of_nonneg_left j hB
  grind

/-- A jump of the pointwise limit at one prevents uniform convergence. -/
theorem no_jump {a : Rat} {p : Poly} {g : Rat → Rat} (ha : a < 1)
    (h : Uniform (interval a 1) (powers p) g) : eval 1 p = 0 := by
  have e (x) (hx : interval a 1 x) : g x = profile p x :=
    ((at_point p x _).mp (h.tends hx)).2
  have h1 : interval a 1 1 := ⟨Rat.le_of_lt ha,Rat.le_refl⟩
  have one : g 1 = eval 1 p := by simp [e 1 h1,profile]
  apply Classical.byContradiction
  intro bad
  obtain ⟨δ,hd,H⟩ := h.continuous (fun n => continuous_powers p n _) 1 h1 _
    (Rat.abs_pos_iff.mpr bad)
  let x := max a (1-δ/2)
  have hx : interval a 1 x := by unfold interval x; grind
  have hx' : x ≠ 1 := by unfold x; grind
  have zero : g x = 0 := by simp [e x hx,profile,hx']
  specialize H x hx (by rw [close]; unfold x; grind)
  rw [one,zero,Rat.sub_eq_add_neg,Rat.zero_add,Rat.abs_neg] at H
  exact Rat.lt_irrefl H

def uniformTest (a b : Rat) (p : Poly) : Bool :=
  pointTest a b p && decide (a < 1 → b = 1 → eval 1 p = 0)

theorem uniform_iff {a b : Rat} (hab : a ≤ b) (p : Poly) :
    (∃ g, Uniform (interval a b) (powers p) g) ↔ uniformTest a b p := by
  simp only [uniformTest,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨g,h⟩
    exact ⟨(pointwise_iff hab p).mp (fun x hx => ⟨g x,h.tends hx⟩),
      fun ha e => no_jump ha (e ▸ h)⟩
  · rintro ⟨hp,hr⟩
    by_cases eq : a = b
    · obtain ⟨y,hy⟩ := (pointwise_iff hab p).mpr hp a ⟨Rat.le_refl,hab⟩
      refine ⟨fun _ => y,fun ε he => ?_⟩
      obtain ⟨N,hN⟩ := hy ε he
      refine ⟨N,fun n hn x hx => ?_⟩
      have ex : x = a := by unfold interval at hx; grind
      subst x
      exact hN n hn
    simp only [pointTest,eq,ite_false,Bool.or_eq_true,decide_eq_true_eq] at hp
    rcases hp with hz|⟨ha,hb,hl⟩
    · refine ⟨fun _ => 0,fun ε he => ⟨0,fun n _ x _ => ?_⟩⟩
      rwa [powers,zero_eval hz,Rat.zero_mul,Rat.sub_self,Rat.abs_zero]
    · exact ⟨_,uniform_zero ha hb hl (fun e => hr (by grind) e)⟩

/-- The CLI admits a polynomial baseline. The analytic translation rule
    holds for arbitrary baselines, with no boundedness hypothesis. -/
def shifted (p : Poly) (q : Rat → Rat) (n : Nat) (x : Rat) := powers p n x + q x

def Converges (u : Bool) (a b : Rat) (f : Nat → Rat → Rat) : Prop :=
  if u then ∃ g, Uniform (interval a b) f g else Pointwise a b f

def test (u : Bool) (a b : Rat) (p : Poly) :=
  if u then uniformTest a b p else pointTest a b p

theorem shifted_iff (u : Bool) {a b : Rat} (hab : a ≤ b) (p : Poly) (q : Rat → Rat) :
    Converges u a b (shifted p q) ↔ test u a b p := by
  cases u
  · change Pointwise a b (shifted p q) ↔ pointTest a b p
    rw [← pointwise_iff hab]
    constructor <;> intro h x hx <;> obtain ⟨y,hy⟩ := h x hx
    · refine ⟨y-q x,?_⟩
      simpa only [shifted,Rat.add_sub_cancel] using hy.sub (.const (q x))
    · exact ⟨_,hy.add (.const (q x))⟩
  · change (∃ g, Uniform (interval a b) (shifted p q) g) ↔ uniformTest a b p
    rw [← uniform_iff hab]
    constructor
    · rintro ⟨g,h⟩
      refine ⟨fun x => g x - q x,fun ε he => ?_⟩
      obtain ⟨N,hN⟩ := h ε he
      refine ⟨N,fun n hn x hx => ?_⟩
      rw [show powers p n x - (g x - q x) = shifted p q n x - g x by unfold shifted; grind]
      exact hN n hn x hx
    · rintro ⟨g,h⟩
      refine ⟨fun x => g x + q x,fun ε he => ?_⟩
      obtain ⟨N,hN⟩ := h ε he
      refine ⟨N,fun n hn x hx => ?_⟩
      rw [show shifted p q n x - (g x + q x) = powers p n x - g x by unfold shifted; grind]
      exact hN n hn x hx

theorem value_iff {a b x : Rat} {p : Poly} {q : Rat → Rat} {u : Bool}
    (h : Converges u a b (shifted p q)) (hx : interval a b x) (y : Rat) :
    Tends (fun n => shifted p q n x) y ↔ profile p x + q x = y := by
  have hp : Pointwise a b (shifted p q) := by
    unfold Converges at h
    split at h
    · obtain ⟨g,hg⟩ := h
      exact fun z hz => ⟨g z,hg.tends hz⟩
    · exact h
  obtain ⟨z,hz⟩ := hp x hx
  have hd : Tends (fun n => powers p n x) (z-q x) := by
    simpa only [shifted,Rat.add_sub_cancel] using hz.sub (.const (q x))
  have eq := ((at_point p x _).mp hd).2
  rw [← eq,Rat.sub_add_cancel]
  exact ⟨hz.unique,fun e => e ▸ hz⟩

/-- Each observation either asks a yes/no question or retrieves the
    unique rational value specified by a continuity or limit condition. -/
inductive Query where
  | join (a : Rat) (f : FunctionLimit.Formula) (z : Option Rat)
  | sequence (u : Bool) (a b : Rat) (p q : Poly) (x : Option Rat)

noncomputable def identify (P : Rat → Prop) : Option Rat := by
  classical
  exact if h : ∃ y, P y then some (Classical.choose h) else none

theorem identify_eq {P : Rat → Prop} {v : Option Rat} (h : ∀ y, P y ↔ v = some y) :
    identify P = v := by
  unfold identify
  split
  · rename_i he
    exact ((h _).mp (Classical.choose_spec he)).symm
  · rename_i he
    cases e : v with
    | none => rfl
    | some y => exact False.elim (he ⟨y,(h y).mpr e⟩)

noncomputable def Query.read : Query → Option Rat := by
  classical
  exact fun
    | .join a f z =>
      let F := (FunctionLimit.Query.mk .both (some a) f).eval
      match z with
      | none => identify (fun y => ContinuousAt (patch F y))
      | some y => some (if ContinuousAt (patch F y) then 1 else 0)
    | .sequence u a b p q x =>
      let F := shifted p (fun t => eval t q)
      if a ≤ b then
        match x with
        | none => some (if Converges u a b F then 1 else 0)
        | some t =>
          if interval a b t ∧ Converges u a b F then
            identify (fun y => Tends (fun n => F n t) y)
          else none
      else none

def Query.run : Query → Option Rat
  | .join a f z =>
    let v := (FunctionLimit.Query.mk .both (some a) f).limit
    match z with
    | none => v
    | some y => some (if v = some y then 1 else 0)
  | .sequence u a b p q x =>
    if a ≤ b then
      match x with
      | none => some (if test u a b p then 1 else 0)
      | some t =>
        if a ≤ t ∧ t ≤ b ∧ test u a b p then some (profile p t + eval t q) else none
    else none

theorem Query.correct (r : Query) : r.read = r.run := by
  cases r with
  | join a f z =>
    cases z with
    | none => exact identify_eq (extension_iff a f)
    | some y => simp only [read,run,extension_iff]
  | sequence u a b p q x =>
    by_cases hab : a ≤ b
    · cases x with
      | none => simp only [read,run,hab,ite_true,shifted_iff u hab]
      | some t =>
        let g := fun z => eval z q
        have h : (interval a b t ∧ Converges u a b (shifted p g)) ↔
            a ≤ t ∧ t ≤ b ∧ test u a b p := by
          rw [shifted_iff u hab,interval,and_assoc]
        simp only [read,run,hab,ite_true]
        by_cases ok : interval a b t ∧ Converges u a b (shifted p g)
        · rw [ite_eq_left ok,ite_eq_left (h.mp ok)]
          apply identify_eq
          intro y
          rw [Option.some.injEq]
          exact value_iff ok.2 ok.1 y
        · rw [ite_eq_right ok,ite_eq_right (mt h.mpr ok)]
    · simp [read,run,hab]

private def defined (b : FunctionLimit.Branch) :=
  b.numerator.all Option.isSome && b.denominator.all Option.isSome

def join (a : Option Rat) (f : FunctionLimit.Formula) (z : Option (Option Rat)) :
    Option Query := do
  let ok := match f with
    | .single b => defined b
    | .split l r => defined l && defined r
  guard (ok = true)
  return .join (← a) f (← z.mapM id)

def sequence (u : Bool) (a b : Option Rat) (p q : List (Option Rat)) (x : Option (Option Rat)) :
    Option Query := do
  return .sequence u (← a) (← b) (← p.mapM id) (← q.mapM id) (← x.mapM id)

noncomputable def reading (qs : List (Option Query)) := qs.map (·.bind Query.read)
def solve (qs : List (Option Query)) := qs.map (·.bind Query.run)

theorem exact (qs : List (Option Query)) : reading qs = solve qs := by
  rw [reading,solve,show Query.read = Query.run from funext Query.correct]

end Problema.Continuous

namespace Problema.Standard.Continuity

structure Input where
  queries : List (Option Continuous.Query)
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Continuous.reading i.queries) i.bound

def run (i : Input) := Rationals.solve (Fraction.domain (Continuous.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Continuous.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Continuity
