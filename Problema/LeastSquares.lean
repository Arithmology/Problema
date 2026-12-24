import Problema.Regression
import Problema.LinearSystem

/- Weighted least squares with an intercept and several predictors. The fit
   sweeps out one design column at a time, which is Gram–Schmidt under the
   weighted product of the positive support. Elimination then decides which
   results every minimizer shares. -/
namespace Problema.LeastSquares

abbrev Vec := List Rat
abbrev Column := List (Option Rat)

open LinearSystem (dot)

/-- One weighted observation. The design row starts with the intercept column. -/
structure Obs where
  w : Rat
  z : Vec
  y : Rat

def sq (x : Rat) := x * x

def mass (rs : List Obs) := (rs.map Obs.w).sum

/-- The mean squared residual, with each weight normalized by the total. -/
def loss (rs : List Obs) (b : Vec) :=
  (rs.map fun r => r.w / mass rs * sq (r.y - dot b r.z)).sum

/-- Minimize over every coefficient vector with one entry per design column. -/
def Best (n : Nat) (rs : List Obs) (b : Vec) : Prop :=
  b.length = n ∧ ∀ c : Vec, c.length = n → loss rs b ≤ loss rs c

def sse (rs : List Obs) (b : Vec) :=
  (rs.map fun r => r.w * sq (r.y - dot b r.z)).sum

/-- `c • u + v`, reading a missing entry as zero. -/
def axpy (c : Rat) : Vec → Vec → Vec
  | [], v => v
  | a :: u, [] => c * a :: axpy c u []
  | a :: u, b :: v => (c * a + b) :: axpy c u v

section

private theorem dot_cons (a : Rat) (u : Vec) (x : Rat) (v : Vec) :
    dot (a :: u) (x :: v) = a * x + dot u v := rfl

private theorem dot_left (v : Vec) : dot [] v = 0 := by cases v <;> rfl

private theorem dot_right (u : Vec) : dot u [] = 0 := by cases u <;> rfl

private theorem dot_comm (u v : Vec) : dot u v = dot v u := by
  induction u generalizing v with
  | nil => rw [dot_left, dot_right]
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v => rw [dot_cons, dot_cons, ih, Rat.mul_comm]

private theorem dot_axpy (c : Rat) (u v x : Vec) :
    dot (axpy c u v) x = c * dot u x + dot v x := by
  induction u generalizing v x with
  | nil => simp only [axpy, dot_left]; grind
  | cons a u ih =>
    cases v <;> cases x <;> simp only [axpy, dot_cons, dot_right, dot_left, ih] <;> grind

private theorem axpy_dot (c : Rat) (u v x : Vec) :
    dot x (axpy c u v) = c * dot x u + dot x v := by
  rw [dot_comm, dot_axpy, dot_comm u, dot_comm v]

private theorem axpy_length (c : Rat) (u v : Vec) :
    (axpy c u v).length = max u.length v.length := by
  induction u generalizing v with
  | nil => simp [axpy]
  | cons a u ih => cases v <;> simp [axpy, ih] <;> omega

private theorem dot_head (b0 : Rat) (b z : Vec) :
    dot (b0 :: b) z = b0 * z.headD 0 + dot b z.tail := by
  cases z with
  | nil => simp only [dot_right, List.headD_nil, List.tail_nil]; grind
  | cons a t => rfl

private theorem sq_nonneg (x : Rat) : 0 ≤ sq x := by
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · simpa only [Rat.neg_mul,Rat.mul_neg,Rat.neg_neg,sq] using Rat.mul_nonneg h h

private theorem sum_nonneg {α : Type} (xs : List α) (f : α → Rat)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem sum_zero {α : Type} (xs : List α) (f : α → Rat)
    (h : ∀ x ∈ xs, 0 ≤ f x) (zero : (xs.map f).sum = 0) : ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at zero
    have hx := h x (by simp)
    have rest := sum_nonneg xs f fun y hy => h y (by simp [hy])
    have le := Rat.add_le_add_left (c := f x) |>.mpr rest
    rw [Rat.add_zero, zero] at le
    have fx := Rat.le_antisymm le hx
    rw [fx, Rat.zero_add] at zero
    intro y hy
    rcases List.mem_cons.mp hy with e|e
    · exact e ▸ fx
    · exact ih (fun z hz => h z (by simp [hz])) zero y e

private theorem weights_nonneg (rs : List Obs) (ok : ∀ r ∈ rs, 0 ≤ r.w) (b : Vec) :
    0 ≤ sse rs b :=
  sum_nonneg rs _ fun r hr => Rat.mul_nonneg (ok r hr) (sq_nonneg _)

end

/-! ### Sweeping out the first design column -/

def lead (rs : List Obs) := (rs.map fun r => r.w * sq (r.z.headD 0)).sum
def cross (rs : List Obs) := (rs.map fun r => r.w * r.z.headD 0 * r.y).sum
def gram (rs : List Obs) : Vec := rs.foldr (fun r g => axpy (r.w * r.z.headD 0) r.z.tail g) []

/-- Remove the first column's contribution from every later column and from
    the response. A null column on the positive support is simply dropped. -/
def swept (a h : Rat) (g : Vec) (rs : List Obs) : List Obs :=
  rs.map fun r => ⟨r.w, axpy (-(r.z.headD 0 / a)) g r.z.tail, r.y - h / a * r.z.headD 0⟩

def sweep (rs : List Obs) : List Obs :=
  if lead rs = 0 then rs.map fun r => ⟨r.w, r.z.tail, r.y⟩
  else swept (lead rs) (cross rs) (gram rs) rs

def fit : Nat → List Obs → Vec
  | 0, _ => []
  | n+1, rs =>
    let b := fit n (sweep rs)
    (if lead rs = 0 then 0 else (cross rs - dot b (gram rs)) / lead rs) :: b

section

private theorem gram_dot (b : Vec) (rs : List Obs) :
    dot b (gram rs) = (rs.map fun r => r.w * r.z.headD 0 * dot b r.z.tail).sum := by
  induction rs with
  | nil => simp [gram, dot_right]
  | cons r rs ih =>
    simp only [gram, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [axpy_dot, ih]

private theorem swept_sse (a h : Rat) (g b : Vec) (rs : List Obs) :
    sse (swept a h g rs) b = (rs.map fun r =>
      r.w * sq ((r.y - dot b r.z.tail) - r.z.headD 0 * ((h - dot b g) / a))).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [swept, sse, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, axpy_dot]
    simp only [Rat.div_def, sq]
    grind

private theorem split_sum (rs : List Obs) (b : Vec) (b0 m : Rat) :
    (rs.map fun r => r.w * sq ((r.y - dot b r.z.tail) - r.z.headD 0 * b0)).sum =
      (rs.map fun r => r.w * sq ((r.y - dot b r.z.tail) - r.z.headD 0 * m)).sum -
      2 * (b0 - m) * (rs.map fun r => r.w * r.z.headD 0 * (r.y - dot b r.z.tail)).sum +
      (b0*b0 - m*m) * (rs.map fun r => r.w * sq (r.z.headD 0)).sum := by
  induction rs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, sq] at ih ⊢
    rw [ih]
    grind

private theorem cross_sum (rs : List Obs) (b : Vec) :
    (rs.map fun r => r.w * r.z.headD 0 * (r.y - dot b r.z.tail)).sum =
      cross rs - dot b (gram rs) := by
  rw [gram_dot, cross]
  induction rs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    grind

private theorem sse_head (rs : List Obs) (b0 : Rat) (b : Vec) :
    sse rs (b0 :: b) =
      (rs.map fun r => r.w * sq ((r.y - dot b r.z.tail) - r.z.headD 0 * b0)).sum := by
  unfold sse
  congr 1
  apply List.map_congr_left
  intro r _
  rw [dot_head]
  unfold sq
  grind

/-- With a nonzero first column, the loss splits into the swept problem and a
    square in the first coefficient. -/
theorem sweep_split (rs : List Obs) (b0 : Rat) (b : Vec) (h : lead rs ≠ 0) :
    sse rs (b0 :: b) = sse (sweep rs) b +
      lead rs * sq (b0 - (cross rs - dot b (gram rs)) / lead rs) := by
  have m := Rat.div_mul_cancel (a := cross rs - dot b (gram rs)) h
  rw [sweep, ite_eq_right h, swept_sse, sse_head, split_sum _ _ _ ((cross rs - dot b (gram rs)) / lead rs),
    cross_sum, ← m]
  unfold lead at *
  simp only [sq]
  grind

/-- A first column that vanishes on the positive support leaves its
    coefficient free. -/
theorem sweep_null (rs : List Obs) (ok : ∀ r ∈ rs, 0 ≤ r.w) (b0 : Rat) (b : Vec)
    (h : lead rs = 0) : sse rs (b0 :: b) = sse (sweep rs) b := by
  have each := sum_zero rs _ (fun r hr => Rat.mul_nonneg (ok r hr) (sq_nonneg _)) h
  rw [sweep, ite_eq_left h, sse_head, sse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  have e := each r hr
  simp only [sq, Rat.mul_eq_zero, or_self] at e
  simp only [Function.comp_def, sq]
  rcases e with e|e <;> rw [e] <;> grind

theorem fit_length (n : Nat) (rs : List Obs) : (fit n rs).length = n := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih => simp [fit, ih]

private theorem sweep_weights (rs : List Obs) (ok : ∀ r ∈ rs, 0 ≤ r.w) :
    ∀ r ∈ sweep rs, 0 ≤ r.w := by
  unfold sweep swept
  split <;> simp only [List.mem_map] <;> rintro r ⟨s, hs, rfl⟩ <;> exact ok s hs

private theorem lead_nonneg (rs : List Obs) (ok : ∀ r ∈ rs, 0 ≤ r.w) : 0 ≤ lead rs :=
  sum_nonneg rs _ fun r hr => Rat.mul_nonneg (ok r hr) (sq_nonneg _)

/-- The swept coefficients minimize the weighted sum of squared residuals. -/
theorem fit_least (n : Nat) (rs : List Obs) (ok : ∀ r ∈ rs, 0 ≤ r.w) (c : Vec)
    (hc : c.length = n) : sse rs (fit n rs) ≤ sse rs c := by
  induction n generalizing rs c with
  | zero =>
    rw [List.length_eq_zero_iff.mp hc]
    exact Rat.le_refl
  | succ n ih =>
    obtain ⟨c0, c, rfl⟩ : ∃ c0 c', c = c0 :: c' := by
      cases c with
      | nil => simp at hc
      | cons c0 c' => exact ⟨c0, c', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hc
    have rest := ih (sweep rs) (sweep_weights rs ok) c hc
    simp only [fit]
    by_cases z : lead rs = 0
    · rw [ite_eq_left z, sweep_null rs ok _ _ z, sweep_null rs ok _ _ z]
      exact rest
    · rw [ite_eq_right z, sweep_split rs _ _ z, sweep_split rs _ _ z]
      have pos := lead_nonneg rs ok
      have tail : sq ((cross rs - dot (fit n (sweep rs)) (gram rs)) / lead rs -
          (cross rs - dot (fit n (sweep rs)) (gram rs)) / lead rs) = 0 := by
        simp [sq, Rat.sub_self]
      rw [tail, Rat.mul_zero, Rat.add_zero]
      exact Rat.le_trans rest (by
        have h := Rat.mul_nonneg pos (sq_nonneg (c0 - (cross rs - dot c (gram rs)) / lead rs))
        simpa only [Rat.add_zero] using Rat.add_le_add_left (c := sse (sweep rs) c) |>.mpr h)

end

/-! ### All minimizers -/

section

private theorem loss_sse (rs : List Obs) (b : Vec) : loss rs b = sse rs b / mass rs := by
  unfold loss sse
  generalize mass rs = t
  induction rs with
  | nil => simp [Rat.div_def]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, Rat.div_def] at ih ⊢
    rw [ih]
    grind

private theorem loss_mono (rs : List Obs) (pos : 0 < mass rs) (b c : Vec)
    (h : sse rs b ≤ sse rs c) : loss rs b ≤ loss rs c := by
  rw [loss_sse, loss_sse, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr pos))

theorem fit_best (n : Nat) (rs : List Obs) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs) :
    Best n rs (fit n rs) :=
  ⟨fit_length n rs, fun c hc => loss_mono rs pos _ _ (fit_least n rs ok c hc)⟩

private def mid (b c : Vec) : Vec := axpy (1/2) b (axpy (1/2) c [])

private theorem mid_sum (rs : List Obs) (b c : Vec) :
    loss rs (mid b c) = (loss rs b + loss rs c) / 2 -
      (rs.map fun r => r.w / mass rs * sq ((dot b r.z - dot c r.z) / 2)).sum := by
  unfold loss
  generalize mass rs = t
  induction rs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mid, dot_axpy, dot_axpy, dot_left]
    simp only [Rat.div_def, sq]
    grind

/-- Two minimizers agree at every observation of positive weight, because
    their midpoint would otherwise lose strictly less. -/
theorem fitted_unique (n : Nat) (rs : List Obs) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs)
    (b c : Vec) (hb : Best n rs b) (hc : Best n rs c) :
    ∀ r ∈ rs, r.w ≠ 0 → dot b r.z = dot c r.z := by
  have same : loss rs b = loss rs c := Rat.le_antisymm (hb.2 c hc.1) (hc.2 b hb.1)
  have len : (mid b c).length = n := by
    simp only [mid, axpy_length, hb.1, hc.1, List.length_nil]; omega
  have low := hb.2 _ len
  rw [mid_sum, ← same] at low
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  have nn : ∀ r ∈ rs, 0 ≤ r.w / mass rs * sq ((dot b r.z - dot c r.z) / 2) :=
    fun r hr => Rat.mul_nonneg (by rw [Rat.div_def]; exact Rat.mul_nonneg (ok r hr) inv)
      (sq_nonneg _)
  have total := sum_nonneg rs _ nn
  have zero : (rs.map fun r => r.w / mass rs * sq ((dot b r.z - dot c r.z) / 2)).sum = 0 := by
    apply Rat.le_antisymm _ total
    simp only [Rat.div_def] at low ⊢
    grind
  intro r hr nz
  have e := sum_zero rs _ nn zero r hr
  have wp : r.w / mass rs ≠ 0 := by
    rw [Rat.div_def]
    intro h
    rcases Rat.mul_eq_zero.mp h with h|h
    · exact nz h
    · exact (Rat.ne_of_gt (Rat.inv_pos.mpr pos)) h
  simp only [Rat.mul_eq_zero, sq, or_self] at e
  rcases e with e|e
  · exact absurd e wp
  · simp only [Rat.div_def] at e
    grind

/-- The minimizers are exactly the coefficient vectors that reproduce the
    swept fit at every observation of positive weight. -/
theorem best_iff (n : Nat) (rs : List Obs) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs)
    (b : Vec) : Best n rs b ↔
      b.length = n ∧ ∀ r ∈ rs, r.w ≠ 0 → dot b r.z = dot (fit n rs) r.z := by
  have opt := fit_best n rs ok pos
  constructor
  · intro hb
    exact ⟨hb.1, fitted_unique n rs ok pos b _ hb opt⟩
  · rintro ⟨len, agree⟩
    have e : loss rs b = loss rs (fit n rs) := by
      unfold loss
      congr 1
      apply List.map_congr_left
      intro r hr
      by_cases w : r.w = 0
      · simp [w, Rat.div_def]
      · rw [agree r hr w]
    exact ⟨len, fun c hc => e ▸ opt.2 c hc⟩

end

/-! ### Which results every minimizer shares -/

/-- A null direction of the positive-weight design that moves the functional. -/
def nullRows (rs : List Obs) (g : Vec) : List LinearSystem.Row :=
  ⟨g, 1⟩ :: (rs.filter fun r => r.w != 0).map fun r => ⟨r.z, 0⟩

def fixed (n : Nat) (rs : List Obs) (g : Vec) : Bool :=
  !(LinearSystem.compile n (nullRows rs g)).ok

section

private theorem scale_dot (c : Rat) (u x : Vec) : dot x (axpy c u []) = c * dot x u := by
  rw [axpy_dot, dot_right, Rat.add_zero]

private theorem fits_iff (n : Nat) (rs : List Obs) (g d : Vec) :
    LinearSystem.Fits n (nullRows rs g) 1 d ↔
      d.length = n ∧ dot g d = 1 ∧ ∀ r ∈ rs, r.w ≠ 0 → dot r.z d = 0 := by
  simp only [LinearSystem.Fits, nullRows, List.mem_cons, List.mem_map, List.mem_filter,
    forall_eq_or_imp, Rat.mul_one, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨len, one, rest⟩
    exact ⟨len, one, fun r hr nz => rest _ ⟨r, ⟨hr, nz⟩, rfl⟩⟩
  · rintro ⟨len, one, rest⟩
    exact ⟨len, one, by rintro _ ⟨r, ⟨hr, nz⟩, rfl⟩; exact rest r hr nz⟩

/-- A linear result is shared by every minimizer exactly when no null
    direction of the positive-weight design changes it. -/
theorem fixed_iff (n : Nat) (rs : List Obs) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs)
    (g : Vec) : fixed n rs g = true ↔ ∀ b, Best n rs b → dot g b = dot g (fit n rs) := by
  rw [fixed, Bool.not_eq_true', ← Bool.not_eq_true, ← LinearSystem.consistent_iff]
  have f := fit_length n rs
  constructor
  · intro none b hb
    obtain ⟨len, agree⟩ := (best_iff n rs ok pos b).mp hb
    let d := axpy (-1) (fit n rs) b
    have dl : d.length = n := by simp only [d, axpy_length, f, len]; omega
    have null : ∀ r ∈ rs, r.w ≠ 0 → dot r.z d = 0 := by
      intro r hr nz
      show dot r.z (axpy (-1) (fit n rs) b) = 0
      rw [axpy_dot, dot_comm r.z (fit n rs), dot_comm r.z b, agree r hr nz]
      grind
    have dg : dot g d = -1 * dot g (fit n rs) + dot g b := axpy_dot _ _ _ _
    by_cases zero : dot g d = 0
    · rw [zero] at dg; grind
    · exfalso
      apply none
      refine ⟨axpy (1 / dot g d) d [], (fits_iff n rs g _).mpr ⟨?_, ?_, ?_⟩⟩
      · simp [axpy_length, dl]
      · rw [scale_dot, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ zero]
      · intro r hr nz
        rw [scale_dot, null r hr nz, Rat.mul_zero]
  · intro shared ⟨d, fd⟩
    obtain ⟨dl, one, null⟩ := (fits_iff n rs g d).mp fd
    let b := axpy 1 d (fit n rs)
    have bl : b.length = n := by simp only [b, axpy_length, f, dl]; omega
    have best : Best n rs b := by
      refine (best_iff n rs ok pos b).mpr ⟨bl, fun r hr nz => ?_⟩
      simp only [b, dot_axpy, dot_comm d, null r hr nz]
      grind
    have e := shared b best
    simp only [b, axpy_dot, one] at e
    grind

end

/-! ### Results -/

/-- Population variance of the response. -/
def spread (rs : List Obs) :=
  let m := (rs.map fun r => r.w / mass rs * r.y).sum
  (rs.map fun r => r.w / mass rs * sq (r.y - m)).sum

inductive Query where
  | coefficient (j : Nat)
  | predict (x : Column)
  | residual (x : Column) (y : Option Rat)
  | mse
  | rss
  | rsquared

/-- Coefficient zero is the intercept. A prediction point lists one value per predictor. -/
def Query.observe (n : Nat) (rs : List Obs) (b : Vec) (error : Rat) : Query → Option Rat
  | .coefficient j => b[j]?
  | .predict x => (x.mapM id).bind fun t =>
      if t.length + 1 = n then some (dot b (1 :: t)) else none
  | .residual x y => (x.mapM id).bind fun t => y.bind fun v =>
      if t.length + 1 = n then some (v - dot b (1 :: t)) else none
  | .mse => some error
  | .rss => some (mass rs * error)
  | .rsquared => if spread rs = 0 then none else some (1 - error / spread rs)

/-- A result must be defined and identical on every global minimizer. -/
def Query.denotes (n : Nat) (rs : List Obs) (q : Query) (z : Rat) : Prop :=
  (∃ b, Best n rs b) ∧ ∀ b, Best n rs b → q.observe n rs b (loss rs b) = some z

def Query.answer (n : Nat) (rs : List Obs) (b : Vec) (error : Rat) : Query → Option Rat
  | .coefficient j => if fixed n rs (LinearSystem.unit j) then b[j]? else none
  | .predict x => (x.mapM id).bind fun t =>
      if t.length + 1 = n ∧ fixed n rs (1 :: t) then some (dot b (1 :: t)) else none
  | .residual x y => (x.mapM id).bind fun t => y.bind fun v =>
      if t.length + 1 = n ∧ fixed n rs (1 :: t) then some (v - dot b (1 :: t)) else none
  | q => q.observe n rs b error

section

private theorem unit_dot (j : Nat) (b : Vec) (h : j < b.length) :
    dot (LinearSystem.unit j) b = b[j] := by
  induction j generalizing b with
  | zero =>
    cases b with
    | nil => simp at h
    | cons x b => simp [LinearSystem.unit, dot_cons, dot_left, Rat.add_zero, Rat.one_mul]
  | succ j ih =>
    cases b with
    | nil => simp at h
    | cons x b =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
      have e : LinearSystem.unit (j+1) = 0 :: LinearSystem.unit j := by
        simp [LinearSystem.unit, List.replicate_succ]
      rw [e, dot_cons, ih b h]
      simp [Rat.zero_mul, Rat.zero_add]

private theorem entry (j : Nat) (b : Vec) :
    b[j]? = if j < b.length then some (dot (LinearSystem.unit j) b) else none := by
  split
  · rename_i h; rw [unit_dot j b h, List.getElem?_eq_getElem h]
  · rename_i h; exact List.getElem?_eq_none (Nat.le_of_not_lt h)

private theorem same_loss (n : Nat) (rs : List Obs) (b : Vec) (hb : Best n rs b)
    (opt : Best n rs (fit n rs)) : loss rs b = loss rs (fit n rs) :=
  Rat.le_antisymm (hb.2 _ opt.1) (opt.2 _ hb.1)

/-- The engine's value is defined exactly when every minimizer shares it. -/
theorem Query.correct (n : Nat) (rs : List Obs) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs)
    (q : Query) (z : Rat) :
    q.answer n rs (fit n rs) (loss rs (fit n rs)) = some z ↔ q.denotes n rs z := by
  have opt := fit_best n rs ok pos
  have len := fit_length n rs
  have shared (g : Vec) := fixed_iff n rs ok pos g
  -- Results that read only the loss are shared by every minimizer.
  have flat (q : Query) (h : ∀ b e, q.observe n rs b e = q.observe n rs (fit n rs) e) :
      q.observe n rs (fit n rs) (loss rs (fit n rs)) = some z ↔ q.denotes n rs z := by
    constructor
    · intro e
      exact ⟨⟨_, opt⟩, fun b hb => by rw [h, same_loss n rs b hb opt]; exact e⟩
    · intro ⟨_, all⟩
      exact all _ opt
  -- A linear result with gradient g is either shared by every minimizer or by none.
  have linear (g : Vec) (f : Rat → Option Rat) (v : Vec → Rat)
      (hv : ∀ b c, dot g b = dot g c → v b = v c)
      (hd : ∀ b c, v b = v c → dot g b = dot g c)
      (obs : ∀ b, b.length = n → q.observe n rs b (loss rs b) = f (v b))
      (eng : q.answer n rs (fit n rs) (loss rs (fit n rs)) =
        if fixed n rs g then f (v (fit n rs)) else none)
      (inj : ∀ x y z, f x = some z → f y = some z → x = y) :
      q.answer n rs (fit n rs) (loss rs (fit n rs)) = some z ↔ q.denotes n rs z := by
    rw [eng]
    constructor
    · intro e
      split at e
      · rename_i fx
        refine ⟨⟨_, opt⟩, fun b hb => ?_⟩
        rw [obs b hb.1, hv b (fit n rs) ((shared g).mp fx b hb)]
        exact e
      · contradiction
    · intro ⟨_, all⟩
      have first := all _ opt
      rw [obs _ len] at first
      have fx : fixed n rs g = true := (shared g).mpr fun b hb => by
        have other := all b hb
        rw [obs b hb.1] at other
        exact hd _ _ (inj _ _ _ other first)
      rw [ite_eq_left fx]
      exact first
  cases q with
  | coefficient j =>
    by_cases lt : j < n
    · refine linear (LinearSystem.unit j) some (dot (LinearSystem.unit j)) (fun _ _ e => e)
        (fun _ _ e => e) (fun b hb => by rw [Query.observe, entry, ite_eq_left (hb ▸ lt)]) ?_
        (fun _ _ _ a b => Option.some.inj (a.trans b.symm))
      simp only [Query.answer, entry, len, ite_eq_left lt]
    · have none : (fit n rs)[j]? = none := List.getElem?_eq_none (by omega)
      constructor
      · intro e
        simp only [Query.answer, none] at e
        split at e <;> contradiction
      · intro ⟨_, all⟩
        have e := all _ opt
        simp only [Query.observe, none] at e
        contradiction
  | predict x =>
    cases hx : x.mapM id with
    | none =>
      constructor
      · intro e; simp [Query.answer, hx] at e
      · intro ⟨_, all⟩; have e := all _ opt; simp [Query.observe, hx] at e
    | some t =>
      by_cases lt : t.length + 1 = n
      · refine linear (1 :: t) some (fun b => dot b (1 :: t))
          (fun b c e => by rw [dot_comm b, dot_comm c]; exact e)
          (fun b c e => by rw [dot_comm _ b, dot_comm _ c]; exact e)
          (fun b _ => by simp [Query.observe, hx, lt]) ?_
          (fun _ _ _ a b => Option.some.inj (a.trans b.symm))
        simp only [Query.answer, hx, Option.bind_some, lt, true_and]
      · constructor
        · intro e; simp [Query.answer, hx, lt] at e
        · intro ⟨_, all⟩; have e := all _ opt; simp [Query.observe, hx, lt] at e
  | residual x y =>
    cases hx : x.mapM id with
    | none =>
      constructor
      · intro e; simp [Query.answer, hx] at e
      · intro ⟨_, all⟩; have e := all _ opt; simp [Query.observe, hx] at e
    | some t =>
      cases y with
      | none =>
        constructor
        · intro e; simp [Query.answer, hx] at e
        · intro ⟨_, all⟩; have e := all _ opt; simp [Query.observe, hx] at e
      | some v =>
        by_cases lt : t.length + 1 = n
        · refine linear (1 :: t) some (fun b => v - dot b (1 :: t))
            (fun b c e => by rw [dot_comm b, dot_comm c, e])
            (fun b c e => by rw [dot_comm _ b, dot_comm _ c]; grind)
            (fun b _ => by simp [Query.observe, hx, lt]) ?_
            (fun _ _ _ a b => Option.some.inj (a.trans b.symm))
          simp only [Query.answer, hx, Option.bind_some, lt, true_and]
        · constructor
          · intro e; simp [Query.answer, hx, lt] at e
          · intro ⟨_, all⟩; have e := all _ opt; simp [Query.observe, hx, lt] at e
  | mse => exact flat .mse fun _ _ => rfl
  | rss => exact flat .rss fun _ _ => rfl
  | rsquared => exact flat .rsquared fun _ _ => rfl

end

/-- The reference takes the value that every minimizer shares, if any. -/
noncomputable def Query.read (n : Nat) (rs : List Obs) (q : Query) : Option Rat :=
  open Classical in
  if h : ∃ z, q.denotes n rs z then some h.choose else none

theorem Query.read_exact (n : Nat) (rs : List Obs) (ok : ∀ r ∈ rs, 0 ≤ r.w)
    (pos : 0 < mass rs) (q : Query) :
    q.read n rs = q.answer n rs (fit n rs) (loss rs (fit n rs)) := by
  unfold Query.read
  split
  · rename_i h
    exact ((Query.correct n rs ok pos q _).mpr h.choose_spec).symm
  · rename_i h
    cases e : q.answer n rs (fit n rs) (loss rs (fit n rs)) with
    | none => rfl
    | some z => exact absurd ⟨z, (Query.correct n rs ok pos q z).mp e⟩ h

/-! ### Columns -/

/-- A missing measurement is harmless only at zero weight. -/
def observation (w : Option Rat) (xs : List (Option Rat)) (y : Option Rat) : Option Obs :=
  w.bind fun v =>
    if v < 0 then none
    else if v = 0 then some ⟨0, [], 0⟩
    else (xs.mapM id).bind fun t => y.map fun u => ⟨v, 1 :: t, u⟩

def heads : List Column → Option (List (Option Rat) × List Column)
  | [] => some ([], [])
  | [] :: _ => none
  | (x :: xs) :: cs => (heads cs).map fun (hs, ts) => (x :: hs, xs :: ts)

/-- Rows pair the i-th entries of the weights, every predictor and the response. -/
def rows : Column → List Column → Column → Option (List Obs)
  | [], cs, [] => if cs.all List.isEmpty then some [] else none
  | w :: ws, cs, y :: ys =>
    match heads cs with
    | none => none
    | some (hs, ts) =>
      match observation w hs y, rows ws ts ys with
      | some r, some rest => some (r :: rest)
      | _, _ => none
  | _, _, _ => none

section

private theorem observation_nonneg (w : Option Rat) (xs : List (Option Rat)) (y : Option Rat)
    (r : Obs) (h : observation w xs y = some r) : 0 ≤ r.w := by
  cases w with
  | none => simp [observation] at h
  | some v =>
    simp only [observation, Option.bind_some] at h
    by_cases neg : v < 0
    · simp [neg] at h
    · by_cases zero : v = 0
      · simp only [zero, ite_true] at h
        cases h; exact Rat.le_refl
      · simp only [neg, zero, ite_false] at h
        cases hx : xs.mapM id <;> cases y <;> simp only [hx, Option.bind_none,
          Option.bind_some, Option.map_none, Option.map_some, Option.some.injEq,
          reduceCtorEq] at h
        cases h
        exact Rat.not_lt.mp neg

theorem rows_nonnegative (ws : Column) (cs : List Column) (ys : Column) (rs : List Obs)
    (h : rows ws cs ys = some rs) : ∀ r ∈ rs, 0 ≤ r.w := by
  induction ws generalizing cs ys rs with
  | nil =>
    cases ys with
    | nil =>
      simp only [rows] at h
      split at h
      · cases h; simp
      · contradiction
    | cons => simp [rows] at h
  | cons w ws ih =>
    cases ys with
    | nil => simp [rows] at h
    | cons y ys =>
      simp only [rows] at h
      cases hc : heads cs with
      | none => simp [hc] at h
      | some p =>
        obtain ⟨hs, ts⟩ := p
        simp only [hc] at h
        cases ho : observation w hs y <;> cases hr : rows ws ts ys <;>
          simp only [ho, hr, Option.some.injEq, reduceCtorEq] at h
        rename_i r rest
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with e|e
        · exact e ▸ observation_nonneg _ _ _ _ ho
        · exact ih ts ys rest hr x e

end

noncomputable def reading (ws : Column) (xs : List Column) (ys : Column) (qs : List Query) :
    List (Option Rat) :=
  match rows ws xs ys with
  | none => []
  | some rs => if 0 < mass rs then qs.map (Query.read (xs.length + 1) rs) else []

def solve (ws : Column) (xs : List Column) (ys : Column) (qs : List Query) :
    List (Option Rat) :=
  match rows ws xs ys with
  | none => []
  | some rs =>
    if 0 < mass rs then
      let b := fit (xs.length + 1) rs
      qs.map (Query.answer (xs.length + 1) rs b (sse rs b / mass rs))
    else []

theorem exact (ws : Column) (xs : List Column) (ys : Column) (qs : List Query) :
    reading ws xs ys qs = solve ws xs ys qs := by
  unfold reading solve
  cases h : rows ws xs ys with
  | none => rfl
  | some rs =>
    dsimp only
    split
    · rename_i pos
      rw [← loss_sse, show Query.read (xs.length + 1) rs = _ from
        funext (Query.read_exact _ rs (rows_nonnegative _ _ _ _ h) pos)]
    · rfl

def denotes (ws : Column) (xs : List Column) (ys : Column) (qs : List Query) (z : Rat) :=
  ∃ rs, rows ws xs ys = some rs ∧ 0 < mass rs ∧ ∃ q ∈ qs, q.denotes (xs.length + 1) rs z

theorem identified (ws : Column) (xs : List Column) (ys : Column) (qs : List Query) (z : Rat) :
    some z ∈ reading ws xs ys qs ↔ denotes ws xs ys qs z := by
  unfold reading denotes
  cases h : rows ws xs ys with
  | none => simp
  | some rs =>
    have ok := rows_nonnegative _ _ _ _ h
    by_cases pos : 0 < mass rs
    · simp only [pos, ite_true, List.mem_map, Option.some.injEq, exists_eq_left', true_and]
      constructor
      · rintro ⟨q, hq, e⟩
        rw [Query.read_exact _ rs ok pos] at e
        exact ⟨q, hq, (Query.correct _ rs ok pos q z).mp e⟩
      · rintro ⟨q, hq, d⟩
        exact ⟨q, hq, by rw [Query.read_exact _ rs ok pos]; exact (Query.correct _ rs ok pos q z).mpr d⟩
    · simp [pos]

end Problema.LeastSquares

namespace Problema.Standard.Regressions

/-- One predictor keeps the line form. Several predictors give a design. -/
inductive Input where
  | line (weights x y : Moment.Column) (queries : List Regression.Query) (bound : Option Rat)
  | design (weights : Moment.Column) (x : List Moment.Column) (y : Moment.Column)
      (queries : List LeastSquares.Query) (bound : Option Rat)

noncomputable def reference : Input → Spec Rat
  | .line ws x y qs b =>
    { Rationals.values (Regression.reading ws x y qs) b with
      rule := Regression.denotes ws x y qs }
  | .design ws xs y qs b =>
    { Rationals.values (LeastSquares.reading ws xs y qs) b with
      rule := LeastSquares.denotes ws xs y qs }

def run : Input → Engine Rat
  | .line ws x y qs b => Rationals.solve (Fraction.domain (Regression.solve ws x y qs)) b
  | .design ws xs y qs b => Rationals.solve (Fraction.domain (LeastSquares.solve ws xs y qs)) b

theorem composable : Composable reference run :=
  certify fun i => by
    cases i with
    | line ws x y qs b =>
      dsimp only [reference, run]
      rw [show Regression.denotes ws x y qs =
        (fun z => some z ∈ Regression.reading ws x y qs) from
          funext fun z => propext (Regression.identified _ _ _ _ z).symm]
      exact Rationals.agree _ _ b (Regression.exact ws x y qs)
    | design ws xs y qs b =>
      dsimp only [reference, run]
      rw [show LeastSquares.denotes ws xs y qs =
        (fun z => some z ∈ LeastSquares.reading ws xs y qs) from
          funext fun z => propext (LeastSquares.identified _ _ _ _ z).symm]
      exact Rationals.agree _ _ b (LeastSquares.exact ws xs y qs)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Regressions
