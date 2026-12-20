import Problema.Moments

namespace Problema.Regression

open Moment

structure Line where
  intercept : Rat
  slope : Rat

def Line.predict (l : Line) (t : Rat) := l.intercept + l.slope * t

def sq (x : Rat) := x*x

/-- Minimize the actual mean squared residual over all rational affine lines. -/
def loss (rs : List Row) (l : Line) :=
  expectation rs (fun r => sq (r.y - l.predict r.x))

def Best (rs : List Row) (l : Line) := ∀ other, loss rs l ≤ loss rs other

structure Summary where
  weight : Rat
  mx : Rat
  my : Rat
  xx : Rat
  xy : Rat
  yy : Rat

def summary (rs : List Row) : Summary :=
  ⟨mass rs, expectation rs Row.x, expectation rs Row.y, centered rs Row.x Row.x,
    centered rs Row.x Row.y, centered rs Row.y Row.y⟩

def compute (rs : List Row) : Summary :=
  ⟨mass rs, mean rs Row.x, mean rs Row.y, product rs Row.x Row.x,
    product rs Row.x Row.y, product rs Row.y Row.y⟩

theorem summary_exact (rs : List Row) (pos : 0 < mass rs) : summary rs = compute rs := by
  simp only [summary,compute,expectation_exact,raw_product rs pos,product]

def Summary.through (s : Summary) (b : Rat) : Line := ⟨s.my - b*s.mx,b⟩
def Summary.slope (s : Summary) := if s.xx = 0 then 0 else s.xy / s.xx
def Summary.fit (s : Summary) := s.through s.slope
def Summary.mse (s : Summary) := s.yy - s.slope * s.xy

private theorem sq_nonneg (x : Rat) : 0 ≤ sq x := by
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · simpa only [Rat.neg_mul,Rat.mul_neg,Rat.neg_neg,sq] using Rat.mul_nonneg h h

theorem loss_nonnegative (rs : List Row) (ok : ∀ r ∈ rs, 0 ≤ r.w)
    (pos : 0 < mass rs) (l : Line) : 0 ≤ loss rs l := by
  have aux : 0 ≤ weighted rs (fun r => sq (r.y - l.predict r.x)) := by
    clear pos
    induction rs with
    | nil => exact Rat.le_refl
    | cons r rs ih =>
      exact Rat.add_nonneg (Rat.mul_nonneg (ok _ (by simp)) (sq_nonneg _))
        (ih fun t h => ok t (by simp [h]))
  rw [loss,expectation_exact]
  exact Rat.mul_nonneg aux (Rat.le_of_lt (Rat.inv_pos.mpr pos))

private theorem expanded (rs : List Row) (a b : Rat) :
    weighted rs (fun r => sq (r.y - (a+b*r.x))) =
    weighted rs (fun r => r.y*r.y) - 2*a*weighted rs Row.y -
    2*b*weighted rs (fun r => r.x*r.y) + a*a*mass rs +
    2*a*b*weighted rs Row.x + b*b*weighted rs (fun r => r.x*r.x) := by
  induction rs with
  | nil => simp only [weighted,mass,List.map_nil,List.sum_nil]; grind
  | cons r rs ih =>
    simp only [weighted,mass,List.map_cons,List.sum_cons,sq] at ih ⊢
    grind

theorem loss_formula (rs : List Row) (pos : 0 < mass rs) (l : Line) :
    loss rs l = (summary rs).yy - 2*l.slope*(summary rs).xy +
      sq l.slope*(summary rs).xx + sq (l.predict (summary rs).mx - (summary rs).my) := by
  rw [summary_exact rs pos,loss,expectation_exact,mean]
  unfold Line.predict
  rw [expanded]
  have h := Rat.mul_inv_cancel _ (Rat.ne_of_lt pos).symm
  simp only [compute,product,mean,sq,Rat.div_def]
  grind

/-- With zero predictor variance a nonzero covariance would allow a
    line through the means with negative loss. -/
theorem normal (rs : List Row) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs) :
    (summary rs).slope * (summary rs).xx = (summary rs).xy := by
  let s := summary rs
  change s.slope * s.xx = s.xy
  unfold Summary.slope
  split
  · rename_i h
    rw [Rat.zero_mul]
    apply Classical.byContradiction
    intro hn
    let b := (s.yy+1) / (2*s.xy)
    have nz : 2*s.xy ≠ 0 := by
      rw [Ne, Rat.mul_eq_zero]
      exact fun he => he.elim (by decide) (Ne.symm hn)
    have hb : b * (2*s.xy) = s.yy+1 := Rat.div_mul_cancel nz
    have hl := loss_nonnegative rs ok pos (s.through b)
    rw [loss_formula rs pos] at hl
    have eq : s.yy - 2*b*s.xy + sq b*s.xx +
        sq ((s.through b).predict s.mx - s.my) = -1 := by
      simp only [sq,Line.predict,Summary.through]
      grind
    change 0 ≤ s.yy - 2*b*s.xy + sq b*s.xx + sq ((s.through b).predict s.mx - s.my) at hl
    rw [eq] at hl
    exact (by decide : ¬ (0 : Rat) ≤ -1) hl
  · exact Rat.div_mul_cancel (by assumption)

theorem excess (rs : List Row) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs) (l : Line) :
    loss rs l = (summary rs).mse + (sq (l.predict (summary rs).mx - (summary rs).my) +
      (summary rs).xx * sq (l.slope - (summary rs).slope)) := by
  rw [loss_formula rs pos]
  have := normal rs ok pos
  unfold Summary.mse sq
  grind

theorem minimum (rs : List Row) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs) :
    loss rs (summary rs).fit = (summary rs).mse ∧ Best rs (summary rs).fit := by
  have eq : loss rs (summary rs).fit = (summary rs).mse := by
    rw [excess rs ok pos]
    simp only [Summary.fit, Summary.through, Line.predict, sq]
    grind
  refine ⟨eq, fun l => ?_⟩
  rw [eq, excess rs ok pos l]
  have hx : 0 ≤ (summary rs).xx := variance_nonnegative rs ok pos Row.x
  have h := Rat.add_nonneg (sq_nonneg (l.predict (summary rs).mx - (summary rs).my))
    (Rat.mul_nonneg hx (sq_nonneg (l.slope - (summary rs).slope)))
  simpa only [Rat.add_zero] using Rat.add_le_add_left (c := (summary rs).mse) |>.mpr h

private theorem sum_zero (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 0) :
    a = 0 ∧ b = 0 := by
  have le := Rat.add_le_add_left (c := a) |>.mpr hb
  rw [Rat.add_zero, h] at le
  have az := Rat.le_antisymm le ha
  rw [az,Rat.zero_add] at h
  exact ⟨az,h⟩

private theorem squares (rs : List Row) (ok : ∀ r ∈ rs, 0 ≤ r.w) (c : Rat) :
    0 ≤ weighted rs (fun r => sq (r.x - c)) ∧
    (weighted rs (fun r => sq (r.x - c)) = 0 ↔
      ∀ r ∈ rs, r.w ≠ 0 → r.x = c) := by
  induction rs with
  | nil => simp [weighted]
  | cons r rs ih =>
    obtain ⟨le,iff⟩ := ih (fun t h => ok t (by simp [h]))
    have head := Rat.mul_nonneg (ok r (by simp)) (sq_nonneg (r.x-c))
    refine ⟨Rat.add_nonneg head le,?_⟩
    change r.w * sq (r.x-c) + weighted rs _ = 0 ↔ _
    constructor
    · intro h
      obtain ⟨a,b⟩ := sum_zero _ _ head le h
      simp only [sq,Rat.mul_eq_zero,or_self] at a
      have := iff.mp b
      simp only [List.mem_cons]
      grind
    · intro h
      have a : r.w * sq (r.x-c) = 0 := by
        specialize h r (by simp)
        unfold sq
        grind
      rw [a, Rat.zero_add, iff]
      exact fun t ht => h t (by simp [ht])

theorem singular_iff (rs : List Row) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs) :
    (summary rs).xx = 0 ↔ ∀ r ∈ rs, r.w ≠ 0 → r.x = (summary rs).mx := by
  rw [← (squares rs ok (summary rs).mx).2]
  change expectation rs (fun r => sq (r.x - (summary rs).mx)) = 0 ↔ _
  rw [expectation_exact, mean]
  constructor
  · intro h
    exact (Rat.div_mul_cancel (a := weighted rs (fun r => sq (r.x - (summary rs).mx)))
      (Rat.ne_of_lt pos).symm).symm.trans (by rw [h,Rat.zero_mul])
  · intro h
    rw [h,Rat.div_def,Rat.zero_mul]

/-- All minimizers pass through the means. Only a constant predictor on
    the positive support leaves a free slope. -/
theorem best_iff (rs : List Row) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs) (l : Line) :
    Best rs l ↔ l = (summary rs).through l.slope ∧
      ((summary rs).xx = 0 ∨ l.slope = (summary rs).slope) := by
  obtain ⟨val,opt⟩ := minimum rs ok pos
  have eq : Best rs l ↔ loss rs l = (summary rs).mse := by
    rw [← val]
    exact ⟨fun h => Rat.le_antisymm (h _) (opt _), fun h other => h.symm ▸ opt other⟩
  rw [eq,excess rs ok pos]
  constructor
  · intro h
    have zero := Rat.add_left_cancel (summary rs).mse (h.trans (Rat.add_zero _).symm)
    have hx : 0 ≤ (summary rs).xx := variance_nonnegative rs ok pos Row.x
    have both := sum_zero _ _ (sq_nonneg _) (Rat.mul_nonneg hx (sq_nonneg _)) zero
    simp only [sq,Rat.mul_eq_zero,or_self] at both
    cases l
    simp only [Summary.through,Line.predict] at *
    constructor
    · congr 1; grind
    · grind
  · rintro ⟨h,axis⟩
    have through := congrArg Line.intercept h
    simp only [Summary.through] at through
    unfold sq Line.predict
    grind

inductive Query where
  | slope
  | intercept
  | predict (x : Option Rat)
  | residual (x y : Option Rat)
  | mse
  | rss
  | rsquared

def Query.observe (s : Summary) (l : Line) (error : Rat) : Query → Option Rat
  | .slope => some l.slope
  | .intercept => some l.intercept
  | .predict x => x.map l.predict
  | .residual x y => x.bind fun t => y.map fun v => v - l.predict t
  | .mse => some error
  | .rss => some (s.weight * error)
  | .rsquared => if s.yy = 0 then none else some (1 - error/s.yy)

/-- A result must be defined and identical on every global minimizer. -/
def Query.denotes (rs : List Row) (q : Query) (z : Rat) : Prop :=
  (∃ l, Best rs l) ∧ ∀ l, Best rs l → q.observe (summary rs) l (loss rs l) = some z

def Query.answer (s : Summary) (q : Query) : Option Rat :=
  let v := q.observe s s.fit s.mse
  if s.xx = 0 ∧ v ≠ q.observe s (s.through 1) s.mse then none else v

private theorem two_lines (s : Summary) (q : Query) (z b : Rat)
    (h0 : q.observe s (s.through 0) s.mse = some z)
    (h1 : q.observe s (s.through 1) s.mse = some z) :
    q.observe s (s.through b) s.mse = some z := by
  cases q with
  | predict t => cases t <;> simp_all [Query.observe,Summary.through,Line.predict] <;> grind
  | residual t y => cases t <;> cases y <;>
      simp_all [Query.observe,Summary.through,Line.predict] <;> grind
  | intercept | slope => simp only [Summary.through, Query.observe, Option.some.injEq] at *; grind
  | _ => exact h0

theorem Query.correct (rs : List Row) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs)
    (q : Query) (z : Rat) : q.answer (summary rs) = some z ↔ q.denotes rs z := by
  let s := summary rs
  obtain ⟨val,opt⟩ := minimum rs ok pos
  have cost (l : Line) (h : Best rs l) : loss rs l = s.mse :=
    (Rat.le_antisymm (h _) (opt _)).trans val
  change q.answer s = some z ↔ _
  unfold answer
  dsimp only
  constructor
  · intro h
    refine ⟨⟨_,opt⟩, fun l hl => ?_⟩
    rw [cost l hl]
    obtain ⟨line,axis⟩ := (best_iff rs ok pos l).mp hl
    change l = s.through l.slope at line
    change s.xx = 0 ∨ l.slope = s.slope at axis
    split at h
    · contradiction
    · rename_i good
      rcases axis with flat|fixed
      · have first : s.fit = s.through 0 := by simp [Summary.fit,Summary.slope,flat]
        have same : q.observe s s.fit s.mse = q.observe s (s.through 1) s.mse :=
          Classical.byContradiction fun ne => good ⟨flat,ne⟩
        rw [line]
        exact two_lines s q z _ (first ▸ h) (same.symm.trans h)
      · rw [line,fixed]
        exact h
  · rintro ⟨_,h⟩
    have first := h _ opt
    rw [val] at first
    split
    · rename_i bad
      have second : Best rs (s.through 1) := (best_iff rs ok pos _).mpr ⟨rfl,.inl bad.1⟩
      have v := h _ second
      rw [cost _ second] at v
      exact False.elim (bad.2 (first.trans v.symm))
    · exact first

/-- The direct reading evaluates the original residuals at the fitted
    line. In a singular design it also evaluates a second minimizer. -/
def Query.read (rs : List Row) (q : Query) : Option Rat :=
  let s := summary rs
  let value := q.observe s s.fit (loss rs s.fit)
  if s.xx = 0 then
    let l := s.through 1
    if value = q.observe s l (loss rs l) then value else none
  else value

theorem Query.read_exact (rs : List Row) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs)
    (q : Query) : q.read rs = q.answer (summary rs) := by
  obtain ⟨val,opt⟩ := minimum rs ok pos
  simp only [read,answer,val]
  split
  · rename_i flat
    have second : Best rs ((summary rs).through 1) :=
      (best_iff rs ok pos _).mpr ⟨rfl,.inl flat⟩
    rw [(Rat.le_antisymm (second _) (opt _)).trans val]
    grind
  · grind

def reading (ws xs ys : Column) (qs : List Query) :=
  match align ws xs ys with
  | none => []
  | some rs => if 0 < mass rs then qs.map (Query.read rs) else []

def solve (ws xs ys : Column) (qs : List Query) :=
  match rows ws xs ys with
  | none => []
  | some rs => if 0 < mass rs then qs.map (Query.answer (compute rs)) else []

theorem exact (ws xs ys : Column) (qs : List Query) :
    reading ws xs ys qs = solve ws xs ys qs := by
  rw [reading,aligned,solve]
  cases h : rows ws xs ys with
  | none => rfl
  | some rs =>
    dsimp only
    split
    · rename_i pos
      rw [← summary_exact rs pos,
        show Query.read rs = Query.answer (summary rs) from
          funext (Query.read_exact rs (rows_nonnegative _ _ _ _ h) pos)]
    · rfl

def denotes (ws xs ys : Column) (qs : List Query) (z : Rat) :=
  ∃ rs, align ws xs ys = some rs ∧ 0 < mass rs ∧ ∃ q ∈ qs, q.denotes rs z

theorem identified (ws xs ys : Column) (qs : List Query) (z : Rat) :
    some z ∈ reading ws xs ys qs ↔ denotes ws xs ys qs z := by
  rw [reading,denotes,aligned]
  cases h : rows ws xs ys with
  | none => simp
  | some rs =>
    have ok := rows_nonnegative _ _ _ _ h
    by_cases pos : 0 < mass rs
    · simp [pos,List.mem_map,Query.read_exact rs ok pos,Query.correct rs ok pos]
    · simp [pos]

theorem rsquared_bounds (rs : List Row) (ok : ∀ r ∈ rs, 0 ≤ r.w) (pos : 0 < mass rs)
    (z : Rat) (h : Query.rsquared.answer (summary rs) = some z) :
    0 ≤ z ∧ z ≤ 1 := by
  obtain ⟨_,best⟩ := minimum rs ok pos
  have observed := ((Query.correct _ ok pos _ _).mp h).2 _ best
  simp only [Query.observe] at observed
  split at observed
  · contradiction
  · rename_i nz
    cases observed
    have vy := Rat.lt_of_le_of_ne (variance_nonnegative rs ok pos Row.y) (Ne.symm nz)
    have upper := best ((summary rs).through 0)
    rw [loss_formula rs pos ((summary rs).through 0)] at upper
    have eq : ((summary rs).through 0).predict (summary rs).mx = (summary rs).my := by
      simp [Summary.through,Line.predict,Rat.add_zero,Rat.sub_eq_add_neg]
    rw [eq] at upper
    simp only [Summary.through,sq,Rat.sub_self,Rat.zero_mul,Rat.mul_zero,Rat.add_zero,
      Rat.sub_eq_add_neg,Rat.neg_zero] at upper
    have frac : loss rs (summary rs).fit / (summary rs).yy ≤ 1 := by
      apply Rat.le_of_mul_le_mul_right _ (show 0 < (summary rs).yy from vy)
      rw [Rat.div_mul_cancel nz, Rat.one_mul]
      exact upper
    have nn : 0 ≤ loss rs (summary rs).fit / (summary rs).yy :=
      Rat.mul_nonneg (loss_nonnegative rs ok pos _) (Rat.le_of_lt (Rat.inv_pos.mpr vy))
    refine ⟨(Rat.le_iff_sub_nonneg _ _).mp frac, (Rat.le_iff_sub_nonneg _ _).mpr ?_⟩
    rwa [show ∀ x : Rat, 1 - (1 - x) = x from by intro; grind]

end Problema.Regression
