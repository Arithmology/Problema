import Problema.Standard

namespace Problema.Distribution

/-- Each positive component is a point (a = b) or a uniform segment (a < b).
    Null components may be discarded, even when their locations are missing. -/
structure Piece where
  w : Rat
  a : Rat
  b : Rat
  nonneg : 0 ≤ w
  ordered : a ≤ b

inductive Component where
  | atom (weight x : Option Rat)
  | uniform (weight lo hi : Option Rat)

def Component.check (c : Component) : Option Piece := do
  let w ← match c with
    | .atom w _ | .uniform w _ _ => w
  if hw : 0 ≤ w then
    if w = 0 then return ⟨0,0,0,Rat.le_refl,Rat.le_refl⟩
    match c with
    | .atom _ x =>
      let a ← x
      return ⟨w,a,a,hw,Rat.le_refl⟩
    | .uniform _ lo hi =>
      let a ← lo
      let b ← hi
      if h : a < b then return ⟨w,a,b,hw,Rat.le_of_lt h⟩
      else none
  else none

abbrev Law := List Piece

def total (d : Law) := (d.map Piece.w).sum

def included (closed : Bool) (x y : Rat) : Prop := x < y ∨ x = y ∧ closed = true

instance (c : Bool) (x y : Rat) : Decidable (included c x y) := by
  unfold included
  infer_instance

/-- Cumulative mass, with a choice of whether to count the endpoint. -/
def Piece.cut (r : Piece) (closed : Bool) (x : Rat) : Rat :=
  if r.a = r.b then if included closed r.a x then 1 else 0
  else (min r.b (max r.a x) - r.a) / (r.b - r.a)

def weighted (d : Law) (f : Piece → Rat) := (d.map fun r => r.w * f r).sum

def cdf (d : Law) (closed : Bool) (x : Rat) :=
  weighted d (fun r => r.cut closed x) / total d

theorem Piece.mono (r : Piece) (i j : Bool) (x y : Rat)
    (h : x < y ∨ x = y ∧ (i = true → j = true)) : r.cut i x ≤ r.cut j y := by
  unfold cut
  by_cases e : r.a = r.b
  · simp only [e,ite_true,included]
    grind
  · simp only [e,ite_false,Rat.div_def]
    apply Rat.mul_le_mul_of_nonneg_right
    · grind
    · exact Rat.le_of_lt (Rat.inv_pos.mpr
        ((Rat.lt_iff_sub_pos _ _).mp (Rat.lt_of_le_of_ne r.ordered e)))

theorem cdf_mono (d : Law) (valid : 0 < total d) (i j : Bool) (x y : Rat)
    (h : x < y ∨ x = y ∧ (i = true → j = true)) : cdf d i x ≤ cdf d j y := by
  simp only [cdf,Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (Rat.inv_pos.mpr valid))
  clear valid
  induction d with
  | nil => exact Rat.le_refl
  | cons r rs ih =>
    simp only [weighted,List.map_cons,List.sum_cons] at ih ⊢
    have := Rat.mul_le_mul_of_nonneg_left (r.mono i j x y h) r.nonneg
    grind

def ends (d : Law) := d.flatMap fun r => [r.a,r.b]

theorem below_all (d : Law) (x : Rat) (h : ∀ a ∈ ends d, x < a) : cdf d true x = 0 := by
  suffices weighted d (fun r => r.cut true x) = 0 by
    rw [cdf,this,Rat.div_def,Rat.zero_mul]
  induction d with
  | nil => rfl
  | cons r rs ih =>
    simp only [ends,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] at h
    have ha := h r.a (by simp)
    have hcut : r.cut true x = 0 := by
      have := r.ordered
      unfold Piece.cut included
      split
      · grind
      · rw [show min r.b (max r.a x) - r.a = 0 by grind,Rat.div_def,Rat.zero_mul]
    change r.w * r.cut true x + _ = 0
    rw [hcut,Rat.mul_zero,Rat.zero_add]
    exact ih fun a ha => h a (.inr (.inr ha))

theorem above_all (d : Law) (valid : 0 < total d) (x : Rat)
    (h : ∀ a ∈ ends d, a ≤ x) : cdf d true x = 1 := by
  have full : weighted d (fun r => r.cut true x) = total d := by
    clear valid
    induction d with
    | nil => rfl
    | cons r rs ih =>
      have hb := h r.b (by simp [ends])
      have hcut : r.cut true x = 1 := by
        have := r.ordered
        unfold Piece.cut included
        split
        · grind
        · rename_i e
          have nz := Rat.ne_of_gt ((Rat.lt_iff_sub_pos _ _).mp (Rat.lt_of_le_of_ne r.ordered e))
          rw [show min r.b (max r.a x) = r.b by grind,Rat.div_def,Rat.mul_inv_cancel _ nz]
      change r.w * r.cut true x + weighted rs _ = r.w + total rs
      rw [hcut,Rat.mul_one,ih fun a ha => h a (by simp [ends] at *; grind)]
  rw [cdf,full,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt valid)]

def span : List Rat → Rat × Rat
  | [] => (0,0)
  | x :: xs =>
    let (a,b) := span xs
    (min a (x-1),max b x)

theorem encloses (xs : List Rat) : ∀ x ∈ xs, (span xs).1 < x ∧ x ≤ (span xs).2 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro x h
    simp only [span]
    rcases List.mem_cons.mp h with rfl | mem
    · grind
    · have := ih x mem
      grind

theorem cdf_bounds (d : Law) (valid : 0 < total d) (i : Bool) (x : Rat) :
    0 ≤ cdf d i x ∧ cdf d i x ≤ 1 := by
  let a := min (span (ends d)).1 (x-1)
  let b := max (span (ends d)).2 x
  have ha : cdf d true a = 0 := below_all _ _ fun t h => by
    have := (encloses _ t h).1
    unfold a
    grind
  have hb : cdf d true b = 1 := above_all _ valid _ fun t h => by
    have := (encloses _ t h).2
    unfold b
    grind
  rw [← ha,← hb]
  exact ⟨cdf_mono _ valid _ _ _ _ (by unfold a; grind),
    cdf_mono _ valid _ _ _ _ (by unfold b; grind)⟩

private theorem Piece.linear (r : Piece) (a b x : Rat) (l : a ≤ x) (h : x < b)
    (u : r.a ≤ a ∨ b ≤ r.a) (v : r.b ≤ a ∨ b ≤ r.b) :
    (r.cut true x - r.cut true a) * (b-a) =
      (r.cut false b - r.cut true a) * (x-a) := by
  have := r.ordered
  unfold cut
  by_cases e : r.a = r.b
  · simp only [e,ite_true,included]
    grind
  · simp only [e,ite_false,Rat.div_def]
    rcases v with v | v
    · rw [show min r.b (max r.a x) = r.b by grind,
          show min r.b (max r.a a) = r.b by grind,
          show min r.b (max r.a b) = r.b by grind]
      grind
    · rcases u with u | u
      · rw [show min r.b (max r.a x) = x by grind,
            show min r.b (max r.a a) = a by grind,
            show min r.b (max r.a b) = b by grind]
        grind
      · rw [show min r.b (max r.a x) = r.a by grind,
            show min r.b (max r.a a) = r.a by grind,
            show min r.b (max r.a b) = r.a by grind]
        grind

/-- On each gap between breakpoints the mixed CDF is affine from
    the inclusive left endpoint to the exclusive right endpoint. -/
theorem cdf_linear (d : Law) (a b x : Rat) (l : a ≤ x) (h : x < b)
    (gap : ∀ y ∈ ends d, y ≤ a ∨ b ≤ y) :
    (cdf d true x - cdf d true a) * (b-a) =
      (cdf d false b - cdf d true a) * (x-a) := by
  simp only [cdf,Rat.div_def]
  generalize (total d)⁻¹ = s
  induction d with
  | nil => simp [weighted,Rat.sub_self]
  | cons r rs ih =>
    have head := r.linear a b x l h (gap _ (by simp [ends])) (gap _ (by simp [ends]))
    have tail := ih (fun y hy => gap y (List.mem_append_right [r.a,r.b] hy))
    simp only [weighted,List.map_cons,List.sum_cons] at tail ⊢
    grind

/-- Keep a bracket whose left end is below p and right end reaches p.
    Endpoints outside the current bracket need no CDF evaluation. -/
def narrow (F : Rat → Rat) (p : Rat) : List Rat → Rat → Rat → Rat × Rat
  | [], a, b => (a,b)
  | x :: xs, a, b =>
    if a < x ∧ x < b then
      if F x < p then narrow F p xs x b else narrow F p xs a x
    else narrow F p xs a b

private theorem narrowed (F : Rat → Rat) (p : Rat) (xs : List Rat) (a b : Rat)
    (ha : F a < p) (hb : p ≤ F b) (ab : a < b) :
    let u := (narrow F p xs a b).1
    let v := (narrow F p xs a b).2
    a ≤ u ∧ v ≤ b ∧ u < v ∧ F u < p ∧ p ≤ F v ∧ ∀ x ∈ xs, x ≤ u ∨ v ≤ x := by
  induction xs generalizing a b with
  | nil => simp [narrow,ha,hb,ab]
  | cons x xs ih =>
    simp only [narrow,List.mem_cons]
    split
    · rename_i h
      split
      · obtain ⟨l,r,lt,lo,hi,gap⟩ := ih x b ‹F x < p› hb h.2
        refine ⟨Rat.le_trans (Rat.le_of_lt h.1) l,r,lt,lo,hi,?_⟩
        intro y mem
        exact mem.elim (fun eq => by subst y; exact Or.inl l) (gap y)
      · obtain ⟨l,r,lt,lo,hi,gap⟩ := ih a x ha (Rat.not_lt.mp ‹¬ F x < p›) h.1
        refine ⟨l,Rat.le_trans r (Rat.le_of_lt h.2),lt,lo,hi,?_⟩
        intro y mem
        exact mem.elim (fun eq => by subst y; exact Or.inr r) (gap y)
    · rename_i out
      obtain ⟨l,r,lt,lo,hi,gap⟩ := ih a b ha hb ab
      refine ⟨l,r,lt,lo,hi,?_⟩
      intro y mem
      rcases mem with rfl | hy
      · by_cases h : a < y
        · exact .inr (Rat.le_trans r (Rat.not_lt.mp fun lt => out ⟨h,lt⟩))
        · exact .inl (Rat.le_trans (Rat.not_lt.mp h) l)
      · exact gap y hy

def inverse (F : Bool → Rat → Rat) (xs : List Rat) (p : Rat) :=
  let (l,h) := span xs
  let (a,b) := narrow (F true) p xs l h
  let u := F true a
  let v := F false b
  if p ≤ v then a + (p-u) * (b-a) / (v-u) else b

private theorem div_le {a b c : Rat} (h : 0 < b) : a / b ≤ c ↔ a ≤ c*b := by
  rw [← Rat.not_lt,← Rat.not_lt (a := c*b) (b := a),Rat.lt_div_iff h]

private theorem interpolate (a b u v p x : Rat) (lo : u < p) (hi : p ≤ v) :
    a + (p-u)*(b-a)/(v-u) ≤ x ↔ (p-u)*(b-a) ≤ (v-u)*(x-a) := by
  have pos : 0 < v-u := by grind
  rw [Rat.mul_comm (v-u),← div_le pos]
  grind

/-- The selected point is the lower quantile. Equality on a plateau
    always selects its first point, including at probability one. -/
theorem quantile (d : Law) (valid : 0 < total d) (p : Rat) (pos : 0 < p) (one : p ≤ 1) (x : Rat) :
    inverse (cdf d) (ends d) p ≤ x ↔ p ≤ cdf d true x := by
  obtain ⟨l,h,sp⟩ : ∃ l h, span (ends d) = (l,h) := ⟨_,_,rfl⟩
  have ext := encloses (ends d)
  rw [sp] at ext
  have low : cdf d true l < p := by
    rw [below_all _ _ (fun t ht => (ext t ht).1)]
    exact pos
  have high : p ≤ cdf d true h := by
    rw [above_all _ valid _ (fun t ht => (ext t ht).2)]
    exact one
  have lt : l < h := by
    apply Rat.not_le.mp
    intro ge
    have := cdf_mono _ valid true true h l (by grind)
    grind
  have br := narrowed (cdf d true) p (ends d) l h low high lt
  unfold inverse
  rw [sp]
  dsimp only
  generalize narrow (cdf d true) p (ends d) l h = t at br ⊢
  obtain ⟨a,b⟩ := t
  dsimp only at br
  obtain ⟨_,_,ab,lo,hi,gap⟩ := br
  dsimp only
  split
  · rename_i mid
    rw [interpolate _ _ _ _ _ _ lo mid]
    have w : 0 < b-a := by grind
    have e : 0 < cdf d false b - cdf d true a := by grind
    by_cases xl : x < a
    · have h₁ := cdf_mono _ valid true true x a (.inl xl)
      have h₂ := Rat.mul_pos (show 0 < p - cdf d true a by grind) w
      have h₃ := Rat.mul_lt_mul_of_pos_left (show x-a < 0 by grind) e
      rw [Rat.mul_zero] at h₃
      grind
    by_cases xh : x < b
    · rw [← cdf_linear _ _ _ _ (Rat.not_lt.mp xl) xh gap]
      exact ⟨fun h => by have := Rat.le_of_mul_le_mul_right h w; grind,
        fun h => Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt w)⟩
    · have h₁ := cdf_mono _ valid true true b x (by grind)
      have h₂ := Rat.mul_le_mul_of_nonneg_right
        (show p - cdf d true a ≤ cdf d false b - cdf d true a by grind) (Rat.le_of_lt w)
      have h₃ := Rat.mul_le_mul_of_nonneg_left (show b-a ≤ x-a by grind) (Rat.le_of_lt e)
      grind
  · by_cases h : x < b
    · have := cdf_mono _ valid true false x b (.inl h)
      grind
    · have := cdf_mono _ valid true true b x (by grind)
      grind

/-- The direct reading measures each event in each component and mixes
    the resulting probabilities with separately normalized weights. -/
def average (d : Law) (f : Piece → Rat) :=
  (d.map fun r => r.w / total d * f r).sum

theorem normalize (d : Law) (f : Piece → Rat) :
    average d f = weighted d f / total d := by
  unfold average weighted
  generalize total d = w
  simp only [Rat.div_def]
  induction d with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,Rat.add_mul]
    grind

def Piece.event (r : Piece) (l h : Bool) (x y : Rat) : Rat :=
  if r.a = r.b then
    if included l x r.a ∧ included h r.a y then 1 else 0
  else max 0 (min r.b y - max r.a x) / (r.b - r.a)

private theorem clipped (a b x y : Rat) (ab : a ≤ b) (xy : x ≤ y) :
    max 0 (min b y - max a x) = min b (max a y) - min b (max a x) := by
  grind

private theorem Piece.difference (r : Piece) (l h : Bool) (x y : Rat)
    (ok : x < y ∨ x = y ∧ l = true ∧ h = true) :
    r.event l h x y = r.cut h y - r.cut (!l) x := by
  unfold event cut
  by_cases e : r.a = r.b
  · simp only [e,ite_true,included]
    grind
  · simp only [e,ite_false,Rat.div_def]
    rw [clipped r.a r.b x y r.ordered (by grind)]
    grind

def interval (d : Law) (l h : Bool) (x y : Rat) :=
  if x < y ∨ x = y ∧ l = true ∧ h = true then
    cdf d h y - cdf d (!l) x
  else 0

theorem interval_exact (d : Law) (l h : Bool) (x y : Rat) :
    average d (fun r => r.event l h x y) = interval d l h x y := by
  unfold interval
  split
  · rename_i ok
    simp only [cdf,← normalize,average,Piece.difference _ _ _ _ _ ok]
    generalize total d = w
    induction d with
    | nil => simp [Rat.sub_self]
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih]
      grind
  · rename_i bad
    have empty (r : Piece) : r.event l h x y = 0 := by
      unfold Piece.event
      split
      · unfold included
        grind
      · rw [show max 0 (min r.b y - max r.a x) = 0 by grind,Rat.div_def,Rat.zero_mul]
    simp [average,empty]
    induction d with
    | nil => rfl
    | cons r rs ih => simp [ih,Rat.zero_add]

theorem interval_bounds (d : Law) (valid : 0 < total d) (l h : Bool) (x y : Rat) :
    0 ≤ interval d l h x y ∧ interval d l h x y ≤ 1 := by
  unfold interval
  split
  · have := cdf_mono d valid (!l) h x y (by grind)
    have := cdf_bounds d valid (!l) x
    have := cdf_bounds d valid h y
    grind
  · grind

/-- Assign a shared endpoint to either half, counting any atom there once. -/
theorem partition (d : Law) (l h left : Bool) (x t y : Rat) (xt : x < t) (ty : t < y) :
    interval d l h x y = interval d l left x t + interval d (!left) h t y := by
  unfold interval
  simp only [xt,ty,show x < y by grind,true_or,ite_true,Bool.not_not]
  grind

inductive Query where
  | cdf (x : Option Rat)
  | below (x : Option Rat)
  | mass (x : Option Rat)
  | interval (leftClosed rightClosed : Bool) (x y : Option Rat)
  | quantile (p : Option Rat)

def percentile (F : Bool → Rat → Rat) (xs : List Rat) (p : Rat) :=
  if 0 < p ∧ p ≤ 1 then some (inverse F xs p) else none

def direct (d : Law) (i : Bool) (x : Rat) := average d (fun r => r.cut i x)

def Query.read (d : Law) : Query → Option Rat
  | .cdf x => x.map (direct d true)
  | .below x => x.map (direct d false)
  | .mass x => x.map fun t => average d (fun r => r.event true true t t)
  | .interval l h x y => x.bind fun a => y.map fun b => average d (fun r => r.event l h a b)
  | .quantile p => p.bind (percentile (direct d) (ends d))

def Query.eval (d : Law) : Query → Option Rat
  | .cdf x => x.map (Distribution.cdf d true)
  | .below x => x.map (Distribution.cdf d false)
  | .mass x => x.map fun t => Distribution.cdf d true t - Distribution.cdf d false t
  | .interval l h x y => x.bind fun a => y.map (Distribution.interval d l h a)
  | .quantile p => p.bind (percentile (Distribution.cdf d) (ends d))

theorem direct_eq (d : Law) : direct d = cdf d := by
  funext i x
  exact normalize _ _

theorem Query.correct (d : Law) (q : Query) : q.read d = q.eval d := by
  cases q <;> simp only [read,eval,interval_exact,direct_eq]
  simp [Distribution.interval]

def answers (cs : List Component) (qs : List Query) (f : Law → Query → Option Rat) :=
  match cs.mapM Component.check with
  | none => []
  | some d => if 0 < total d then qs.map (f d) else []

def reading (cs : List Component) (qs : List Query) := answers cs qs Query.read
def solve (cs : List Component) (qs : List Query) := answers cs qs Query.eval

theorem exact (cs : List Component) (qs : List Query) : reading cs qs = solve cs qs := by
  rw [reading,solve,show Query.read = Query.eval from funext fun d => funext (Query.correct d)]

/-- The quantile relation uses only direct cumulative probabilities.
    In particular, the reference rule does not prescribe a search method. -/
def Query.denotes (d : Law) (z : Rat) (q : Query) : Prop :=
  match q with
  | .quantile p => ∃ t, p = some t ∧ 0 < t ∧ t ≤ 1 ∧ ∀ x, z ≤ x ↔ t ≤ direct d true x
  | _ => q.read d = some z

theorem Query.identified (d : Law) (valid : 0 < total d) (z : Rat) (q : Query) :
    q.read d = some z ↔ q.denotes d z := by
  cases q <;> try rfl
  rename_i p
  cases p with
  | none => simp [read,denotes]
  | some t =>
    simp only [read,denotes,Option.bind_some,Option.some.injEq,direct_eq,percentile]
    split
    · rename_i h
      have spec := Distribution.quantile d valid t h.1 h.2
      constructor
      · intro eq
        cases eq
        exact ⟨t,rfl,h.1,h.2,spec⟩
      · rintro ⟨_,rfl,_,_,other⟩
        exact congrArg some (Rat.le_antisymm ((spec z).mpr ((other z).mp Rat.le_refl))
          ((other _).mpr ((spec _).mp Rat.le_refl)))
    · simp_all

def denotes (cs : List Component) (qs : List Query) (z : Rat) :=
  ∃ d, cs.mapM Component.check = some d ∧ 0 < total d ∧ ∃ q ∈ qs, q.denotes d z

theorem identified (cs : List Component) (qs : List Query) (z : Rat) :
    some z ∈ reading cs qs ↔ denotes cs qs z := by
  unfold reading answers denotes
  cases cs.mapM Component.check with
  | none => simp
  | some d =>
    by_cases valid : 0 < total d
    · simp [valid,List.mem_map,Query.identified _ valid]
    · simp [valid]

end Problema.Distribution

namespace Problema.Standard.Distributions

structure Input where
  components : List Distribution.Component
  queries : List Distribution.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  { Rationals.values (Distribution.reading i.components i.queries) i.bound with
    rule := Distribution.denotes i.components i.queries }

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Distribution.solve i.components i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => by
    unfold reference
    rw [show Distribution.denotes i.components i.queries =
      (fun z => some z ∈ Distribution.reading i.components i.queries) from
        funext fun z => propext (Distribution.identified _ _ z).symm]
    exact Rationals.agree _ _ i.bound (Distribution.exact i.components i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Distributions
