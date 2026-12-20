import Problema.Fractions

namespace Problema.Moment

/-- Each row is one outcome in the joint space. -/
structure Row where
  w : Rat
  x : Rat
  y : Rat

abbrev Column := List (Option Rat)

inductive Query where
  | expectation (x : Column)
  | variance (x : Column)
  | covariance (x y : Column)

/-- A missing measurement is harmless only on a null outcome. -/
def observation (w x y : Option Rat) : Option Row := do
  let v ← w
  if v < 0 then none
  else if v = 0 then some ⟨0,0,0⟩
  else return ⟨v, ← x, ← y⟩

/-- Reference pairing checks lengths before taking a zip. -/
def align (ws xs ys : Column) :=
  if ws.length = xs.length ∧ ws.length = ys.length then
    (ws.zip (xs.zip ys)).mapM fun (w,x,y) => observation w x y
  else none

def rows : Column → Column → Column → Option (List Row)
  | [], [], [] => some []
  | w::ws, x::xs, y::ys => do
    let r ← observation w x y
    return r :: (← rows ws xs ys)
  | _, _, _ => none

theorem aligned (ws xs ys : Column) : align ws xs ys = rows ws xs ys := by
  induction ws generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp [align,rows]
  | cons w ws ih =>
    cases xs <;> cases ys <;> simp [align,rows]
    rename_i x xs y ys
    rw [← ih,align]
    split <;> simp [*]

def weighted (rs : List Row) (f : Row → Rat) := (rs.map fun r => r.w * f r).sum
def mass (rs : List Row) := (rs.map Row.w).sum
def mean (rs : List Row) (f : Row → Rat) := weighted rs f / mass rs

/-- Direct reading first normalizes each weight into a probability. -/
def expectation (rs : List Row) (f : Row → Rat) :=
  (rs.map fun r => (r.w / mass rs) * f r).sum

theorem expectation_exact (rs : List Row) (f : Row → Rat) :
    expectation rs f = mean rs f := by
  unfold expectation mean weighted
  generalize mass rs = t
  simp only [Rat.div_def]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    grind

/-- Population covariance, with the original weights normalized by their total. -/
def centered (rs : List Row) (f g : Row → Rat) :=
  expectation rs (fun r => (f r - expectation rs f) * (g r - expectation rs g))

theorem linear (rs : List Row) (f g : Row → Rat) (a b : Rat) :
    mean rs (fun r => a * f r + b * g r) = a * mean rs f + b * mean rs g := by
  have h : weighted rs (fun r => a * f r + b * g r) = a * weighted rs f + b * weighted rs g := by
    induction rs with
    | nil => simp [weighted,Rat.add_zero]
    | cons r rs ih =>
      simp only [weighted,List.map_cons,List.sum_cons] at ih ⊢
      grind
  unfold mean
  rw [h]
  simp only [Rat.div_def]
  grind

theorem constant (rs : List Row) (pos : 0 < mass rs) (c : Rat) :
    mean rs (fun _ => c) = c := by
  have h : weighted rs (fun _ => c) = c * mass rs := by
    clear pos
    induction rs with
    | nil => simp [weighted,mass]
    | cons r rs ih =>
      simp only [weighted,mass,List.map_cons,List.sum_cons] at ih ⊢
      grind
  rw [mean,h,Rat.mul_div_cancel (Rat.ne_of_lt pos).symm]

theorem raw_product (rs : List Row) (pos : 0 < mass rs) (f g : Row → Rat) :
    centered rs f g = mean rs (fun r => f r * g r) - mean rs f * mean rs g := by
  have expand : (fun r => (f r - mean rs f) * (g r - mean rs g)) =
      (fun r => 1 * (1 * (f r * g r) + (-mean rs f) * g r) +
        (-mean rs g) * (1 * f r + (-1) * mean rs f)) := by
    funext r
    grind
  simp only [centered,expectation_exact]
  rw [expand, linear rs (fun r => 1 * (f r * g r) + (-mean rs f) * g r)
      (fun r => 1 * f r + (-1) * mean rs f) 1 (-mean rs g),
    linear rs (fun r => f r * g r) g 1 (-mean rs f),
    linear rs f (fun _ => mean rs f) 1 (-1), constant rs pos]
  grind

theorem symmetric (rs : List Row) (f g : Row → Rat) :
    centered rs f g = centered rs g f := by
  unfold centered
  congr 1
  funext r
  exact Rat.mul_comm _ _

theorem variance_nonnegative (rs : List Row) (ok : ∀ r ∈ rs, 0 ≤ r.w)
    (pos : 0 < mass rs) (f : Row → Rat) : 0 ≤ centered rs f f := by
  have sq (x : Rat) : 0 ≤ x*x := by
    rcases Rat.nonneg_total x with h|h
    · exact Rat.mul_nonneg h h
    · simpa only [Rat.neg_mul,Rat.mul_neg,Rat.neg_neg] using Rat.mul_nonneg h h
  have aux (c : Rat) : 0 ≤ weighted rs (fun r => (f r-c)*(f r-c)) := by
    clear pos
    induction rs with
    | nil => exact Rat.le_refl
    | cons r rs ih =>
      exact Rat.add_nonneg (Rat.mul_nonneg (ok _ (by simp)) (sq _))
        (ih fun t h => ok t (by simp [h]))
  simp only [centered,expectation_exact]
  exact Rat.mul_nonneg (aux _) (Rat.le_of_lt (Rat.inv_pos.mpr pos))

def evaluate (data : Option (List Row)) (stat : List Row → Rat) : Option Rat :=
  data.bind fun rs => if 0 < mass rs then some (stat rs) else none

def Query.read (ws : Column) : Query → Option Rat
  | .expectation x => evaluate (align ws x x) (fun rs => Moment.expectation rs Row.x)
  | .variance x => evaluate (align ws x x) (fun rs => centered rs Row.x Row.x)
  | .covariance x y => evaluate (align ws x y) (fun rs => centered rs Row.x Row.y)

def product (rs : List Row) (f g : Row → Rat) :=
  mean rs (fun r => f r * g r) - mean rs f * mean rs g

def Query.eval (ws : Column) : Query → Option Rat
  | .expectation x => evaluate (rows ws x x) (fun rs => mean rs Row.x)
  | .variance x => evaluate (rows ws x x) (fun rs => product rs Row.x Row.x)
  | .covariance x y => evaluate (rows ws x y) (fun rs => product rs Row.x Row.y)

private theorem centered_exact (data : Option (List Row)) (f g : Row → Rat) :
    evaluate data (fun rs => centered rs f g) = evaluate data (fun rs => product rs f g) := by
  cases data with
  | none => rfl
  | some rs =>
    simp only [evaluate,Option.bind_some,product]
    split
    · rw [raw_product _ (by assumption)]
    · rfl

theorem Query.correct (ws : Column) (q : Query) : q.read ws = q.eval ws := by
  cases q <;> simp only [read,eval,aligned,centered_exact,expectation_exact]

theorem rows_nonnegative (ws xs ys : Column) (rs : List Row) (h : rows ws xs ys = some rs) :
    ∀ r ∈ rs, 0 ≤ r.w := by
  induction ws generalizing xs ys rs with
  | nil => cases xs <;> cases ys <;> simp_all [rows]
  | cons w ws ih =>
    cases xs <;> cases ys <;> simp only [rows,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h <;> try contradiction
    obtain ⟨r, hr, tail, ht, rfl⟩ := h
    have head : 0 ≤ r.w := by
      simp only [observation,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hr
      obtain ⟨v, _, hr⟩ := hr
      split at hr
      · contradiction
      · rename_i hn
        split at hr
        · cases hr; exact Rat.le_refl
        · simp only [Option.bind_eq_some_iff,Option.some.injEq] at hr
          obtain ⟨_,_,_,_,rfl⟩ := hr
          exact Rat.not_lt.mp hn
    simp only [List.mem_cons]
    exact fun s hs => hs.elim (fun eq => eq ▸ head) (ih _ _ tail ht s)

theorem variance_bound (ws xs : Column) (v : Rat) (h : Query.eval ws (.variance xs) = some v) :
    0 ≤ v := by
  rw [← Query.correct,Query.read,aligned,evaluate,Option.bind_eq_some_iff] at h
  obtain ⟨rs,hr,h⟩ := h
  split at h
  · cases h
    exact variance_nonnegative rs (rows_nonnegative _ _ _ _ hr) (by assumption) _
  · contradiction

def reading (ws : Column) (qs : List Query) := qs.map (Query.read ws)
def solve (ws : Column) (qs : List Query) := qs.map (Query.eval ws)

theorem exact (ws : Column) (qs : List Query) : reading ws qs = solve ws qs := by
  rw [reading, solve, show Query.read ws = Query.eval ws from funext (Query.correct ws)]

end Problema.Moment
