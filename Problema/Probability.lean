import Problema.Fractions

namespace Problema.Probability

/-- Outcomes are indexed by position. Only indices present in the weight
    vector contribute, so complements are relative to the given space. -/
abbrev Event := Nat → Bool

def whole : Event := fun _ => true
def meet (a b : Event) : Event := fun i => a i && b i

def mass : List Rat → Event → Rat
  | [], _ => 0
  | w :: ws, a => (if a 0 then w else 0) + mass ws (fun i => a (i+1))

/-- Direct reading as the sum of weights at the selected indices. -/
def weight (ws : List Rat) (a : Event) :=
  (ws.zipIdx.map fun (w,i) => if a i then w else 0).sum

theorem mass_exact (ws : List Rat) (a : Event) : weight ws a = mass ws a := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [mass, ← ih]
    simp only [weight, List.zipIdx_cons', List.map_cons, List.sum_cons,
      List.map_map,Function.comp_def,Prod.map,id_eq]

theorem nonnegative (ws : List Rat) (ok : ∀ w ∈ ws, 0 ≤ w) (a : Event) :
    0 ≤ mass ws a := by
  induction ws generalizing a with
  | nil => exact Rat.le_refl
  | cons w ws ih =>
    rw [mass]
    exact Rat.add_nonneg (by split; exact ok _ (by simp); exact Rat.le_refl)
      (ih (fun v h => ok v (by simp [h])) _)

theorem additive (ws : List Rat) (a b : Event) (h : ∀ i, ¬ (a i ∧ b i)) :
    mass ws (fun i => a i || b i) = mass ws a + mass ws b := by
  induction ws generalizing a b with
  | nil => simp [mass, Rat.add_zero]
  | cons w ws ih =>
    have head : (if a 0 || b 0 then w else 0) =
        (if a 0 then w else 0) + (if b 0 then w else 0) := by
      specialize h 0
      cases ha : a 0 <;> cases hb : b 0 <;> simp_all [Rat.zero_add, Rat.add_zero]
    rw [mass,mass,mass,head,ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i => h (i+1)),
        Rat.add_assoc,Rat.add_assoc,Rat.add_left_comm (if b 0 then w else 0)]

theorem partition (ws : List Rat) (a g : Event) :
    mass ws (meet a g) + mass ws (meet (fun i => !a i) g) = mass ws g := by
  rw [← additive]
  · congr 1
    funext i
    simp only [meet]
    cases a i <;> simp
  · intro i
    simp [meet]
    grind

/-- The probability of a given g is the normalized mass within g.
    Callers require a positive conditioning mass. -/
def probability (ws : List Rat) (a g : Event) := weight ws (meet a g) / weight ws g

theorem unit_interval (ws : List Rat) (ok : ∀ w ∈ ws, 0 ≤ w)
    (a g : Event) (pos : 0 < mass ws g) :
    0 ≤ probability ws a g ∧ probability ws a g ≤ 1 := by
  rw [probability,mass_exact,mass_exact]
  refine ⟨Rat.mul_nonneg (nonnegative _ ok _) (Rat.le_of_lt (Rat.inv_pos.mpr pos)),
    Rat.le_of_mul_le_mul_right ?_ pos⟩
  rw [Rat.div_mul_cancel (Rat.ne_of_lt pos).symm, Rat.one_mul]
  have h := Rat.add_le_add_left (c := mass ws (meet a g)) |>.mpr
    (nonnegative ws ok (meet (fun i => !a i) g))
  rwa [Rat.add_zero, partition] at h

theorem normalized (ws : List Rat) (g : Event) (pos : 0 < mass ws g) :
    probability ws whole g = 1 := by
  rw [probability, mass_exact, mass_exact, show meet whole g = g from by funext i; simp [meet,whole],
      Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_lt pos).symm]

theorem conditional_additive (ws : List Rat) (a b g : Event)
    (h : ∀ i, ¬ (a i ∧ b i)) (_pos : 0 < mass ws g) :
    probability ws (fun i => a i || b i) g = probability ws a g + probability ws b g := by
  have disjoint : ∀ i, ¬ (meet a g i ∧ meet b g i) := by
    intro i
    simp [meet]
    grind
  have union : meet (fun i => a i || b i) g = fun i => meet a g i || meet b g i := by
    funext i
    simp only [meet]
    cases g i <;> simp
  simp only [probability,mass_exact,union,additive _ _ _ disjoint,Rat.div_def,Rat.add_mul]

theorem bayes (ws : List Rat) (a b : Event) (ha : 0 < mass ws a) (hb : 0 < mass ws b) :
    probability ws a b * probability ws b whole =
      probability ws b a * probability ws a whole := by
  have base (e : Event) : meet e whole = e := by funext i; simp [meet,whole]
  have flip : meet a b = meet b a := by funext i; exact Bool.and_comm _ _
  simp only [probability,mass_exact,base,flip]
  rw [Rat.div_def (mass ws b), Rat.div_def (mass ws a), ← Rat.mul_assoc, ← Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_lt hb).symm, Rat.div_mul_cancel (Rat.ne_of_lt ha).symm]

inductive Query where
  | chance (a g : Event)
  | independent (a b g : Event)

/-- Independence in the conditional space means that the joint probability
    is the product of the two marginal probabilities. -/
def Query.read (ws : List Rat) : Query → Option Rat
  | .chance a g => if 0 < weight ws g then some (probability ws a g) else none
  | .independent a b g =>
    if 0 < weight ws g then
      some (if probability ws (meet a b) g = probability ws a g * probability ws b g
        then 1 else 0)
    else none

def Query.eval (ws : List Rat) : Query → Option Rat
  | .chance a g => if 0 < mass ws g then some (mass ws (meet a g) / mass ws g) else none
  | .independent a b g =>
    if 0 < mass ws g then
      some (if mass ws (meet (meet a b) g) * mass ws g =
        mass ws (meet a g) * mass ws (meet b g) then 1 else 0)
    else none

theorem independent_iff (a b c t : Rat) (h : t ≠ 0) :
    a / t = b / t * (c / t) ↔ a * t = b * c := by
  have cancel (x : Rat) : x / t * t = x := Rat.div_mul_cancel h
  have mult : b / t * (c / t) * t * t = b * c := by
    rw [Rat.mul_assoc (b / t), cancel, Rat.mul_comm _ c, Rat.mul_assoc, cancel, Rat.mul_comm]
  constructor
  · intro eq
    rw [← mult, ← eq, cancel]
  · intro eq
    rw [← mult] at eq
    have := congrArg (fun x => x / t / t) eq
    simpa only [Rat.mul_div_cancel h] using this

theorem Query.correct (ws : List Rat) (q : Query) : q.read ws = q.eval ws := by
  cases q with
  | chance => simp only [read,eval,probability,mass_exact]
  | independent a b g =>
    simp only [read,eval,probability,mass_exact]
    split
    · rename_i h
      simp only [independent_iff _ _ _ _ (Rat.ne_of_lt h).symm]
    · rfl

/-- A missing or negative weight invalidates the entire space. An all-zero
    space has no positive conditioning event, even for an unconditional query. -/
def valid (ws : List (Option Rat)) :=
  ws.all fun w => w.any fun v => decide (0 ≤ v)

theorem valid_iff (ws : List (Option Rat)) :
    valid ws = true ↔ ∀ w ∈ ws, ∃ v, w = some v ∧ 0 ≤ v := by
  simp [valid,List.all_eq_true,Option.any_eq_true]

def reading (ws : List (Option Rat)) (qs : List Query) :=
  if none ∉ ws ∧ ∀ w ∈ ws.filterMap id, 0 ≤ w then qs.map (Query.read (ws.filterMap id)) else []

def solve (ws : List (Option Rat)) (qs : List Query) :=
  if valid ws then qs.map (Query.eval (ws.filterMap id)) else []

theorem exact (ws : List (Option Rat)) (qs : List Query) :
    reading ws qs = solve ws qs := by
  have ok : valid ws = true ↔ none ∉ ws ∧ ∀ w ∈ ws.filterMap id, 0 ≤ w := by
    rw [valid_iff]
    simp only [List.mem_filterMap, id_eq]
    constructor
    · intro h
      exact ⟨fun hn => by obtain ⟨v,hv,_⟩ := h none hn; contradiction, fun w hw => by
        obtain ⟨x,hx,rfl⟩ := hw
        obtain ⟨v,hv,h0⟩ := h _ hx
        cases hv
        exact h0⟩
    · rintro ⟨hn,h⟩ (_|w) hw
      · contradiction
      · exact ⟨w,rfl,h w ⟨some w,hw,rfl⟩⟩
  simp only [reading,solve,ok,show Query.read (ws.filterMap id) =
    Query.eval (ws.filterMap id) from funext (Query.correct _)]

/-- Every returned value, including any independence indicator, is in [0,1]. -/
theorem range (ws : List (Option Rat)) (qs : List Query) (x : Rat)
    (hx : some x ∈ solve ws qs) : 0 ≤ x ∧ x ≤ 1 := by
  rw [← exact] at hx
  unfold reading at hx
  split at hx
  · rename_i h
    obtain ⟨q,_,hq⟩ := List.mem_map.mp hx
    cases q with
    | chance a g =>
      simp only [Query.read,mass_exact] at hq
      split at hq
      · cases hq
        exact unit_interval _ h.2 a g (by assumption)
      · contradiction
    | independent a b g =>
      simp only [Query.read] at hq
      split at hq
      · split at hq <;> cases hq <;> decide
      · contradiction
  · contradiction

end Problema.Probability
