import Problema.Moments

namespace Problema.Estimation

open Moment

private theorem positive_add {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have le := Rat.add_le_add_left (c := a) |>.mpr hb
  rw [Rat.add_zero] at le
  exact Rat.not_le.mp fun h => Rat.not_le.mpr ha (Rat.le_trans le h)

/-- An atom retains the mass of all samples with the same estimate. -/
structure Atom where
  value : Rat
  weight : Rat
  positive : 0 < weight

abbrev Table := List Atom

def atoms (rs : List Row) : Table :=
  rs.filterMap fun r => if h : 0 < r.w then some ⟨r.x, r.w, h⟩ else none

def integral (xs : Table) (f : Rat → Rat) :=
  (xs.map fun p => p.weight * f p.value).sum

def total (xs : Table) := integral xs (fun _ => 1)

def hit (z x : Rat) : Rat := if x = z then 1 else 0

def insert (p : Atom) : Table → Table
  | [] => [p]
  | q :: qs =>
    if p.value = q.value then
      ⟨p.value,p.weight + q.weight,positive_add p.positive (Rat.le_of_lt q.positive)⟩ :: qs
    else if p.value < q.value then p :: q :: qs
    else q :: insert p qs

def group (xs : Table) := xs.foldr insert []

theorem insert_exact (p : Atom) (xs : Table) (f : Rat → Rat) :
    integral (insert p xs) f = p.weight * f p.value + integral xs f := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [insert]
    split
    · rename_i h
      simp only [integral,List.map_cons,List.sum_cons,h,Rat.add_mul,Rat.add_assoc]
    · split
      · rfl
      · simp only [integral,List.map_cons,List.sum_cons] at ih ⊢
        rw [ih,Rat.add_left_comm]

theorem group_exact (xs : Table) (f : Rat → Rat) :
    integral (group xs) f = integral xs f := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change integral (insert p (group xs)) f = _
    rw [insert_exact,ih]
    rfl

theorem positive_total (xs : Table) : 0 < total xs ↔ xs ≠ [] := by
  induction xs with
  | nil => simp [total,integral,Rat.lt_irrefl]
  | cons p xs ih =>
    have h : 0 ≤ total xs := by
      by_cases e : xs = []
      · subst xs; exact Rat.le_refl
      · exact Rat.le_of_lt (ih.mpr e)
    change 0 < p.weight * 1 + total xs ↔ _
    rw [Rat.mul_one]
    exact ⟨fun _ => by simp, fun _ => positive_add p.positive h⟩

theorem support (xs : Table) (z : Rat) :
    0 < integral xs (hit z) ↔ z ∈ xs.map Atom.value := by
  have go : 0 ≤ integral xs (hit z) ∧ (0 < integral xs (hit z) ↔ z ∈ xs.map Atom.value) := by
    induction xs with
    | nil => simp [integral,Rat.lt_irrefl]
    | cons p xs ih =>
      change 0 ≤ p.weight * hit z p.value + integral xs (hit z) ∧
        (0 < p.weight * hit z p.value + integral xs (hit z) ↔ _)
      by_cases h : p.value = z
      · rw [hit,ite_eq_left h,Rat.mul_one]
        have pos := positive_add p.positive ih.1
        exact ⟨Rat.le_of_lt pos, fun _ => by simp [h], fun _ => pos⟩
      · rw [hit,ite_eq_right h,Rat.mul_zero,Rat.zero_add]
        simpa [Ne.symm h] using ih
  exact go.2

private theorem ordered_insert (p : Atom) (xs : Table) (h : (xs.map Atom.value).Pairwise (· < ·)) :
    ((insert p xs).map Atom.value).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insert]
  | cons q qs ih =>
    have tail := List.pairwise_cons.mp h
    rw [insert]
    split
    · rename_i eq
      simpa only [List.map_cons,eq] using h
    · split
      · rename_i lt
        refine List.pairwise_cons.mpr ⟨?_,h⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact lt
        · exact Rat.not_le.mp fun he =>
            Rat.not_le.mpr lt (Rat.le_trans (Rat.le_of_lt (tail.1 z hz)) he)
      · rename_i ne ge
        refine List.pairwise_cons.mpr ⟨?_,ih tail.2⟩
        intro z hz
        have pos := (support _ z).mpr hz
        rw [insert_exact] at pos
        by_cases eq : p.value = z
        · rw [← eq]
          exact Rat.lt_of_le_of_ne (Rat.not_lt.mp ge) (Ne.symm ne)
        · rw [hit,ite_eq_right eq,Rat.mul_zero,Rat.zero_add] at pos
          exact tail.1 z ((support _ z).mp pos)

theorem ordered (xs : Table) : ((group xs).map Atom.value).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [group]
  | cons p xs ih => exact ordered_insert p _ ih

def pair (op : Rat → Rat → Rat) (xs ys : Table) : Table :=
  xs.flatMap fun p => ys.map fun q =>
    ⟨op p.value q.value, p.weight * q.weight, Rat.mul_pos p.positive q.positive⟩

theorem independent (op : Rat → Rat → Rat) (xs ys : Table) (f : Rat → Rat) :
    integral (pair op xs ys) f =
      integral xs (fun x => integral ys (fun y => f (op x y))) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have add (a b : Table) : integral (a ++ b) f = integral a f + integral b f := by
      induction a with
      | nil => simp [integral,Rat.zero_add]
      | cons r rs step =>
        simp only [integral,List.cons_append,List.map_cons,List.sum_cons] at step ⊢
        rw [step,Rat.add_assoc]
    have one : integral (pair op [p] ys) f =
        p.weight * integral ys (fun y => f (op p.value y)) := by
      clear ih
      induction ys with
      | nil => simp [pair,integral]
      | cons r rs step =>
        simp only [integral,pair,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          List.map_cons,List.sum_cons] at step ⊢
        rw [step,Rat.mul_add,Rat.mul_assoc]
    rw [show pair op (p :: xs) ys = pair op [p] ys ++ pair op xs ys from by simp [pair],
      add,one,ih]
    rfl

def transform (g : Rat → Rat) (xs : Table) :=
  xs.map fun p => {p with value := g p.value}

theorem transform_exact (g : Rat → Rat) (xs : Table) (f : Rat → Rat) :
    integral (transform g xs) f = integral xs (fun x => f (g x)) := by
  simp [integral,transform,Function.comp_def]

/-- Binary nodes use independent samples. Dependence is specified by
    tabulating the estimate on a single joint sample space instead. -/
inductive Design where
  | sample (weights estimates : Column)
  | map (g : Rat → Rat) (d : Design)
  | join (op : Rat → Rat → Rat) (a b : Design)
  | draws (op : Rat → Rat → Rat) (n : Nat) (d : Design)
  | extreme (least : Bool) (n : Nat) (d : Design)

def Design.average (n : Nat) (d : Design) :=
  Design.map (fun x => x / (n : Rat)) (.draws (· + ·) n d)

private def copies (reduce : Table → Table) (op : Rat → Rat → Rat) (xs : Table) :
    Nat → Table
  | 0 => []
  | 1 => xs
  | n+2 => reduce (pair op (copies reduce op xs (n+1)) xs)

private theorem copies_exact (op : Rat → Rat → Rat) (xs ys : Table)
    (h : ∀ f, integral xs f = integral ys f) (n : Nat) (f : Rat → Rat) :
    integral (copies id op xs n) f = integral (copies group op ys n) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => exact h _
    | succ n =>
      rw [copies,copies,id_eq,group_exact,independent,independent,ih]
      simp only [h]

private def choose (least : Bool) (x y : Rat) := if least then min x y else max x y

private theorem delta_pos (p : Atom) (xs : Table) (k : Nat) :
    0 < (p.weight + total xs)^(k+1) - (total xs)^(k+1) := by
  have ht : 0 ≤ total xs := by
    by_cases h : xs = []
    · subst xs; exact Rat.le_refl
    · exact Rat.le_of_lt ((positive_total xs).mpr h)
  have h : total xs < p.weight + total xs := by
    simpa only [Rat.zero_add] using Rat.add_lt_add_right (c := total xs) |>.mpr p.positive
  rw [Rat.lt_sub_right_iff_add_lt, Rat.zero_add]
  induction k with
  | zero => simpa only [Nat.zero_add,Rat.pow_one] using h
  | succ k ih =>
    rw [Rat.pow_succ _ (k+1),Rat.pow_succ _ (k+1)]
    have hn : 0 ≤ (total xs)^(k+1) := by
      clear ih
      induction k with
      | zero => simpa only [Nat.zero_add,Rat.pow_one] using ht
      | succ _ step => rw [Rat.pow_succ]; exact Rat.mul_nonneg step ht
    exact Rat.not_le.mp fun he => Rat.not_le.mpr
      (Rat.mul_lt_mul_of_pos_right ih (positive_add p.positive ht))
      (Rat.le_trans he (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) hn))

-- The tail carries the unpowered and powered cumulative masses. Each bucket
-- therefore requires one new power, independent of the number of draws.
private def scan (k : Nat) : Table → Rat × Rat × Table
  | [] => (0, 0, [])
  | p :: xs =>
    let (t, u, ys) := scan k xs
    let v := (p.weight + t)^(k+1)
    (p.weight + t, v, if h : 0 < v - u then ⟨p.value, v - u, h⟩ :: ys else ys)

private theorem masses (k : Nat) (xs : Table) :
    (scan k xs).1 = total xs ∧ (scan k xs).2.1 = (total xs)^(k+1) := by
  induction xs with
  | nil => simp [scan,total,integral,Rat.pow_succ]
  | cons p xs ih =>
    change _ = p.weight * 1 + total xs ∧ _ = (p.weight * 1 + total xs)^(k+1)
    simp only [scan,ih.1,Rat.mul_one,and_self]

private theorem scan_cons (k : Nat) (p : Atom) (xs : Table) :
    (scan k (p :: xs)).2.2 =
      ⟨p.value, (p.weight + total xs)^(k+1) - (total xs)^(k+1), delta_pos p xs k⟩ ::
        (scan k xs).2.2 := by
  simp only [scan, (masses k xs).1, (masses k xs).2, dite_eq_left (delta_pos p xs k)]

private theorem scan_values (k : Nat) (xs : Table) :
    (scan k xs).2.2.map Atom.value = xs.map Atom.value := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [scan_cons,List.map_cons,List.map_cons,ih]

private theorem integral_const (xs : Table) (c : Rat) :
    integral xs (fun _ => c) = total xs * c := by
  induction xs with
  | nil => simp [total,integral]
  | cons p xs ih =>
    change p.weight * c + integral xs (fun _ => c) = (p.weight * 1 + total xs) * c
    rw [ih,Rat.mul_one,Rat.add_mul]

private theorem scan_total (k : Nat) (xs : Table) :
    total (scan k xs).2.2 = (total xs)^(k+1) := by
  induction xs with
  | nil => simp [scan,total,integral,Rat.pow_succ]
  | cons p xs ih =>
    rw [scan_cons]
    change (_ - _) * 1 + total (scan k xs).2.2 = (p.weight * 1 + total xs)^(k+1)
    rw [ih,Rat.mul_one,Rat.mul_one]
    grind

private theorem integral_agree (xs : Table) (f g : Rat → Rat)
    (eq : ∀ x ∈ xs.map Atom.value, f x = g x) : integral xs f = integral xs g := by
  unfold integral
  congr 1
  exact List.map_congr_left fun p hp => congrArg (p.weight * ·) (eq _ (List.mem_map_of_mem hp))

-- In a table ordered from the most extreme value down, a pair hits
-- the first bucket if either input does. The remaining pairs use the tail.
private theorem join_scan (least : Bool) (k : Nat) (xs : Table)
    (sorted : (xs.map Atom.value).Pairwise (fun x y => choose least x y = x ∧ choose least y x = x))
    (f : Rat → Rat) :
    integral (scan k xs).2.2 (fun x => integral xs (fun y => f (choose least x y))) =
      integral (scan (k+1) xs).2.2 f := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have head : integral (p :: xs) (fun y => f (choose least p.value y)) =
        (p.weight + total xs) * f p.value := by
      rw [integral_agree _ _ (fun _ => f p.value),integral_const]
      · change (p.weight * 1 + total xs) * _ = _; rw [Rat.mul_one]
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simp [choose,Rat.min_def,Rat.max_def]
      · rw [(first y hy).1]
    have tail : integral (scan k xs).2.2
        (fun x => integral (p :: xs) (fun y => f (choose least x y))) =
        (total xs)^(k+1) * (p.weight * f p.value) + integral (scan (k+1) xs).2.2 f := by
      rw [← ih rest, ← scan_total k xs, ← integral_const]
      let g := fun x => integral xs (fun y => f (choose least x y))
      rw [integral_agree _ _ (fun x => p.weight * f p.value + g x)]
      · generalize (scan k xs).2.2 = ys
        clear first rest head ih sorted
        induction ys with
        | nil => simp [integral,Rat.add_zero]
        | cons a ys step =>
          simp only [integral,List.map_cons,List.sum_cons,g,Rat.mul_add] at step ⊢
          rw [step]
          grind
      intro x hx
      rw [scan_values] at hx
      change p.weight * f (choose least x p.value) + g x = _
      rw [(first x hx).2]
    rw [scan_cons,scan_cons]
    change (_ - _) * integral (p :: xs) (fun y => f (choose least p.value y)) +
      integral (scan k xs).2.2 (fun x => integral (p :: xs) (fun y => f (choose least x y))) = (_ - _) * f p.value + integral (scan (k+1) xs).2.2 f
    rw [head,tail,Rat.pow_succ _ (k+1),Rat.pow_succ _ (k+1)]
    grind

private theorem scan_exact (least : Bool) (k : Nat) (xs : Table)
    (sorted : (xs.map Atom.value).Pairwise (fun x y => choose least x y = x ∧ choose least y x = x))
    (f : Rat → Rat) :
    integral (copies id (choose least) xs (k+1)) f = integral (scan k xs).2.2 f := by
  induction k generalizing f with
  | zero =>
    rw [copies]
    clear sorted
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      rw [scan_cons]
      change p.weight * f p.value + integral xs f = (_ - _) * f p.value + integral (scan 0 xs).2.2 f
      rw [ih,Rat.pow_one,Rat.pow_one]
      grind
  | succ k ih =>
    rw [copies, id_eq, independent, ih, join_scan least k xs sorted]

private def extrema (least : Bool) (n : Nat) (xs : Table) : Table :=
  match n with
  | 0 => []
  | k+1 => if least then (scan k xs).2.2 else (scan k xs.reverse).2.2.reverse

private theorem integral_reverse (xs : Table) (f : Rat → Rat) :
    integral xs.reverse f = integral xs f := by
  unfold integral
  rw [List.map_reverse]
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [List.map_cons,List.reverse_cons,List.sum_append,List.sum_cons,
      List.sum_nil,ih,Rat.add_zero,Rat.add_comm]

private theorem extrema_exact (least : Bool) (n : Nat) (xs ys : Table)
    (sorted : (ys.map Atom.value).Pairwise (· < ·))
    (eq : ∀ f, integral xs f = integral ys f) (f : Rat → Rat) :
    integral (copies id (choose least) xs n) f = integral (extrema least n ys) f := by
  cases n with
  | zero => rfl
  | succ k =>
    have transfer (zs : Table) (hz : ∀ g, integral ys g = integral zs g) :
        integral (copies id (choose least) xs (k+1)) f =
        integral (copies id (choose least) zs (k+1)) f :=
      (copies_exact _ _ _ (fun g => (eq g).trans (hz g)) _ _).trans
        (copies_exact _ zs zs (fun _ => rfl) _ _).symm
    cases least
    · rw [transfer ys.reverse (fun g => (integral_reverse ys g).symm), extrema, ite_eq_right (by decide),integral_reverse]
      apply scan_exact
      rw [List.map_reverse,List.pairwise_reverse]
      exact sorted.imp fun h => by simp [choose,Rat.max_def,Rat.le_of_lt h,Rat.not_le.mpr h]
    · rw [transfer ys (fun _ => rfl),extrema,ite_eq_left rfl]
      exact scan_exact _ _ _ (sorted.imp fun h => by
        simp [choose,Rat.min_def,Rat.le_of_lt h,Rat.not_le.mpr h]) _

def Design.samples : Design → Table
  | .sample ws xs => atoms ((align ws xs xs).getD [])
  | .map g d => transform g d.samples
  | .join op a b => pair op a.samples b.samples
  | .draws op n d => copies id op d.samples n
  | .extreme least n d => copies id (choose least) d.samples n

def Design.run : Design → Table
  | .sample ws xs => group (atoms ((rows ws xs xs).getD []))
  | .map g d => group (transform g d.run)
  | .join op a b => group (pair op a.run b.run)
  | .draws op n d => copies group op d.run n
  | .extreme least n d => extrema least n d.run

theorem Design.ordered_support (d : Design) : (d.run.map Atom.value).Pairwise (· < ·) := by
  induction d with
  | sample | join | map => exact ordered _
  | extreme least n d ih =>
    cases n with
    | zero => simp [run,extrema]
    | succ k => cases least <;> simpa [run,extrema,List.map_reverse,scan_values] using ih
  | draws op n d ih =>
    cases n with
    | zero => simp [run,copies]
    | succ n =>
      cases n with
      | zero => exact ih
      | succ => exact ordered _

/-- Grouping after every operation preserves the expectation numerator
    of every statistic on the full ordered sample space. -/
theorem Design.preserve (d : Design) (f : Rat → Rat) :
    integral d.samples f = integral d.run f := by
  induction d generalizing f with
  | sample ws xs => rw [samples,run,aligned,group_exact]
  | map g d ih => rw [samples,run,group_exact,transform_exact,transform_exact,ih]
  | join op a b l r =>
    rw [samples,run,group_exact,independent,independent,l]
    simp only [r]
  | draws op n d ih => exact copies_exact op _ _ ih n f
  | extreme least n d ih => exact extrema_exact least n _ _ d.ordered_support ih f

theorem Design.reachable (d : Design) (v : Rat) :
    v ∈ d.run.map Atom.value ↔ v ∈ d.samples.map Atom.value := by
  rw [← support,← support,d.preserve]

inductive Query where
  | support
  | mass (x : Option Rat)
  | cdf (x : Option Rat)
  | expectation
  | variance
  | bias (target : Option Rat)
  | mse (target : Option Rat)
  | mae (target : Option Rat)

def average (xs : Table) (f : Rat → Rat) := integral xs f / total xs

def Query.answers (xs : Table) (values : List Rat) : Query → List (Option Rat)
  | .support => values.map some
  | .mass x => [x.map fun z => average xs (hit z)]
  | .cdf x => [x.map fun z => average xs (fun t => if t ≤ z then 1 else 0)]
  | .expectation => [some (average xs id)]
  | .variance =>
    let m := average xs id
    [some (average xs (fun t => (t-m)*(t-m)))]
  | .bias target => [target.map fun z => average xs id - z]
  | .mse target => [target.map fun z => average xs (fun t => (t-z)*(t-z))]
  | .mae target => [target.map fun z => average xs (fun t => Rat.abs (t-z))]

def answers (xs : Table) (values : List Rat) (qs : List Query) :=
  if 0 < total xs then qs.flatMap (Query.answers xs values) else []

/-- Independently deduplicate and sort the full ordered sample space for
    presentation. The solver instead combines weights while constructing it. -/
def Design.outcomes (d : Design) : List Rat :=
  (Fraction.domain ((d.samples.map Atom.value).map some)).values.mergeSort
    (fun x y => decide (x ≤ y))

theorem Design.outcomes_eq (d : Design) : d.outcomes = d.run.map Atom.value := by
  let xs := Fraction.domain ((d.samples.map Atom.value).map some)
  let cmp := fun x y : Rat => decide (x ≤ y)
  have sorted : d.outcomes.Pairwise (· ≤ ·) := by
    have trans : ∀ a b c, cmp a b → cmp b c → cmp a c := by
      simp only [cmp,decide_eq_true_eq]
      exact fun _ _ _ => Rat.le_trans
    have total : ∀ a b, (cmp a b || cmp b a) = true := by
      simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => Rat.le_total
    simpa only [outcomes,xs,cmp,decide_eq_true_eq] using List.pairwise_mergeSort trans total xs.values
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => Rat.le_antisymm) sorted
    (d.ordered_support.imp Rat.le_of_lt) ?_
  refine (List.mergeSort_perm xs.values cmp).trans ?_
  apply (List.perm_ext_iff_of_nodup xs.distinct (d.ordered_support.imp Rat.ne_of_lt)).mpr
  intro z
  rw [xs.mem,d.reachable]
  change some z ∈ (d.samples.map Atom.value).map some ↔ _
  simp

def reading (d : Design) (qs : List Query) := answers d.samples d.outcomes qs
def solve (d : Design) (qs : List Query) := answers d.run (d.run.map Atom.value) qs

theorem exact (d : Design) (qs : List Query) : reading d qs = solve d qs := by
  have eq : Query.answers d.samples (d.run.map Atom.value) =
      Query.answers d.run (d.run.map Atom.value) := by
    funext q
    cases q <;> simp only [Query.answers,average,total,d.preserve]
  have wt : total d.samples = total d.run := d.preserve _
  rw [reading,d.outcomes_eq,solve,answers,answers,eq,wt]

def denotes (d : Design) (qs : List Query) (z : Rat) :=
  some z ∈ answers d.samples (d.samples.map Atom.value) qs

theorem identified (d : Design) (qs : List Query) (z : Rat) :
    some z ∈ reading d qs ↔ denotes d qs z := by
  unfold reading denotes answers
  rw [d.outcomes_eq]
  split
  · simp only [List.mem_flatMap]
    apply exists_congr
    intro q
    have h := d.reachable z
    simp only [List.mem_map] at h
    cases q <;> simp [Query.answers,h]
  · rfl

/-- Squared-error risk decomposes into variance and squared bias. -/
theorem bias_variance (xs : Table) (valid : xs ≠ []) (z : Rat) :
    average xs (fun x => (x-z)*(x-z)) =
    average xs (fun x => (x-average xs id)*(x-average xs id)) +
      (average xs id-z)*(average xs id-z) := by
  have expand (c : Rat) : integral xs (fun x => (x-c)*(x-c)) =
      integral xs (fun x => x*x) - 2*c*integral xs id + c*c*total xs := by
    clear valid
    unfold total integral
    induction xs with
    | nil => simp only [List.map_nil,List.sum_nil]; grind
    | cons p xs ih =>
      simp only [List.map_cons,List.sum_cons,id_eq] at ih ⊢
      grind
  have h := Rat.mul_inv_cancel _ (Rat.ne_of_lt ((positive_total xs).mpr valid)).symm
  unfold average
  rw [expand,expand]
  simp only [Rat.div_def]
  grind

end Problema.Estimation
