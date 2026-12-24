import Problema.Exact

/-!
Linear systems over any field with decidable equality. Elimination, the
parametrization of all solutions and rank–nullity use only the field laws.
-/

set_option linter.unusedSectionVars false

namespace Problema.Elimination

open Lean.Grind

structure Row (F : Type) where
  coeff : List F
  rhs : F

section
variable {F : Type} [Field F] [DecidableEq F]

local notation "Vec" => List F
local notation "Row" => Row F

private theorem zero_add' (a : F) : 0 + a = a := by grind
private theorem zero_mul' (a : F) : 0 * a = 0 := by grind
private theorem mul_comm' (a b : F) : a * b = b * a := by grind
private theorem div_mul_cancel' {a b : F} (h : b ≠ 0) : a / b * b = a := by
  rw [Field.div_eq_mul_inv]; have := Field.mul_inv_cancel h; grind
private theorem mul_div_cancel' {a b : F} (h : b ≠ 0) : a * b / b = a := by
  rw [Field.div_eq_mul_inv]; have := Field.mul_inv_cancel h; grind
private theorem mul_eq_zero' {a b : F} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact .inl ha
    · have := Field.mul_inv_cancel ha
      exact .inr (by grind)
  · rintro (h | h) <;> rw [h] <;> grind
private theorem add_zero' (a : F) : a + 0 = a := by grind
private theorem mul_zero' (a : F) : a * 0 = 0 := by grind

attribute [local simp] zero_add' zero_mul' add_zero' mul_zero'

def dot : Vec → Vec → F
  | a :: as, x :: xs => a * x + dot as xs
  | _, _ => 0

/-- t = 1 gives the input system, t = 0 its homogeneous system.
    Coefficient rows are zero-padded or truncated to the stated width. -/
def Fits (n : Nat) (rs : List Row) (t : F) (x : Vec) : Prop :=
  x.length = n ∧ ∀ r ∈ rs, dot r.coeff x = r.rhs * t

/-- Column i depends on its predecessors precisely when a null vector has
    coordinate i equal to one and all later coordinates zero. -/
def Free (n : Nat) (rs : List Row) (i : Nat) : Prop :=
  ∃ x, Fits n rs 0 x ∧ x[i]? = some 1 ∧ x.drop (i+1) = List.replicate (n-i-1) 0

def Assigned (n : Nat) (rs : List Row) (u x : Vec) : Prop :=
  ∀ i, Free n rs i → x.getD i 0 = u.getD i 0

private def subtract (c : F) : Vec → Vec → Vec
  | xs, [] => xs
  | [], y :: ys => -c*y :: subtract c [] ys
  | x :: xs, y :: ys => (x-c*y) :: subtract c xs ys

private theorem dot_subtract (c : F) (u v x : Vec) :
    dot (subtract c u v) x = dot u x - c * dot v x := by
  induction v generalizing u x with
  | nil => simp [subtract, dot]; grind
  | cons a v ih =>
    cases u <;> cases x <;> simp only [subtract, dot, ih] <;> grind

private theorem dot_cons (v : Vec) (z : F) (x : Vec) :
    dot v (z :: x) = v.headD 0 * z + dot v.tail x := by
  cases v <;> simp [dot]

private theorem dot_zero (v : Vec) (n : Nat) :
    dot v (List.replicate n 0) = 0 := by
  induction n generalizing v with
  | zero => cases v <;> rfl
  | succ n ih => simp [List.replicate_succ, dot_cons, ih]

def pivot (rs : List Row) : Option Row :=
  rs.find? fun r => r.coeff.headD 0 != 0

def Row.recover (p : Row) (t : F) (x : Vec) : F :=
  (p.rhs * t - dot p.coeff.tail x) / p.coeff.headD 0

def reduce (p : Option Row) (r : Row) : Row :=
  match p with
  | none => ⟨r.coeff.tail, r.rhs⟩
  | some a =>
    if r.coeff.headD 0 = 0 then ⟨r.coeff.tail, r.rhs⟩ else
    let c := r.coeff.headD 0 / a.coeff.headD 0
    ⟨subtract c r.coeff.tail a.coeff.tail, r.rhs - c * a.rhs⟩

private theorem recover_iff (p : Row) (h : p.coeff.headD 0 ≠ 0) (t z : F) (x : Vec) :
    dot p.coeff (z :: x) = p.rhs * t ↔ z = p.recover t x := by
  rw [dot_cons, Row.recover]
  constructor
  · intro e
    rw [show p.rhs * t - dot p.coeff.tail x = z * p.coeff.headD 0 by grind,
      mul_div_cancel' h]
  · intro e
    rw [e, mul_comm', div_mul_cancel' h]
    grind

private theorem reduce_iff (p r : Row) (h : p.coeff.headD 0 ≠ 0) (t z : F) (x : Vec)
    (hp : dot p.coeff (z :: x) = p.rhs * t) :
    dot r.coeff (z :: x) = r.rhs * t ↔
      dot (reduce (some p) r).coeff x = (reduce (some p) r).rhs * t := by
  rw [dot_cons] at hp ⊢
  simp only [reduce]
  split
  · grind
  · rw [dot_subtract]
    have := div_mul_cancel' (a := r.coeff.headD 0) h
    grind

/-- A pivot eliminates exactly one coordinate. A zero column leaves it arbitrary. -/
theorem elimination (n : Nat) (rs : List Row) (t z : F) (x : Vec) :
    Fits (n+1) rs t (z :: x) ↔
      Fits n (rs.map (reduce (pivot rs))) t x ∧
        ∀ p, pivot rs = some p → z = p.recover t x := by
  simp only [Fits, List.length_cons, Nat.succ.injEq, List.forall_mem_map]
  cases h : pivot rs with
  | none =>
    have zero : ∀ r ∈ rs, r.coeff.headD 0 = 0 := by
      simpa [pivot, List.find?_eq_none] using h
    simp +contextual only [dot_cons, zero, reduce, zero_mul', zero_add']
    simp
  | some p =>
    have mem : p ∈ rs := List.mem_of_find?_eq_some h
    have nz : p.coeff.headD 0 ≠ 0 := by simpa using List.find?_some (show
      rs.find? (fun r => r.coeff.headD 0 != 0) = some p from h)
    simp only [Option.some.injEq, forall_eq', ← recover_iff p nz]
    constructor
    · rintro ⟨len, all⟩
      exact ⟨⟨len, fun r hr => (reduce_iff p r nz t z x (all p mem)).mp (all r hr)⟩, all p mem⟩
    · rintro ⟨⟨len, all⟩, hp⟩
      exact ⟨len, fun r hr => (reduce_iff p r nz t z x hp).mpr (all r hr)⟩

private theorem free_first (n : Nat) (rs : List Row) :
    Free (n+1) rs 0 ↔ pivot rs = none := by
  constructor
  · rintro ⟨_ | ⟨z,x⟩, fits, first, rest⟩
    · contradiction
    simp only [List.getElem?_cons_zero, Option.some.injEq] at first
    simp at rest
    cases hp : pivot rs with
    | none => rfl
    | some p =>
      have he := (elimination n rs 0 z x).mp fits |>.2 p hp
      simp [first, rest, Row.recover, dot_zero, Field.div_eq_mul_inv] at he
      grind
  · intro hp
    refine ⟨1 :: List.replicate n 0, (elimination ..).mpr ?_, rfl, by simp⟩
    simp [hp, Fits, dot_zero]

private theorem free_next (n : Nat) (rs : List Row) (i : Nat) :
    Free (n+1) rs (i+1) ↔ Free n (rs.map (reduce (pivot rs))) i := by
  constructor
  · rintro ⟨_ | ⟨z,x⟩, fits, first, rest⟩
    · contradiction
    exact ⟨x, ((elimination ..).mp fits).1, first, by simpa using rest⟩
  · rintro ⟨x, fits, first, rest⟩
    refine ⟨((pivot rs).map fun p => p.recover 0 x).getD 0 :: x,
      (elimination ..).mpr ⟨fits, ?_⟩, first, by simpa using rest⟩
    intro p hp
    rw [hp]
    rfl

end

inductive Form (F : Type) where
  | done (ok : Bool)
  | step (p : Option (Row F)) (next : Form F)

abbrev Column (F : Type) := List (Option F)

inductive Query (F : Type) where
  | rank
  | nullity
  | consistent
  | determined
  | isFree (i : Nat)
  | solution (i : Nat)
  | particular (i : Nat)
  | specified (i : Nat) (values : Column F)
  | kernel (j i : Nat)

/-- A count or indicator, or an element of the field. -/
inductive Value (F : Type) where
  | number (n : Nat)
  | element (a : F)

section
variable {F : Type} [Field F] [DecidableEq F]

local notation "Vec" => List F
local notation "Row" => Row F
local notation "Form" => Form F
local notation "Column" => Column F
local notation "Query" => Query F
attribute [local simp] zero_add' zero_mul' add_zero' mul_zero'

def compile : Nat → List Row → Form
  | 0, rs => .done (rs.all fun r => r.rhs == 0)
  | n+1, rs =>
    let p := pivot rs
    .step p (compile n (rs.map (reduce p)))

def Form.ok : Form → Bool
  | .done b => b
  | .step _ f => f.ok

def Form.mask : Form → List Bool
  | .done _ => []
  | .step p f => p.isNone :: f.mask

def Form.back : Form → F → Vec → Vec
  | .done _, _, _ => []
  | .step p f, t, u =>
    let x := f.back t u.tail
    ((p.map fun r => r.recover t x).getD (u.getD 0 0)) :: x

theorem free_iff (n : Nat) (rs : List Row) (i : Nat) :
    Free n rs i ↔ (compile n rs).mask[i]? = some true := by
  induction n generalizing rs i with
  | zero => simp [Free, Fits, compile, Form.mask]
  | succ n ih =>
    cases i with
    | zero => simp [free_first, compile, Form.mask]
    | succ i => simp [free_next, compile, Form.mask, ih]

private theorem assigned_cons (n : Nat) (rs : List Row) (u : Vec) (z : F) (x : Vec) :
    Assigned (n+1) rs u (z :: x) ↔
      (pivot rs = none → z = u.getD 0 0) ∧ Assigned n (rs.map (reduce (pivot rs))) u.tail x := by
  simp only [Assigned, List.getD_eq_getElem?_getD, List.getElem?_tail]
  constructor
  · intro h
    exact ⟨fun hp => h 0 ((free_first ..).mpr hp), fun i hi => h (i+1) ((free_next ..).mpr hi)⟩
  · rintro ⟨a,b⟩ (_ | i) hi
    · exact a ((free_first ..).mp hi)
    · exact b i ((free_next ..).mp hi)

/-- Every assignment to the free coordinates extends uniquely, exactly
    when the system is consistent. This also applies to every null vector. -/
theorem parametrization (n : Nat) (rs : List Row) (t : F) (u x : Vec) :
    Fits n rs t x ∧ Assigned n rs u x ↔
      ((compile n rs).ok = true ∨ t = 0) ∧ x = (compile n rs).back t u := by
  induction n generalizing rs u x with
  | zero =>
    cases x with
    | nil =>
      have nil (r : Row) : dot r.coeff [] = 0 := by cases r.coeff <;> rfl
      by_cases ht : t = 0
      · simp [Fits, Assigned, Free, ht, nil, compile, Form.back]
      · simp [Fits, Assigned, Free, ht, nil, compile, Form.ok, Form.back,
          eq_comm (a := (0 : F)), mul_eq_zero']
    | cons => simp [Fits, compile, Form.back]
  | succ n ih =>
    cases x with
    | nil => simp [Fits, compile, Form.back]
    | cons z x =>
      rw [elimination, assigned_cons]
      have h := ih (rs.map (reduce (pivot rs))) u.tail x
      simp only [compile, Form.ok, Form.back, List.cons.injEq]
      cases hp : pivot rs <;> rw [hp] at h <;> simp only [Option.map_none, Option.getD_none,
        Option.map_some, Option.getD_some] <;> grind

theorem consistent_iff (n : Nat) (rs : List Row) :
    (∃ x, Fits n rs 1 x) ↔ (compile n rs).ok = true := by
  constructor
  · rintro ⟨x, h⟩
    exact ((parametrization n rs 1 x x).mp ⟨h, fun _ _ => rfl⟩).1.resolve_right (fun h => Field.zero_ne_one h.symm)
  · intro h
    exact ⟨_, ((parametrization n rs 1 [] _).mpr ⟨.inl h, rfl⟩).1⟩

def Unique (n : Nat) (rs : List Row) : Prop :=
  ∃ x, Fits n rs 1 x ∧ ∀ y, Fits n rs 1 y → y = x

def unit (j : Nat) : Vec := List.replicate j 0 ++ [1]

theorem unique_iff (n : Nat) (rs : List Row) :
    Unique n rs ↔ (compile n rs).ok = true ∧ (compile n rs).mask.count true = 0 := by
  rw [List.count_eq_zero, List.mem_iff_getElem?]
  constructor
  · rintro ⟨x, fx, uniq⟩
    have ok := (consistent_iff n rs).mp ⟨x, fx⟩
    refine ⟨ok, ?_⟩
    rintro ⟨j,hj⟩
    have h (u : Vec) : x.getD j 0 = u.getD j 0 := by
      have ⟨f, a⟩ := (parametrization n rs 1 u _).mpr ⟨.inl ok, rfl⟩
      rw [← uniq _ f]
      exact a j ((free_iff ..).mpr hj)
    have e := (h []).symm.trans (h (unit j))
    simp [unit, List.getD_eq_getElem?_getD] at e
    exact Field.zero_ne_one e
  · rintro ⟨ok, no⟩
    refine ⟨_, ((parametrization n rs 1 [] _).mpr ⟨.inl ok, rfl⟩).1, ?_⟩
    intro y fy
    exact ((parametrization n rs 1 [] y).mp
      ⟨fy, fun i hi => absurd ⟨i, (free_iff ..).mp hi⟩ no⟩).2

open Classical in
noncomputable def dependentColumns (n : Nat) (rs : List Row) : List Bool :=
  (List.range n).map fun i => decide (Free n rs i)

theorem dependencies (n : Nat) (rs : List Row) :
    dependentColumns n rs = (compile n rs).mask := by
  open Classical in
    induction n generalizing rs with
    | zero => rfl
    | succ n ih =>
      rw [dependentColumns, List.range_succ_eq_map, List.map_cons, List.map_map,
        compile, Form.mask, ← ih]
      simp [dependentColumns, Function.comp_def, free_first, free_next]
      cases pivot rs <;> rfl

noncomputable def rank (n : Nat) (rs : List Row) := (dependentColumns n rs).count false
noncomputable def nullity (n : Nat) (rs : List Row) := (dependentColumns n rs).count true

theorem rank_nullity (n : Nat) (rs : List Row) : rank n rs + nullity n rs = n := by
  have count (xs : List Bool) : xs.count false + xs.count true = xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih => cases b <;> simp <;> omega
  rw [rank, nullity, count]
  simp [dependentColumns]

private theorem dot_comm (u v : Vec) : dot u v = dot v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih => cases v <;> simp only [dot, mul_comm' a, ih]

private theorem subtract_length (c : F) (u v : Vec) (h : u.length = v.length) :
    (subtract c u v).length = u.length := by
  induction u generalizing v with
  | nil => cases v <;> first | contradiction | rfl
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v => simp [subtract, ih v (by simpa using h)]

private theorem subtract_entry (c : F) (u v : Vec) (h : u.length = v.length) (i : Nat) :
    (subtract c u v).getD i 0 = u.getD i 0 - c * v.getD i 0 := by
  induction u generalizing v i with
  | nil =>
    cases v with
    | nil => simp [subtract, List.getD_eq_getElem?_getD]; grind
    | cons => contradiction
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      cases i with
      | zero => rfl
      | succ i => exact ih v (by simpa using h) i

private theorem unit_entry (i j : Nat) : (unit j : List F).getD i 0 = if i = j then 1 else 0 := by
  induction j generalizing i with
  | zero => cases i <;> simp [unit, List.getD_eq_getElem?_getD]
  | succ j ih =>
    cases i with
    | zero => simp [unit, List.replicate_succ, List.getD_eq_getElem?_getD]
    | succ i => simpa [unit, List.replicate_succ, List.getD_eq_getElem?_getD] using ih i

/-- Add multiples of null vectors to the particular solution, one per free column. -/
def Form.expand (f : Form) (t : F) (u : Vec) : List Nat → Vec
  | [] => f.back t []
  | j :: js =>
    let x := f.expand t u js
    if f.mask[j]? = some true then subtract (-u.getD j 0) x (f.back 0 (unit j)) else x

theorem decomposition (n : Nat) (rs : List Row) (t : F) (u : Vec)
    (ok : (compile n rs).ok ∨ t = 0) :
    (compile n rs).expand t u (List.range n) = (compile n rs).back t u := by
  have step (js : List Nat) (h : js.Nodup) :
      Fits n rs t ((compile n rs).expand t u js) ∧
        ∀ i, Free n rs i → ((compile n rs).expand t u js).getD i 0 =
          if i ∈ js then u.getD i 0 else 0 := by
    induction js with
    | nil =>
      have ⟨f,a⟩ := (parametrization n rs t [] _).mpr ⟨ok,rfl⟩
      exact ⟨f, fun i hi => by simpa [Form.expand,List.getD_eq_getElem?_getD] using a i hi⟩
    | cons j js ih =>
      have ⟨no,tail⟩ := List.nodup_cons.mp h
      have ⟨f,a⟩ := ih tail
      rw [Form.expand]
      dsimp only
      split
      · have ⟨k,b⟩ := (parametrization n rs 0 (unit j) _).mpr ⟨.inr rfl,rfl⟩
        have len := f.1.trans k.1.symm
        refine ⟨⟨(subtract_length _ _ _ len).trans f.1, ?_⟩, ?_⟩
        · intro r hr
          rw [dot_comm, dot_subtract, dot_comm _ r.coeff, dot_comm _ r.coeff, f.2 r hr, k.2 r hr]
          grind
        · intro i hi
          rw [subtract_entry _ _ _ len, a i hi, b i hi, unit_entry]
          simp only [List.mem_cons]
          grind
      · rename_i hn
        refine ⟨f, fun i hi => ?_⟩
        have ne : i ≠ j := by intro e; subst i; exact hn ((free_iff ..).mp hi)
        rw [a i hi]
        simp [ne]
  have ⟨fits,assigned⟩ := step (List.range n) List.nodup_range
  refine ((parametrization ..).mp ⟨fits, fun i hi => ?_⟩).2
  obtain ⟨x,fx,e,last⟩ := hi
  have lt := (List.getElem?_eq_some_iff.mp e).choose
  rw [fx.1] at lt
  exact (assigned i ⟨x,fx,e,last⟩).trans (ite_eq_left (List.mem_range.mpr lt))

private def decode (row : Column) : Option Row := do
  let b :: as ← row.mapM id | none
  return ⟨as,b⟩

open Classical in
noncomputable def select (n : Nat) (rs : List Row) (t : F) (u : Vec) : Option Vec :=
  if h : ∃ x, Fits n rs t x ∧ Assigned n rs u x then some (Classical.choose h) else none

open Classical in
noncomputable def observe (n : Nat) (rs : List Row) : Query → Option (Value F)
  | .rank => some (.number (rank n rs))
  | .nullity => some (.number (nullity n rs))
  | .consistent => some (.number (if ∃ x, Fits n rs 1 x then 1 else 0))
  | .determined => some (.number (if Unique n rs then 1 else 0))
  | .isFree i => some (.number (if Free n rs i then 1 else 0))
  | .solution i => (if Unique n rs then (select n rs 1 []).bind (·[i]?) else none).map .element
  | .particular i => ((select n rs 1 []).bind (·[i]?)).map .element
  | .specified i us => ((us.mapM id).bind fun u => (select n rs 1 u).bind (·[i]?)).map .element
  | .kernel j i =>
    (if Free n rs j then (select n rs 0 (unit j)).bind (·[i]?) else none).map .element

def Form.entry (f : Form) (u : Vec) (i : Nat) : Option F :=
  if f.ok then (f.back 1 u)[i]? else none

def Form.lookup (f : Form) : Query → Option (Value F)
  | .rank => some (.number (f.mask.count false))
  | .nullity => some (.number (f.mask.count true))
  | .consistent => some (.number (if f.ok then 1 else 0))
  | .determined => some (.number (if f.ok ∧ f.mask.count true = 0 then 1 else 0))
  | .isFree i => some (.number (if f.mask[i]? = some true then 1 else 0))
  | .solution i => (if f.mask.count true = 0 then f.entry [] i else none).map .element
  | .particular i => (f.entry [] i).map .element
  | .specified i us => ((us.mapM id).bind fun u => f.entry u i).map .element
  | .kernel j i => (if f.mask[j]? = some true then (f.back 0 (unit j))[i]? else none).map .element

theorem select_exact (n : Nat) (rs : List Row) (t : F) (u : Vec) :
    select n rs t u = if (compile n rs).ok ∨ t = 0 then some ((compile n rs).back t u) else none := by
  unfold select
  split
  · rename_i h
    have e := (parametrization n rs t u _).mp (Classical.choose_spec h)
    rw [ite_eq_left e.1, e.2]
  · rename_i h
    exact (ite_eq_right (fun e => h ⟨_, (parametrization n rs t u _).mpr ⟨e, rfl⟩⟩)).symm

theorem observe_exact (n : Nat) (rs : List Row) (q : Query) :
    observe n rs q = (compile n rs).lookup q := by
  cases q <;> simp only [observe, Form.lookup, Form.entry, rank, nullity, dependencies,
    consistent_iff, unique_iff, free_iff, select_exact]
  all_goals
    have one : (1 : F) ≠ 0 := fun e => Field.zero_ne_one e.symm
    by_cases h : (compile n rs).ok = true <;> simp [h, one]

noncomputable def reading (n : Nat) (rows : List Column) (qs : List Query) : List (Option (Value F)) :=
  match rows.mapM decode with
  | some rs => qs.map (observe n rs)
  | none => []

def solve (n : Nat) (rows : List Column) (qs : List Query) : List (Option (Value F)) :=
  match rows.mapM decode with
  | some rs => qs.map (compile n rs).lookup
  | none => []

theorem exact (n : Nat) (rows : List Column) (qs : List Query) :
    reading n rows qs = solve n rows qs := by
  simp only [reading, solve, show ∀ rs, observe n rs = (compile n rs).lookup from
    fun rs => funext (observe_exact n rs)]

end
end Problema.Elimination
