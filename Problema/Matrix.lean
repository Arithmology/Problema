import Problema.Standard

namespace Problema.Matrix

abbrev Table (m n : Nat) := Fin m → Fin n → Rat

section
variable {m n k l : Nat}

def sum (f : Fin n → Rat) := (List.ofFn f).sum

def unit (n : Nat) : Table n n := fun i j => if i = j then 1 else 0
def mul (a : Table m n) (b : Table n k) : Table m k :=
  fun i j => sum fun t => a i t * b t j
def scale (x : Rat) (a : Table m n) : Table m n := fun i j => x * a i j

private theorem sum_succ (f : Fin (n+1) → Rat) :
    sum f = f 0 + sum (fun i => f i.succ) := by
  simp only [sum, List.ofFn_succ, List.sum_cons]

private theorem sum_zero (n : Nat) : sum (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, ih, Rat.zero_add]

private theorem sum_add (f g : Fin n → Rat) :
    sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => simp [sum, Rat.zero_add]
  | succ n ih => rw [sum_succ, sum_succ f, sum_succ g, ih]; grind

private theorem sum_swap (f : Fin m → Fin n → Rat) :
    sum (fun i => sum (f i)) = sum (fun j => sum (fun i => f i j)) := by
  induction m with
  | zero => simpa [sum] using (sum_zero n).symm
  | succ m ih =>
    rw [sum_succ, ih (fun i => f i.succ)]
    simp only [sum_succ (n := m), sum_add]

private theorem sum_mul (f : Fin n → Rat) (x : Rat) :
    sum f * x = sum (fun i => f i * x) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum_succ, Rat.add_mul, ih, sum_succ]

private theorem mul_sum (x : Rat) (f : Fin n → Rat) :
    x * sum f = sum (fun i => x * f i) := by
  rw [Rat.mul_comm, sum_mul]
  simp only [Rat.mul_comm _ x]

theorem associative (a : Table m n) (b : Table n k) (c : Table k l) :
    mul (mul a b) c = mul a (mul b c) := by
  funext i j
  simp only [mul, sum_mul, mul_sum, Rat.mul_assoc]
  apply sum_swap

private theorem sum_unit (i : Fin n) (f : Fin n → Rat) :
    sum (fun t => unit n i t * f t) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [sum_succ]
    cases i using Fin.cases with
    | zero => simp [unit, Ne.symm (Fin.succ_ne_zero _), sum_zero, Rat.add_zero]
    | succ i => simpa [unit, Fin.succ_ne_zero, Rat.zero_add] using ih i (fun j => f j.succ)

theorem left_unit (a : Table m n) : mul (unit m) a = a := by
  funext i j
  exact sum_unit i (fun t => a t j)

theorem right_unit (a : Table m n) : mul a (unit n) = a := by
  funext i j
  unfold mul
  rw [← sum_unit j (a i)]
  simp only [unit, Rat.mul_comm (a i _), eq_comm (b := j)]

def power (a : Table n n) : Nat → Table n n
  | 0 => unit n
  | e+1 => mul (power a e) a

theorem power_add (a : Table n n) (x y : Nat) :
    power a (x+y) = mul (power a x) (power a y) := by
  induction y with
  | zero => rw [Nat.add_zero, power, right_unit]
  | succ y ih => rw [Nat.add_succ, power, ih, associative, power]

/-- Materialize products once so a composed expression reuses their entries. -/
abbrev Rows (m n : Nat) := Vector (Vector Rat n) m

def tabulate (a : Table m n) : Rows m n := Vector.ofFn fun i => Vector.ofFn (a i)
def lookup (rows : Rows m n) : Table m n := fun i j => rows[i.val][j.val]

theorem tabulate_exact (a : Table m n) : lookup (tabulate a) = a := by
  funext i j
  simp [lookup, tabulate]

def product (a : Table m n) (b : Table n k) : Rows m k :=
  tabulate fun i j => (List.ofFn fun t => a i t * b t j).foldl (· + ·) 0

theorem product_exact (a : Table m n) (b : Table n k) : mul a b = lookup (product a b) := by
  rw [product, tabulate_exact]
  funext i j
  exact List.sum_eq_foldl

/-- Binary powering over exact products. -/
def fast (a : Table n n) (e : Nat) : Rows n n :=
  if h : e = 0 then tabulate (unit n)
  else
    let half := lookup (fast a (e / 2))
    let square := product half half
    if e % 2 = 0 then square else product (lookup square) a
termination_by e
decreasing_by omega

theorem fast_exact (a : Table n n) (e : Nat) : power a e = lookup (fast a e) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rw [fast]
    split
    · subst e; rw [tabulate_exact, power]
    · dsimp only
      split <;> simp only [← ih (e/2) (by omega), ← product_exact, ← power_add]
      · exact congrArg (power a) (by omega)
      · rw [← power]; exact congrArg (power a) (by omega)

/-- First-row cofactor expansion for orders at most three. -/
def det : {n : Nat} → n ≤ 3 → Table n n → Rat
  | 0, _, _ => 1
  | 1, _, a => a 0 0
  | 2, _, a => a 0 0 * a 1 1 - a 0 1 * a 1 0
  | 3, _, a =>
    a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) -
    a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0) +
    a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0)
  | _+4, h, _ => by omega

private def pair (x y : Rat) (i : Fin 2) := if i.val = 0 then x else y
private def triple (x y z : Rat) (i : Fin 3) :=
  if i.val = 0 then x else if i.val = 1 then y else z

def adj : {n : Nat} → n ≤ 3 → Table n n → Table n n
  | 0, _, _ => unit 0
  | 1, _, _ => unit 1
  | 2, _, a => fun i j =>
    pair (pair (a 1 1) (-a 0 1) j) (pair (-a 1 0) (a 0 0) j) i
  | 3, _, a => fun i j =>
    triple
      (triple (a 1 1*a 2 2-a 1 2*a 2 1) (a 0 2*a 2 1-a 0 1*a 2 2)
        (a 0 1*a 1 2-a 0 2*a 1 1) j)
      (triple (a 1 2*a 2 0-a 1 0*a 2 2) (a 0 0*a 2 2-a 0 2*a 2 0)
        (a 0 2*a 1 0-a 0 0*a 1 2) j)
      (triple (a 1 0*a 2 1-a 1 1*a 2 0) (a 0 1*a 2 0-a 0 0*a 2 1)
        (a 0 0*a 1 1-a 0 1*a 1 0) j) i
  | _+4, h, _ => by omega

theorem det_unit (h : n ≤ 3) : det h (unit n) = 1 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide +kernel +revert

theorem det_mul (h : n ≤ 3) (a b : Table n n) :
    det h (mul a b) = det h a * det h b := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    simp [det, mul, sum, List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> grind

theorem adjugate (h : n ≤ 3) (a : Table n n) :
    mul a (adj h a) = scale (det h a) (unit n) ∧
    mul (adj h a) a = scale (det h a) (unit n) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    simp [funext_iff, Fin.forall_fin_succ, mul, sum, List.ofFn_succ, adj, det,
      pair, triple, scale, unit, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> grind

def IsInverse (a b : Table n n) := mul a b = unit n ∧ mul b a = unit n

theorem inverse_unique {a b c : Table n n} (hb : IsInverse a b) (hc : IsInverse a c) :
    b = c := by
  rw [← right_unit b, ← hc.1, ← associative, hb.2, left_unit]

theorem nonsingular (h : n ≤ 3) {a b : Table n n} (hb : mul a b = unit n) :
    det h a ≠ 0 := by
  intro hz
  have hd := det_mul h a b
  rw [hb, det_unit, hz, Rat.zero_mul] at hd
  contradiction

def invert (h : n ≤ 3) (a : Table n n) : Option (Table n n) :=
  if det h a = 0 then none else some (scale (det h a)⁻¹ (adj h a))

private theorem scale_mul (x : Rat) (a : Table m n) (b : Table n k) :
    mul (scale x a) b = scale x (mul a b) := by
  funext i j
  simp only [scale, mul, mul_sum, Rat.mul_assoc]

private theorem mul_scale (x : Rat) (a : Table m n) (b : Table n k) :
    mul a (scale x b) = scale x (mul a b) := by
  funext i j
  simp only [scale, mul, mul_sum, ← Rat.mul_assoc, Rat.mul_comm _ x]

theorem inverse_iff (h : n ≤ 3) (a b : Table n n) :
    invert h a = some b ↔ IsInverse a b := by
  unfold invert
  split
  · exact ⟨by simp, fun hb => absurd (by assumption) (nonsingular h hb.1)⟩
  · rename_i hn
    have hg : IsInverse a (scale (det h a)⁻¹ (adj h a)) := by
      unfold IsInverse
      rw [mul_scale, scale_mul, (adjugate h a).1, (adjugate h a).2]
      simp only [and_self]
      funext i j
      simp only [scale, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hn, Rat.one_mul]
    exact ⟨fun hb => Option.some.inj hb ▸ hg, fun hb => congrArg some (inverse_unique hg hb)⟩

theorem singular_iff (h : n ≤ 3) (a : Table n n) :
    det h a = 0 ↔ ¬ ∃ b, IsInverse a b := by
  simp only [← inverse_iff h, invert]
  split <;> simp [*]

open Classical in
noncomputable def inverse (a : Table n n) : Option (Table n n) :=
  if h : ∃ b, IsInverse a b then some (Classical.choose h) else none

theorem inverse_exact (h : n ≤ 3) (a : Table n n) :
    inverse a = invert h a := by
  unfold inverse
  split
  · rename_i he
    exact ((inverse_iff h _ _).mpr (Classical.choose_spec he)).symm
  · rename_i he
    rw [invert, ite_eq_left ((singular_iff h a).mpr he)]

/-- The diagonal expansion avoids constructing minors. -/
def diagonal : {n : Nat} → n ≤ 3 → Table n n → Rat
  | 0, _, _ => 1
  | 1, _, a => a 0 0
  | 2, _, a => a 0 0*a 1 1 - a 1 0*a 0 1
  | 3, _, a =>
    a 0 0*a 1 1*a 2 2 + a 0 1*a 1 2*a 2 0 + a 0 2*a 1 0*a 2 1 -
    (a 0 2*a 1 1*a 2 0 + a 0 1*a 1 0*a 2 2 + a 0 0*a 1 2*a 2 1)
  | _+4, h, _ => by omega

theorem diagonal_exact (h : n ≤ 3) (a : Table n n) : det h a = diagonal h a := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp only [det, diagonal] <;> grind

/-- A literal is defined only when all entries are defined and its shape is exact. -/
def literal (m n : Nat) (xs : List (List (Option Rat))) : Option (Table m n) := do
  let ys : List (List Rat) ← xs.mapM fun row => row.mapM id
  if h : ys.length = m ∧ ∀ r ∈ ys, r.length = n then
    some fun i j =>
      have hi : i.val < ys.length := h.1.symm ▸ i.isLt
      have hj : j.val < List.length ys[i.val] := by
        rw [h.2 _ (List.getElem_mem hi)]
        exact j.isLt
      ys[i.val][j.val]
  else none

end

inductive Expr : Nat → Nat → Type where
  | literal (m n : Nat) (xs : List (List (Option Rat))) : Expr m n
  | unit (n : Nat) : Expr n n
  | add (a b : Expr m n) : Expr m n
  | sub (a b : Expr m n) : Expr m n
  | scale (x : Option Rat) (a : Expr m n) : Expr m n
  | transpose (a : Expr m n) : Expr n m
  | mul (a : Expr m n) (b : Expr n k) : Expr m k
  | power (a : Expr n n) (e : Nat) : Expr n n
  | inverse (a : Expr n n) (h : n ≤ 3) : Expr n n

noncomputable def Expr.read : Expr m n → Option (Table m n)
  | .literal m n xs => Matrix.literal m n xs
  | .unit n => some (Matrix.unit n)
  | .add a b => do
    let x ← a.read
    let y ← b.read
    return fun i j => x i j + y i j
  | .sub a b => do
    let x ← a.read
    let y ← b.read
    return fun i j => x i j - y i j
  | .scale x a => do return Matrix.scale (← x) (← a.read)
  | .transpose a => do
    let x ← a.read
    return fun i j => x j i
  | .mul a b => do return Matrix.mul (← a.read) (← b.read)
  | .power a e => do return Matrix.power (← a.read) e
  | .inverse a _ => a.read.bind Matrix.inverse

def Expr.eval : Expr m n → Option (Table m n)
  | .literal m n xs => Matrix.literal m n xs
  | .unit n => some (Matrix.unit n)
  | .add a b => do
    let x ← a.eval
    let y ← b.eval
    return fun i j => x i j + y i j
  | .sub a b => do
    let x ← a.eval
    let y ← b.eval
    return fun i j => x i j - y i j
  | .scale x a => do return Matrix.scale (← x) (← a.eval)
  | .transpose a => do
    let x ← a.eval
    return fun i j => x j i
  | .mul a b => do return lookup (product (← a.eval) (← b.eval))
  | .power a e => do return lookup (fast (← a.eval) e)
  | .inverse a h => do
    let x ← invert h (← a.eval)
    return lookup (tabulate x)

theorem Expr.correct (a : Expr m n) : a.read = a.eval := by
  induction a <;> simp only [read, eval, *, fast_exact, product_exact]
  rename_i n a h _
  simp only [tabulate_exact, show Matrix.inverse = invert h from funext (inverse_exact h)]
  cases a.eval <;> simp

inductive Query where
  | entry (a : Expr m n) (i : Fin m) (j : Fin n)
  | entries (a : Expr m n)
  | trace (a : Expr n n)
  | determinant (a : Expr n n) (h : n ≤ 3)

def entries (a : Table m n) : List Rat := (List.ofFn fun i => List.ofFn (a i)).flatten

noncomputable def Query.read : Query → List (Option Rat)
  | .entry a i j => [a.read.map fun x => x i j]
  | .entries a => (a.read.toList.flatMap Matrix.entries).map some
  | .trace a => [a.read.map fun x => sum fun i => x i i]
  | .determinant a h => [a.read.map (det h)]

def Query.eval : Query → List (Option Rat)
  | .entry a i j => [a.eval.map fun x => x i j]
  | .entries a => (a.eval.toList.flatMap Matrix.entries).map some
  | .trace a => [a.eval.map fun x => sum fun i => x i i]
  | .determinant a h => [a.eval.map (diagonal h)]

theorem Query.correct (q : Query) : q.read = q.eval := by
  cases q <;> simp only [read, eval, Expr.correct]
  rename_i n a h
  rw [show det h = diagonal h from funext (diagonal_exact h)]

noncomputable def reading (qs : List Query) := qs.flatMap Query.read
def solve (qs : List Query) := qs.flatMap Query.eval

theorem exact (qs : List Query) : reading qs = solve qs := by
  rw [reading, solve, show Query.read = Query.eval from funext Query.correct]

end Problema.Matrix

namespace Problema.Standard.Matrices

structure Input where
  queries : List Matrix.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Matrix.reading i.queries) i.bound

def run (i : Input) := Rationals.solve (Fraction.domain (Matrix.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Matrix.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Matrices
