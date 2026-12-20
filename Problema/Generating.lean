import Problema.Standard

namespace Problema.Generating

/-- An ordinary formal power series over the rationals. -/
abbrev Series := Nat → Rat

def polynomial (xs : List Rat) : Series := fun i => xs[i]?.getD 0

/-- The diagonal with n summands, empty when n = 0. -/
def diagonal (a b : Series) (n : Nat) : Rat :=
  ((List.range n).map fun i => a i * b (n-1-i)).sum

def cauchy (a b : Series) : Series := fun i => diagonal a b (i+1)

def shift (a : Series) : Series := fun i => a (i+1)

theorem diagonal_succ (a b : Series) (n : Nat) :
    diagonal a b (n+1) = a 0 * b n + diagonal (shift a) b n := by
  unfold diagonal shift
  rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
  simp only [Function.comp_def,Nat.add_sub_cancel,Nat.sub_zero,Nat.sub_sub,
    Nat.add_comm 1]

theorem diagonal_congr {a b c d : Series} {n : Nat}
    (l : ∀ i, i < n → a i = c i) (r : ∀ i, i < n → b i = d i) :
    diagonal a b n = diagonal c d n := by
  unfold diagonal
  congr 1
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  rw [l i h,r _ (by omega)]

/-- Successive substitutions into B * X = A, starting from the zero
    series. Substitution k determines every coefficient below k. -/
def iterate (a b : Series) : Nat → Series
  | 0 => fun _ => 0
  | k+1 => fun n => (a n - diagonal (shift b) (iterate a b k) n) / b 0

def quotient (a b : Series) : Series := fun n => iterate a b (n+1) n

theorem stable (a b : Series) (k n : Nat) (h : n < k) :
    iterate a b k n = quotient a b n := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [quotient,iterate,iterate]
      have eq : diagonal (shift b) (iterate a b k) n =
          diagonal (shift b) (iterate a b n) n :=
        diagonal_congr (fun _ _ => rfl) fun i hi =>
          (ih i hi k (by omega)).trans (ih i hi n hi).symm
      dsimp only
      rw [eq]

theorem quotient_at (a b : Series) (n : Nat) :
    quotient a b n = (a n - diagonal (shift b) (quotient a b) n) / b 0 := by
  have eq : diagonal (shift b) (iterate a b n) n = diagonal (shift b) (quotient a b) n :=
    diagonal_congr (fun _ _ => rfl) (stable a b n)
  rw [← eq,quotient,iterate]

/-- At every unit denominator the formal quotient exists and is unique. -/
theorem quotient_iff (a b f : Series) (h : b 0 ≠ 0) :
    cauchy b f = a ↔ f = quotient a b := by
  constructor
  · intro eq
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have d : diagonal (shift b) f n = diagonal (shift b) (quotient a b) n :=
        diagonal_congr (fun _ _ => rfl) ih
      have at_n := congrFun eq n
      rw [cauchy,diagonal_succ] at at_n
      rw [quotient_at,← d,← at_n,Rat.add_sub_cancel,Rat.mul_comm,Rat.mul_div_cancel h]
  · rintro rfl
    funext n
    rw [cauchy,diagonal_succ,quotient_at,Rat.mul_comm,Rat.div_mul_cancel h,
      Rat.sub_add_cancel]

def power (a : Series) : Nat → Series
  | 0 => polynomial [1]
  | k+1 => cauchy a (power a k)

/-- Every scalar and every operand must be defined, even under a zero
    exponent. Division requires an invertible constant term. -/
inductive Expr where
  | series (xs : List (Option Rat))
  | combine (op : Rat → Rat → Rat) (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)
  | pow (a : Expr) (k : Nat)

def Expr.interpret : Expr → Option Series
  | .series xs => (xs.mapM id).map polynomial
  | .combine op a b => do
    let x ← a.interpret
    let y ← b.interpret
    return fun i => op (x i) (y i)
  | .mul a b => do return cauchy (← a.interpret) (← b.interpret)
  | .div a b => do
    let x ← a.interpret
    let y ← b.interpret
    if y 0 = 0 then none else some (quotient x y)
  | .pow a k => do return power (← a.interpret) k

/-- The solver keeps only an initial segment. Short rows carry implicit
    trailing zeroes, so a low degree divisor uses a short dot product. -/
def table (n : Nat) (f : Series) := (List.range n).map f

def Covers (n : Nat) (xs : List Rat) (f : Series) :=
  ∀ i, i < n → polynomial xs i = f i

theorem tabulate (n : Nat) (f : Series) : Covers n (table n f) f := by
  intro i hi
  simp [polynomial,table,List.getElem?_range hi]

def dot : List Rat → List Rat → Rat
  | x :: xs, y :: ys => x*y + dot xs ys
  | _, _ => 0

theorem dot_exact (xs : List Rat) (g : Series) (n : Nat) :
    dot xs (table n g).reverse = diagonal (polynomial xs) g n := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil =>
      have zero (l : List Nat) : (l.map fun i => polynomial [] i * g (n+1-1-i)).sum = 0 := by
        induction l <;> simp_all [polynomial,Rat.zero_add]
      exact (zero _).symm
    | cons x xs =>
      have head : polynomial (x :: xs) 0 = x := rfl
      have tail : shift (polynomial (x :: xs)) = polynomial xs := rfl
      have step : (table (n+1) g).reverse = g n :: (table n g).reverse := by
        simp [table,List.range_succ]
      rw [step,dot,ih,diagonal_succ,head,tail]

def times (n : Nat) (xs ys : List Rat) :=
  let rev := (table n (polynomial ys)).reverse
  table n fun i => dot xs (rev.drop (n-(i+1)))

theorem times_exact {n : Nat} {xs ys : List Rat} {f g : Series}
    (l : Covers n xs f) (r : Covers n ys g) :
    Covers n (times n xs ys) (cauchy f g) := by
  intro i hi
  have cut : (table n (polynomial ys)).reverse.drop (n-(i+1)) =
      (table (i+1) (polynomial ys)).reverse := by
    unfold table
    rw [List.drop_reverse,List.length_map,List.length_range,Nat.sub_sub_self hi,
      ← List.map_take,List.take_range,Nat.min_eq_left hi]
  unfold times
  rw [tabulate _ _ i hi,cut,dot_exact,cauchy]
  exact diagonal_congr (fun j hj => l j (by omega)) (fun j hj => r j (by omega))

def divide (xs ys : List Rat) : Nat → List Rat
  | 0 => []
  | k+1 =>
    let prev := divide xs ys k
    (polynomial xs k - dot ys.tail prev) / polynomial ys 0 :: prev

theorem divide_exact {n : Nat} {xs ys : List Rat} {f g : Series}
    (l : Covers n xs f) (r : Covers n ys g) :
    divide xs ys n = (table n (quotient f g)).reverse := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have prev := ih (fun i hi => l i (by omega)) (fun i hi => r i (by omega))
    have step : (table (k+1) (quotient f g)).reverse =
        quotient f g k :: (table k (quotient f g)).reverse := by
      simp [table,List.range_succ]
    have tail : diagonal (polynomial ys.tail) (quotient f g) k =
        diagonal (shift g) (quotient f g) k := by
      refine diagonal_congr ?_ (fun _ _ => rfl)
      intro i hi
      simpa only [shift,polynomial,List.getElem?_tail] using r (i+1) (by omega)
    simp only [divide,prev,dot_exact,tail,step,l k (by omega),r 0 (by omega)]
    rw [quotient_at]

def raised (n : Nat) (xs : List Rat) : Nat → List Rat
  | 0 => [1]
  | k+1 => times n xs (raised n xs k)

theorem raised_exact {n : Nat} {xs : List Rat} {f : Series} (l : Covers n xs f) (k : Nat) :
    Covers n (raised n xs k) (power f k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact times_exact l ih

def Expr.compute (n : Nat) : Expr → Option (List Rat)
  | .series xs => (xs.mapM id).map (List.take n)
  | .combine op a b => do
    let x ← a.compute n
    let y ← b.compute n
    return table n fun i => op (polynomial x i) (polynomial y i)
  | .mul a b => do return times n (← a.compute n) (← b.compute n)
  | .div a b => do
    let x ← a.compute n
    let y ← b.compute n
    if polynomial y 0 = 0 then none else some (divide x y n).reverse
  | .pow a k => do return raised n (← a.compute n) k

/-- Truncating after every operation preserves all requested coefficients
    and detects exactly the undefined series. -/
theorem Expr.correct (e : Expr) (n : Nat) (pos : 0 < n) :
    Option.Rel (Covers n) (e.compute n) e.interpret := by
  induction e with
  | series xs =>
    rw [compute,interpret]
    cases xs.mapM id with
    | none => exact .none
    | some xs =>
      refine .some ?_
      intro i hi
      simp [polynomial,hi]
  | combine op a b l r =>
    rw [compute,interpret]
    generalize a.compute n = x, a.interpret = f at *
    cases l with
    | none => exact .none
    | some l =>
      generalize b.compute n = y, b.interpret = g at *
      cases r with
      | none => exact .none
      | some r =>
        refine .some ?_
        intro i hi
        rw [tabulate _ _ i hi,l i hi,r i hi]
  | mul a b l r =>
    rw [compute,interpret]
    generalize a.compute n = x, a.interpret = f at *
    cases l with
    | none => exact .none
    | some l =>
      generalize b.compute n = y, b.interpret = g at *
      cases r with
      | none => exact .none
      | some r => exact .some (times_exact l r)
  | div a b l r =>
    rw [compute,interpret]
    generalize a.compute n = x, a.interpret = f at *
    cases l with
    | none => exact .none
    | some l =>
      generalize b.compute n = y, b.interpret = g at *
      cases r with
      | none => exact .none
      | some r =>
        simp only [Option.bind_eq_bind,Option.bind,r 0 pos,divide_exact l r,List.reverse_reverse]
        split
        · exact .none
        · exact .some (tabulate _ _)
  | pow a k l =>
    rw [compute,interpret]
    generalize a.compute n = x, a.interpret = f at *
    cases l with
    | none => exact .none
    | some l => exact .some (raised_exact l k)

def reading (e : Expr) (degrees : List Nat) : List (Option Rat) :=
  degrees.map fun i => e.interpret.map (· i)

def lengthNeeded (degrees : List Nat) : Nat := (0 :: degrees).max (by simp) + 1

def solve (e : Expr) (degrees : List Nat) : List (Option Rat) :=
  let xs := e.compute (lengthNeeded degrees)
  degrees.map fun i => xs.map (fun row => polynomial row i)

theorem exact (e : Expr) (degrees : List Nat) : reading e degrees = solve e degrees := by
  unfold reading solve
  have h := e.correct (lengthNeeded degrees) (Nat.succ_pos _)
  generalize e.compute (lengthNeeded degrees) = x, e.interpret = f at *
  cases h with
  | none => rfl
  | some h =>
    apply List.map_congr_left
    intro i hi
    have lt : i < lengthNeeded degrees :=
      Nat.lt_succ_of_le (List.le_max_of_mem (List.mem_cons_of_mem 0 hi))
    exact congrArg some (h i lt).symm

end Problema.Generating

namespace Problema.Standard.GeneratingFunctions

structure Input where
  series : Generating.Expr
  degrees : List Nat
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (Generating.reading i.series i.degrees) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Generating.solve i.series i.degrees)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Generating.exact i.series i.degrees)

theorem complete : Complete reference run := composable.1

end Problema.Standard.GeneratingFunctions
