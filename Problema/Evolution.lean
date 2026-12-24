import Problema.Standard

/-!
Polynomial evolution systems with any number of unknowns and space variables.
Every equation gives the highest time derivative of one unknown. The solver
finds the power series at a chosen point. No other solution exists, and every
smooth function that solves the system has the same derivatives there.
-/

namespace Problema.Evolution

open Lean.Grind

/-- A commutative ring that contains the rationals. Examples are the rational
    and real numbers, and the smooth real functions near a point. -/
class Scalars (K : Type) extends CommRing K where
  ofRat : Rat → K
  map_one : ofRat 1 = 1
  map_add : ∀ a b, ofRat (a+b) = ofRat a + ofRat b
  map_mul : ∀ a b, ofRat (a*b) = ofRat a * ofRat b

instance : Scalars Rat := { (inferInstance : CommRing Rat) with
  ofRat := id
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl }

open Scalars (ofRat)

section
variable {K : Type} [Scalars K]

theorem ofRat_zero : ofRat 0 = (0 : K) := by
  have h := Scalars.map_add (K := K) 0 0
  rw [Rat.add_zero] at h
  grind

private theorem comm (a b : K) : a + b = b + a := by grind
private theorem assoc (a b c : K) : a + b + c = a + (b + c) := by grind
private theorem right_zero (a : K) : a + 0 = a := by grind
private theorem product_zero (a : K) : a * 0 = 0 := by grind
private theorem zero_product (a : K) : 0 * a = 0 := by grind
private theorem nothing (a : K) : ofRat 0 * a = 0 := by rw [ofRat_zero]; grind
private theorem unit (a : K) : ofRat 1 * a = a := by rw [Scalars.map_one]; grind
private theorem nest (c d : Rat) (a : K) : ofRat c * (ofRat d * a) = ofRat (c*d) * a := by
  rw [Scalars.map_mul]; grind
private theorem spread (c d : Rat) (a : K) : ofRat (c+d) * a = ofRat c * a + ofRat d * a := by
  rw [Scalars.map_add]; grind
private theorem over (c : Rat) (a b : K) : ofRat c * (a+b) = ofRat c * a + ofRat c * b := by grind
private theorem left (c : Rat) (a b : K) : ofRat c * a * b = ofRat c * (a*b) := by grind
private theorem right (c : Rat) (a b : K) : a * (ofRat c * b) = ofRat c * (a*b) := by grind
private theorem opposite (a b : K) : a + ofRat (-1) * b = 0 ↔ a = b := by
  have h := Scalars.map_add (K := K) (-1) 1
  rw [Rat.neg_add_cancel, ofRat_zero, Scalars.map_one] at h
  constructor <;> intro <;> grind
end

/-- The operations that a polynomial expression needs. -/
structure Ops (R : Type) where
  const : Rat → R
  scale : Rat → R → R
  add : R → R → R
  mul : R → R → R

def Ops.power (o : Ops R) (a : R) : Nat → R
  | 0 => o.const 1
  | k+1 => o.mul a (o.power a k)

def Ops.ring (K : Type) [Scalars K] : Ops K :=
  ⟨ofRat, fun c a => ofRat c * a, fun a b => a + b, fun a b => a * b⟩

/-- Polynomial expressions over a set of quantities. -/
inductive Expr (α : Type) where
  | const (c : Option Rat)
  | atom (a : α)
  | add (a b : Expr α)
  | sub (a b : Expr α)
  | mul (a b : Expr α)
  | pow (a : Expr α) (k : Nat)

/-- Every constant has a value and every quantity passes the test. -/
def Expr.all (p : α → Bool) : Expr α → Bool
  | const c => c.isSome
  | atom a => p a
  | add a b | sub a b | mul a b => a.all p && b.all p
  | pow a _ => a.all p

def Expr.eval (o : Ops R) (v : α → R) : Expr α → R
  | const c => o.const (c.getD 0)
  | atom a => v a
  | add a b => o.add (a.eval o v) (b.eval o v)
  | sub a b => o.add (a.eval o v) (o.scale (-1) (b.eval o v))
  | mul a b => o.mul (a.eval o v) (b.eval o v)
  | pow a k => o.power (a.eval o v) k

/-- A relation between two sets of values that every operation preserves. -/
structure Compatible (o : Ops A) (p : Ops B) (R : A → B → Prop) : Prop where
  const : ∀ c, R (o.const c) (p.const c)
  scale : ∀ c {a b}, R a b → R (o.scale c a) (p.scale c b)
  add : ∀ {a b c d}, R a c → R b d → R (o.add a b) (p.add c d)
  mul : ∀ {a b c d}, R a c → R b d → R (o.mul a b) (p.mul c d)

theorem Compatible.eval {o : Ops A} {p : Ops B} {R : A → B → Prop} (h : Compatible o p R)
    {q : α → Bool} {v : α → A} {w : α → B} (hv : ∀ a, q a = true → R (v a) (w a))
    (e : Expr α) (he : e.all q = true) : R (e.eval o v) (e.eval p w) := by
  induction e with
  | const c => exact h.const _
  | atom a => exact hv a he
  | add a b ha hb =>
    have := Bool.and_eq_true_iff.mp he
    exact h.add (ha this.1) (hb this.2)
  | sub a b ha hb =>
    have := Bool.and_eq_true_iff.mp he
    exact h.add (ha this.1) (h.scale (-1) (hb this.2))
  | mul a b ha hb =>
    have := Bool.and_eq_true_iff.mp he
    exact h.mul (ha this.1) (hb this.2)
  | pow a k ha =>
    induction k with
    | zero => exact h.const 1
    | succ k ih => exact h.mul (ha he) (ih he)

theorem Compatible.refl (o : Ops A) : Compatible o o Eq where
  const _ := rfl
  scale _ _ _ h := h ▸ rfl
  add h k := h ▸ k ▸ rfl
  mul h k := h ▸ k ▸ rfl

/-- Power series in n nested variables. The outermost index belongs to the
    first variable. -/
def Series (K : Type) : Nat → Type
  | 0 => K
  | n+1 => Nat → Series K n

namespace Series
variable {K : Type} [Scalars K]

def zero : (n : Nat) → Series K n
  | 0 => (0 : K)
  | n+1 => fun _ => zero n

def const (c : Rat) : (n : Nat) → Series K n
  | 0 => (ofRat c : K)
  | n+1 => fun
    | 0 => const c n
    | _+1 => zero n

def scale (c : Rat) : (n : Nat) → Series K n → Series K n
  | 0 => fun a : K => (ofRat c * a : K)
  | n+1 => fun a k => scale c n (a k)

def add : (n : Nat) → Series K n → Series K n → Series K n
  | 0 => fun a b : K => (a + b : K)
  | n+1 => fun a b k => add n (a k) (b k)

/-- The first k terms of a sequence. -/
def sum (n : Nat) (f : Nat → Series K n) : Nat → Series K n
  | 0 => zero n
  | k+1 => add n (sum n f k) (f k)

/-- The Cauchy product in every variable. -/
def mul : (n : Nat) → Series K n → Series K n → Series K n
  | 0 => fun a b : K => (a * b : K)
  | n+1 => fun a b k => sum n (fun i => mul n (a i) (b (k-i))) (k+1)

/-- Variable j measured from the base value c. -/
def var (c : Rat) : (n j : Nat) → Series K n
  | 0, _ => zero 0
  | n+1, 0 => fun
    | 0 => const c n
    | 1 => const 1 n
    | _+2 => zero n
  | n+1, j+1 => fun
    | 0 => var c n j
    | _+1 => zero n

/-- The formal derivative in variable j. -/
def diff : (n j : Nat) → Series K n → Series K n
  | 0, _, _ => zero 0
  | n+1, 0, a => fun k => scale (k+1 : Nat) n (a (k+1))
  | n+1, j+1, a => fun k => diff n j (a k)

/-- The value at the base point. -/
def origin : (n : Nat) → Series K n → K
  | 0, a => a
  | n+1, a => origin n (a 0)

def ops (K : Type) [Scalars K] (n : Nat) : Ops (Series K n) :=
  ⟨fun c => const c n, fun c => scale c n, add n, mul n⟩

theorem add_comm (n : Nat) (a b : Series K n) : add n a b = add n b a := by
  induction n with
  | zero => exact comm (K := K) a b
  | succ n ih => exact funext fun k => ih (a k) (b k)

theorem add_assoc (n : Nat) (a b c : Series K n) :
    add n (add n a b) c = add n a (add n b c) := by
  induction n with
  | zero => exact assoc (K := K) a b c
  | succ n ih => exact funext fun k => ih (a k) (b k) (c k)

theorem add_zero (n : Nat) (a : Series K n) : add n a (zero n) = a := by
  induction n with
  | zero => exact right_zero (K := K) a
  | succ n ih => exact funext fun k => ih (a k)

theorem zero_add (n : Nat) (a : Series K n) : add n (zero n) a = a := by
  rw [add_comm, add_zero]

theorem scale_zero (c : Rat) (n : Nat) : scale c n (zero n : Series K n) = zero n := by
  induction n with
  | zero => exact product_zero (K := K) _
  | succ n ih => exact funext fun _ => ih

theorem zero_scale (n : Nat) (a : Series K n) : scale 0 n a = zero n := by
  induction n with
  | zero => exact nothing (K := K) a
  | succ n ih => exact funext fun k => ih (a k)

theorem scale_one (n : Nat) (a : Series K n) : scale 1 n a = a := by
  induction n with
  | zero => exact unit (K := K) a
  | succ n ih => exact funext fun k => ih (a k)

theorem scale_scale (c d : Rat) (n : Nat) (a : Series K n) :
    scale c n (scale d n a) = scale (c*d) n a := by
  induction n with
  | zero => exact nest (K := K) c d a
  | succ n ih => exact funext fun k => ih (a k)

theorem add_scale (c d : Rat) (n : Nat) (a : Series K n) :
    scale (c+d) n a = add n (scale c n a) (scale d n a) := by
  induction n with
  | zero => exact spread (K := K) c d a
  | succ n ih => exact funext fun k => ih (a k)

theorem scale_add (c : Rat) (n : Nat) (a b : Series K n) :
    scale c n (add n a b) = add n (scale c n a) (scale c n b) := by
  induction n with
  | zero => exact over (K := K) c a b
  | succ n ih => exact funext fun k => ih (a k) (b k)

theorem sum_congr (n : Nat) {f g : Nat → Series K n} {k : Nat} (h : ∀ i, i < k → f i = g i) :
    sum n f k = sum n g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum, sum, ih fun i hi => h i (by omega), h k (by omega)]

theorem sum_zero (n k : Nat) : sum n (fun _ => (zero n : Series K n)) k = zero n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum, ih, add_zero]

theorem sum_succ (n : Nat) (f : Nat → Series K n) (k : Nat) :
    sum n f (k+1) = add n (f 0) (sum n (fun i => f (i+1)) k) := by
  induction k with
  | zero => rw [sum, sum, sum, zero_add, add_zero]
  | succ k ih => rw [sum, ih, sum, add_assoc]

theorem sum_add (n : Nat) (f g : Nat → Series K n) (k : Nat) :
    sum n (fun i => add n (f i) (g i)) k = add n (sum n f k) (sum n g k) := by
  induction k with
  | zero => exact (add_zero n _).symm
  | succ k ih =>
    rw [sum, ih, sum, sum, add_assoc, add_assoc, ← add_assoc n (sum n g k),
      add_comm n (sum n g k) (f k), add_assoc]

theorem scale_sum (c : Rat) (n : Nat) (f : Nat → Series K n) (k : Nat) :
    scale c n (sum n f k) = sum n (fun i => scale c n (f i)) k := by
  induction k with
  | zero => exact scale_zero c n
  | succ k ih => rw [sum, scale_add, ih, sum]

theorem zero_mul (n : Nat) (a : Series K n) : mul n (zero n) a = zero n := by
  induction n with
  | zero => exact zero_product (K := K) a
  | succ n ih =>
    funext k
    exact (sum_congr n fun i _ => ih (a (k-i))).trans (sum_zero n (k+1))

theorem mul_zero (n : Nat) (a : Series K n) : mul n a (zero n) = zero n := by
  induction n with
  | zero => exact product_zero (K := K) a
  | succ n ih =>
    funext k
    exact (sum_congr n fun i _ => ih (a i)).trans (sum_zero n (k+1))

theorem scale_mul (c : Rat) (n : Nat) (a b : Series K n) :
    mul n (scale c n a) b = scale c n (mul n a b) := by
  induction n with
  | zero => exact left (K := K) c a b
  | succ n ih =>
    funext k
    exact (sum_congr n fun i _ => ih (a i) (b (k-i))).trans (scale_sum c n _ (k+1)).symm

theorem mul_scale (c : Rat) (n : Nat) (a b : Series K n) :
    mul n a (scale c n b) = scale c n (mul n a b) := by
  induction n with
  | zero => exact right (K := K) c a b
  | succ n ih =>
    funext k
    exact (sum_congr n fun i _ => ih (a i) (b (k-i))).trans (scale_sum c n _ (k+1)).symm

theorem diff_scale (c : Rat) (n j : Nat) (a : Series K n) :
    diff n j (scale c n a) = scale c n (diff n j a) := by
  induction n generalizing j with
  | zero => exact (scale_zero c 0).symm
  | succ n ih =>
    funext k
    cases j with
    | zero => exact (scale_scale _ c n _).trans (by rw [Rat.mul_comm, ← scale_scale]; rfl)
    | succ j => exact ih j (a k)

/-- Leibniz' rule, one coefficient at a time. -/
theorem product_rule (n : Nat) (f g : Nat → Series K n) (k : Nat) :
    scale (k+1 : Nat) n (sum n (fun i => mul n (f i) (g (k+1-i))) (k+2)) =
      add n (sum n (fun i => mul n (scale (i+1 : Nat) n (f (i+1))) (g (k-i))) (k+1))
        (sum n (fun i => mul n (f i) (scale (k-i+1 : Nat) n (g (k-i+1)))) (k+1)) := by
  have split : ∀ i, i < k+2 → scale (k+1 : Nat) n (mul n (f i) (g (k+1-i))) =
      add n (scale (i : Nat) n (mul n (f i) (g (k+1-i))))
        (scale (k+1-i : Nat) n (mul n (f i) (g (k+1-i)))) := by
    intro i hi
    rw [← add_scale, ← Rat.natCast_add, Nat.add_sub_of_le (by omega)]
  rw [scale_sum, sum_congr n split, sum_add]
  refine congr (congrArg (add n) ?_) ?_
  · rw [sum_succ]
    refine (congrArg (add n · _) (zero_scale n _)).trans ((zero_add n _).trans ?_)
    refine sum_congr n fun i _ => ?_
    rw [scale_mul, Nat.add_sub_add_right]
  · rw [sum, Nat.sub_self]
    refine (congrArg (add n _) (zero_scale n _)).trans ((add_zero n _).trans ?_)
    refine sum_congr n fun i hi => ?_
    rw [mul_scale, Nat.sub_add_comm (by omega : i ≤ k)]

theorem origin_zero (n : Nat) : origin n (zero n : Series K n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem cancel (n : Nat) (a b : Series K n) :
    add n a (scale (-1) n b) = zero n ↔ a = b := by
  induction n with
  | zero => exact opposite (K := K) a b
  | succ n ih =>
    constructor
    · exact fun h => funext fun k => (ih (a k) (b k)).mp (congrFun h k)
    · exact fun h => funext fun k => (ih (a k) (b k)).mpr (congrFun h k)

end Series

/-- Finite series with rational coefficients, stored as nested lists. -/
def Poly : Nat → Type
  | 0 => Rat
  | n+1 => List (Poly n)

namespace Poly

def zero : (n : Nat) → Poly n
  | 0 => (0 : Rat)
  | _+1 => []

/-- Combine two rows. The longer one keeps its tail. -/
def merge (f : α → α → α) : List α → List α → List α
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => f x y :: merge f xs ys

/-- Long multiplication by rows. -/
def convolve (add mul : α → α → α) (zero : α) : List α → List α → List α
  | [], _ => []
  | x :: xs, ys => merge add (ys.map (mul x)) (zero :: convolve add mul zero xs ys)

def add : (n : Nat) → Poly n → Poly n → Poly n
  | 0, a, b => Rat.add a b
  | n+1, a, b => merge (add n) a b

def scale (c : Rat) : (n : Nat) → Poly n → Poly n
  | 0, a => Rat.mul c a
  | n+1, a => List.map (scale c n) a

def mul : (n : Nat) → Poly n → Poly n → Poly n
  | 0, a, b => Rat.mul a b
  | n+1, a, b => convolve (add n) (mul n) (zero n) a b

def const (c : Rat) : (n : Nat) → Poly n
  | 0 => c
  | n+1 => [const c n]

def var (c : Rat) : (n j : Nat) → Poly n
  | 0, _ => (0 : Rat)
  | n+1, 0 => [const c n, const 1 n]
  | n+1, j+1 => [var c n j]

/-- Multiply successive entries by k, k+1 and so on. -/
def weigh (n : Nat) : Nat → List (Poly n) → List (Poly n)
  | _, [] => []
  | k, a :: as => scale (k : Nat) n a :: weigh n (k+1) as

def diff : (n j : Nat) → Poly n → Poly n
  | 0, _, _ => (0 : Rat)
  | n+1, 0, a => weigh n 1 (List.tail a)
  | n+1, j+1, a => List.map (diff n j) a

def origin : (n : Nat) → Poly n → Rat
  | 0, a => a
  | _+1, [] => 0
  | n+1, a :: _ => origin n a

/-- Coefficient k of the first variable. -/
def coeff (n : Nat) : Poly (n+1) → Nat → Poly n
  | [], _ => zero n
  | a :: _, 0 => a
  | _ :: as, k+1 => coeff n as k

def isZero (a : Rat) : Bool := decide (a = 0)

def vanishes : (n : Nat) → Poly n → Bool
  | 0, a => isZero a
  | n+1, a => List.all a (vanishes n)

/-- Equal as polynomials. Trailing zeros do not matter. -/
def same (n : Nat) (a b : Poly n) : Bool := vanishes n (add n a (scale (-1) n b))

def ops (n : Nat) : Ops (Poly n) :=
  ⟨fun c => const c n, fun c => scale c n, add n, mul n⟩

theorem coeff_nil (n k : Nat) : coeff n [] k = zero n := by cases k <;> rfl

theorem coeff_beyond (n : Nat) (a : Poly (n+1)) (k : Nat) (h : List.length a ≤ k) :
    coeff n a k = zero n := by
  induction a generalizing k with
  | nil => exact coeff_nil n k
  | cons x xs ih =>
    cases k with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ k => exact ih k (Nat.le_of_succ_le_succ h)

theorem coeff_map (n : Nat) (f : Poly n → Poly n) (z : f (zero n) = zero n)
    (a : Poly (n+1)) (k : Nat) : coeff n (List.map f a) k = f (coeff n a k) := by
  induction a generalizing k with
  | nil => rw [List.map_nil, coeff_nil, z]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem scale_zero (c : Rat) (n : Nat) : scale c n (zero n) = zero n := by
  cases n with
  | zero => exact Rat.mul_zero c
  | succ n => rfl

theorem diff_zero (n j : Nat) : diff n j (zero n) = zero n := by
  cases n with
  | zero => rfl
  | succ n => cases j <;> rfl

theorem coeff_weigh (n s : Nat) (a : Poly (n+1)) (k : Nat) :
    coeff n (weigh n s a) k = scale ((s+k : Nat) : Rat) n (coeff n a k) := by
  induction a generalizing s k with
  | nil => rw [weigh, coeff_nil, scale_zero]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      refine (ih (s+1) k).trans ?_
      rw [Nat.add_assoc, Nat.add_comm 1 k]
      rfl

theorem coeff_tail (n : Nat) (a : Poly (n+1)) (k : Nat) :
    coeff n (List.tail a) k = coeff n a (k+1) := by
  cases a with
  | nil => exact (coeff_nil n k).trans (coeff_nil n (k+1)).symm
  | cons x xs => rfl

section
variable (K : Type) [Scalars K]

/-- The series with the listed coefficients. -/
def read : (n : Nat) → Poly n → Series K n
  | 0, a => (ofRat a : K)
  | n+1, a => fun k => read n (coeff n a k)

theorem read_zero (n : Nat) : read K n (zero n) = Series.zero n := by
  induction n with
  | zero => exact ofRat_zero (K := K)
  | succ n ih => exact funext fun k => (congrArg (read K n) (coeff_nil n k)).trans ih

theorem read_add (n : Nat) (a b : Poly n) :
    read K n (add n a b) = Series.add n (read K n a) (read K n b) := by
  induction n with
  | zero => exact Scalars.map_add (K := K) a b
  | succ n ih =>
    funext k
    change read K n (coeff n (merge (add n) a b) k) =
      Series.add n (read K n (coeff n a k)) (read K n (coeff n b k))
    induction a generalizing b k with
    | nil =>
      change read K n (coeff n b k) = _
      rw [coeff_nil, read_zero, Series.zero_add]
    | cons x xs step =>
      cases b with
      | nil =>
        change read K n (coeff n (x :: xs) k) = _
        rw [coeff_nil, read_zero, Series.add_zero]
      | cons y ys =>
        cases k with
        | zero => exact ih x y
        | succ k => exact step ys k

theorem read_scale (c : Rat) (n : Nat) (a : Poly n) :
    read K n (scale c n a) = Series.scale c n (read K n a) := by
  induction n with
  | zero => exact Scalars.map_mul (K := K) c a
  | succ n ih =>
    funext k
    exact (congrArg (read K n) (coeff_map n _ (scale_zero c n) a k)).trans (ih _)

theorem read_mul (n : Nat) (a b : Poly n) :
    read K n (mul n a b) = Series.mul n (read K n a) (read K n b) := by
  induction n with
  | zero => exact Scalars.map_mul (K := K) a b
  | succ n ih =>
    funext k
    change read K n (coeff n (convolve (add n) (mul n) (zero n) a b) k) =
      Series.sum n (fun i => Series.mul n (read K n (coeff n a i)) (read K n (coeff n b (k-i)))) (k+1)
    have row (x : Poly n) (ys : Poly (n+1)) (k : Nat) :
        read K n (coeff n (List.map (mul n x) ys) k) =
          Series.mul n (read K n x) (read K n (coeff n ys k)) := by
      induction ys generalizing k with
      | nil => rw [List.map_nil, coeff_nil, read_zero, Series.mul_zero]
      | cons y ys step =>
        cases k with
        | zero => exact ih x y
        | succ k => exact step k
    induction a generalizing k with
    | nil =>
      change read K n (coeff n [] k) = _
      rw [coeff_nil, read_zero]
      refine ((Series.sum_congr n fun i _ => ?_).trans (Series.sum_zero n (k+1))).symm
      rw [coeff_nil, read_zero, Series.zero_mul]
    | cons x xs step =>
      have sum := congrFun (read_add K (n+1) (List.map (mul n x) b)
        (zero n :: convolve (add n) (mul n) (zero n) xs b)) k
      refine sum.trans ?_
      rw [Series.sum_succ]
      refine congr (congrArg (Series.add n) (row x b k)) ?_
      cases k with
      | zero => exact read_zero K n
      | succ k =>
        refine (step k).trans (Series.sum_congr n fun i _ => ?_)
        rw [Nat.add_sub_add_right]
        rfl

theorem read_const (c : Rat) (n : Nat) : read K n (const c n) = Series.const c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k
    cases k with
    | zero => exact ih
    | succ k => exact (congrArg (read K n) (coeff_nil n k)).trans (read_zero K n)

theorem read_var (c : Rat) (n j : Nat) : read K n (var c n j) = Series.var c n j := by
  induction n generalizing j with
  | zero => exact ofRat_zero (K := K)
  | succ n ih =>
    funext k
    cases j with
    | zero =>
      match k with
      | 0 => exact read_const K c n
      | 1 => exact read_const K 1 n
      | k+2 => exact (congrArg (read K n) (coeff_nil n k)).trans (read_zero K n)
    | succ j =>
      cases k with
      | zero => exact ih j
      | succ k => exact (congrArg (read K n) (coeff_nil n k)).trans (read_zero K n)

theorem read_diff (n j : Nat) (a : Poly n) :
    read K n (diff n j a) = Series.diff n j (read K n a) := by
  induction n generalizing j with
  | zero => exact ofRat_zero (K := K)
  | succ n ih =>
    funext k
    cases j with
    | zero =>
      have h := (coeff_weigh n 1 (List.tail a) k).trans (congrArg _ (coeff_tail n a k))
      rw [Nat.add_comm 1 k] at h
      exact (congrArg (read K n) h).trans (read_scale K _ n _)
    | succ j =>
      exact (congrArg (read K n) (coeff_map n _ (diff_zero n j) a k)).trans (ih j _)

theorem read_origin (n : Nat) (a : Poly n) : Series.origin n (read K n a) = ofRat (origin n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases a with
    | nil =>
      refine (congrArg (Series.origin n) (read_zero K n)).trans ?_
      exact (Series.origin_zero n).trans ofRat_zero.symm
    | cons x xs => exact ih x

theorem compatible (n : Nat) :
    Compatible (ops n) (Series.ops K n) (fun a f => read K n a = f) where
  const c := read_const K c n
  scale c _ _ h := h ▸ read_scale K c n _
  add h k := h ▸ k ▸ read_add K n _ _
  mul h k := h ▸ k ▸ read_mul K n _ _

end

theorem isZero_iff (a : Rat) : isZero a = true ↔ a = 0 := decide_eq_true_iff

theorem vanishes_iff (n : Nat) (a : Poly n) :
    vanishes n a = true ↔ read Rat n a = Series.zero n := by
  induction n with
  | zero => exact isZero_iff a
  | succ n ih =>
    induction a with
    | nil => exact ⟨fun _ => read_zero Rat (n+1), fun _ => rfl⟩
    | cons x xs step =>
      refine Bool.and_eq_true_iff.trans (Iff.trans (and_congr (ih x) step) ⟨fun h => ?_, fun h => ?_⟩)
      · funext k
        cases k with
        | zero => exact h.1
        | succ k => exact congrFun h.2 k
      · exact ⟨congrFun h 0, funext fun k => congrFun h (k+1)⟩

theorem same_iff (n : Nat) (a b : Poly n) :
    same n a b = true ↔ read Rat n a = read Rat n b := by
  rw [same, vanishes_iff, read_add, read_scale, Series.cancel]

end Poly

/-- A partial derivative of one unknown. The list names the space variables
    to differentiate by, with repetition. -/
structure Jet where
  unknown : Nat
  time : Nat
  space : List Nat

inductive Symbol where
  | time
  | space (j : Nat)
  | jet (d : Jet)

/-- The initial values of an unknown and its first time derivatives, as
    polynomials in space. Their number is the order of the equation, whose
    right-hand side gives the next time derivative. -/
structure Equation where
  initial : List (Expr Nat)
  rate : Expr Symbol

/-- Right-hand sides may use only derivatives of lower order in time. -/
def Jet.known (n : Nat) (s : List Equation) (d : Jet) : Bool :=
  d.space.all (fun j => decide (j < n)) &&
    match s[d.unknown]? with
    | some e => decide (d.time < e.initial.length)
    | none => false

def Symbol.known (n : Nat) (s : List Equation) : Symbol → Bool
  | .time => true
  | .space j => decide (j < n)
  | .jet d => d.known n s

def proper (n : Nat) (s : List Equation) : Bool :=
  s.all fun e => e.initial.all (Expr.all fun j => decide (j < n)) && e.rate.all (Symbol.known n s)

theorem proper_at {n : Nat} {s : List Equation} (hs : proper n s = true) {i : Nat} {e : Equation}
    (h : s[i]? = some e) :
    (∀ (l : Nat) (p : Expr Nat), e.initial[l]? = some p → p.all (fun j => decide (j < n)) = true) ∧
      e.rate.all (Symbol.known n s) = true := by
  have := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs e (List.mem_of_getElem? h))
  exact ⟨fun l p hp => List.all_eq_true.mp this.1 p (List.mem_of_getElem? hp), this.2⟩

/-- The product (k+1)(k+2)⋯(k+l). -/
def rise (k : Nat) : Nat → Rat
  | 0 => 1
  | l+1 => rise k l * (k+l+1 : Nat)

theorem rise_ne_zero (k l : Nat) : rise k l ≠ 0 := by
  induction l with
  | zero => exact show (1 : Rat) ≠ 0 by decide
  | succ l ih =>
    intro h
    rcases Rat.mul_eq_zero.mp h with h | h
    · exact ih h
    · exact absurd (Rat.natCast_eq_zero_iff.mp h) (by omega)

section Formal
variable {K : Type} [Scalars K]

/-- Differentiate l times in the first variable. -/
def ticks (n : Nat) : Nat → Series K (n+1) → Series K (n+1)
  | 0, a => a
  | l+1, a => ticks n l (Series.diff (n+1) 0 a)

theorem ticks_at (n l : Nat) (a : Series K (n+1)) (k : Nat) :
    ticks n l a k = Series.scale (rise k l) n (a (k+l)) := by
  induction l generalizing a with
  | zero => exact (Series.scale_one n (a k)).symm
  | succ l ih =>
    refine (ih _).trans ?_
    exact Series.scale_scale _ _ n _

def Jet.of (n : Nat) (u : Nat → Series K (n+1)) (d : Jet) : Series K (n+1) :=
  d.space.foldr (fun j => Series.diff (n+1) (j+1)) (ticks n d.time (u d.unknown))

def symbol (n : Nat) (t : Rat) (x : Nat → Rat) (u : Nat → Series K (n+1)) :
    Symbol → Series K (n+1)
  | .time => Series.var t (n+1) 0
  | .space j => Series.var (x j) (n+1) (j+1)
  | .jet d => d.of n u

/-- The system holds as an identity of power series around the point (t,x). -/
def Solves (n : Nat) (t : Rat) (x : Nat → Rat) (s : List Equation)
    (u : Nat → Series K (n+1)) : Prop :=
  ∀ i e, s[i]? = some e →
    (∀ l p, e.initial[l]? = some p →
      ticks n l (u i) 0 = p.eval (Series.ops K n) (fun j => Series.var (x j) n j)) ∧
    ticks n e.initial.length (u i) = e.rate.eval (Series.ops K (n+1)) (symbol n t x u)

end Formal

/-- One row of time coefficients for each unknown. -/
abbrev Table (n : Nat) := List (List (Poly n))

def Table.row (us : Table n) (i : Nat) : List (Poly n) := (us[i]?).getD []

def Poly.ticks (n : Nat) : Nat → Poly (n+1) → Poly (n+1)
  | 0, a => a
  | l+1, a => Poly.ticks n l (Poly.diff (n+1) 0 a)

def Jet.compute (n : Nat) (us : Table n) (d : Jet) : Poly (n+1) :=
  d.space.foldr (fun j => Poly.diff (n+1) (j+1)) (Poly.ticks n d.time (us.row d.unknown))

def Symbol.compute (n : Nat) (t : Rat) (x : Nat → Rat) (us : Table n) : Symbol → Poly (n+1)
  | .time => Poly.var t (n+1) 0
  | .space j => Poly.var (x j) (n+1) (j+1)
  | .jet d => d.compute n us

/-- Coefficients of the unknown at the initial time. -/
def seeds (n : Nat) (x : Nat → Rat) : Nat → List (Expr Nat) → List (Poly n)
  | _, [] => []
  | l, p :: ps =>
    Poly.scale (1 / rise 0 l) n (p.eval (Poly.ops n) fun j => Poly.var (x j) n j) ::
      seeds n x (l+1) ps

/-- Read one more coefficient from the right-hand side. -/
def next (n : Nat) (t : Rat) (x : Nat → Rat) (us : Table n) (r : Nat) (e : Equation) : Poly n :=
  Poly.scale (1 / rise r e.initial.length) n
    (Poly.coeff n (e.rate.eval (Poly.ops (n+1)) (Symbol.compute n t x us)) r)

/-- Each step extends every row by one time coefficient. -/
def run (n : Nat) (t : Rat) (x : Nat → Rat) (s : List Equation) : Nat → Table n
  | 0 => s.map fun e => seeds n x 0 e.initial
  | r+1 =>
    let us := run n t x s r
    List.zipWith (fun e a => a ++ [next n t x us r e]) s us

section Rows
variable {n : Nat} {t : Rat} {x : Nat → Rat} {s : List Equation}

theorem seeds_length (l : Nat) (ps : List (Expr Nat)) : (seeds n x l ps).length = ps.length := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih => rw [seeds, List.length_cons, ih, List.length_cons]

theorem seeds_at (l k : Nat) (ps : List (Expr Nat)) (p : Expr Nat) (h : ps[k]? = some p) :
    Poly.coeff n (seeds n x l ps) k =
      Poly.scale (1 / rise 0 (l+k)) n (p.eval (Poly.ops n) fun j => Poly.var (x j) n j) := by
  induction ps generalizing l k with
  | nil => simp at h
  | cons q ps ih =>
    cases k with
    | zero => cases h; rfl
    | succ k => exact (ih (l+1) k h).trans (by rw [Nat.add_right_comm]; rfl)

theorem coeff_append (a : List (Poly n)) (b : Poly n) (k : Nat) (h : k < a.length) :
    Poly.coeff n (a ++ [b]) k = Poly.coeff n a k := by
  induction a generalizing k with
  | nil => simp at h
  | cons c a ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (by simpa using h)

theorem coeff_last (a : List (Poly n)) (b : Poly n) : Poly.coeff n (a ++ [b]) a.length = b := by
  induction a with
  | nil => rfl
  | cons c a ih => exact ih

theorem run_length (r : Nat) : (run n t x s r).length = s.length := by
  induction r with
  | zero => simp [run]
  | succ r ih => simp [run, ih]

theorem row_none {i : Nat} (h : s[i]? = none) (r : Nat) : (run n t x s r).row i = [] := by
  rw [Table.row, List.getElem?_eq_none (by rw [run_length]; exact List.getElem?_eq_none_iff.mp h)]
  rfl

theorem row_zero {i : Nat} {e : Equation} (h : s[i]? = some e) :
    (run n t x s 0).row i = seeds n x 0 e.initial := by
  simp [Table.row, run, h]

theorem row_succ {i : Nat} {e : Equation} (h : s[i]? = some e) (r : Nat) :
    (run n t x s (r+1)).row i = (run n t x s r).row i ++ [next n t x (run n t x s r) r e] := by
  have lt : i < (run n t x s r).length := by
    rw [run_length]
    exact (List.getElem?_eq_some_iff.mp h).1
  simp only [Table.row, run, List.getElem?_zipWith, h, List.getElem?_eq_getElem lt, Option.getD_some]

theorem row_length {i : Nat} {e : Equation} (h : s[i]? = some e) (r : Nat) :
    ((run n t x s r).row i).length = e.initial.length + r := by
  induction r with
  | zero => rw [row_zero h]; exact seeds_length 0 _
  | succ r ih => rw [row_succ h]; simp [ih, Nat.add_assoc]

/-- Later steps never change a coefficient. -/
theorem stable {i : Nat} {e : Equation} (h : s[i]? = some e) {k r q : Nat}
    (hk : k < e.initial.length + r) (hr : r ≤ q) :
    Poly.coeff n ((run n t x s q).row i) k = Poly.coeff n ((run n t x s r).row i) k := by
  induction hr with
  | refl => rfl
  | @step q hq ih =>
    have hq : r ≤ q := hq
    rw [row_succ h, coeff_append _ _ _ (by rw [row_length h]; omega), ih]

end Rows

section Agreement
variable {K : Type} [Scalars K]

/-- The first r coefficients agree. -/
def Upto (n r : Nat) (a : Poly (n+1)) (f : Series K (n+1)) : Prop :=
  ∀ k, k < r → Poly.read K n (Poly.coeff n a k) = f k

theorem Upto.of_read {n : Nat} (r : Nat) {a : Poly (n+1)} {f : Series K (n+1)}
    (h : Poly.read K (n+1) a = f) : Upto n r a f := fun k _ => congrFun h k

theorem upto_compatible (n r : Nat) :
    Compatible (Poly.ops (n+1)) (Series.ops K (n+1)) (Upto n r) where
  const c := .of_read r (Poly.read_const K c (n+1))
  scale c a f h := fun k hk =>
    (congrFun (Poly.read_scale K c (n+1) a) k).trans (congrArg (Series.scale c n) (h k hk))
  add {a b f g} h l := fun k hk => by
    change _ = Series.add n (f k) (g k)
    rw [← h k hk, ← l k hk]
    exact congrFun (Poly.read_add K (n+1) a b) k
  mul {a b f g} h l := fun k hk =>
    (congrFun (Poly.read_mul K (n+1) a b) k).trans (Series.sum_congr n fun i hi =>
      congr (congrArg (Series.mul n) (h i (by omega))) (l (k-i) (by omega)))

theorem Upto.ticks {n r l : Nat} {a : Poly (n+1)} {f : Series K (n+1)} (h : Upto n (r+l) a f) :
    Upto n r (Poly.ticks n l a) (Evolution.ticks n l f) := by
  induction l generalizing a f with
  | zero => exact h
  | succ l ih =>
    refine ih fun k hk => ?_
    exact (congrFun (Poly.read_diff K (n+1) 0 a) k).trans
      (congrArg (Series.scale _ n) (h (k+1) (by omega)))

theorem Jet.upto {n r : Nat} {us : Table n} {u : Nat → Series K (n+1)} (d : Jet)
    (h : Upto n (r+d.time) (us.row d.unknown) (u d.unknown)) :
    Upto n r (d.compute n us) (d.of n u) := by
  unfold compute of
  induction d.space with
  | nil => exact h.ticks
  | cons j js ih =>
    exact fun k hk => (congrFun (Poly.read_diff K (n+1) (j+1) _) k).trans
      (congrArg (Series.diff n j) (ih k hk))

variable {n : Nat} {t : Rat} {x : Nat → Rat} {s : List Equation}

/-- The table after r steps agrees with u below order + r. -/
def Holds (n : Nat) (s : List Equation) (r : Nat) (us : Table n)
    (u : Nat → Series K (n+1)) : Prop :=
  ∀ i e, s[i]? = some e → Upto n (e.initial.length + r) (us.row i) (u i)

theorem Holds.rate {r : Nat} {us : Table n} {u : Nat → Series K (n+1)}
    (h : Holds n s r us u) {e : Expr Symbol} (he : e.all (Symbol.known n s) = true) :
    Upto n (r+1) (e.eval (Poly.ops (n+1)) (Symbol.compute n t x us))
      (e.eval (Series.ops K (n+1)) (symbol n t x u)) := by
  refine (upto_compatible n (r+1)).eval (fun a ha => ?_) e he
  cases a with
  | time => exact .of_read _ (Poly.read_var K t (n+1) 0)
  | space j => exact .of_read _ (Poly.read_var K (x j) (n+1) (j+1))
  | jet d =>
    have hd := (Bool.and_eq_true_iff.mp ha).2
    split at hd
    · rename_i e he
      have lt := _root_.of_decide_eq_true hd
      exact d.upto fun k hk => h _ _ he k (by omega)
    · cases hd

theorem scale_cancel (k l : Nat) (a : Series K n) :
    Series.scale (1 / rise k l) n (Series.scale (rise k l) n a) = a := by
  rw [Series.scale_scale, Rat.div_mul_cancel (rise_ne_zero k l), Series.scale_one]

theorem scale_restore (k l : Nat) (a : Series K n) :
    Series.scale (rise k l) n (Series.scale (1 / rise k l) n a) = a := by
  rw [Series.scale_scale, Rat.mul_comm, Rat.div_mul_cancel (rise_ne_zero k l), Series.scale_one]

theorem initial_at (hs : proper n s = true) {i l : Nat} {e : Equation} {p : Expr Nat}
    (h : s[i]? = some e) (hp : e.initial[l]? = some p) :
    Poly.read K n (Poly.coeff n ((run n t x s 0).row i) l) =
      Series.scale (1 / rise 0 l) n (p.eval (Series.ops K n) fun j => Series.var (x j) n j) := by
  rw [row_zero h, seeds_at 0 l _ _ hp, Poly.read_scale, Nat.zero_add]
  exact congrArg _ ((Poly.compatible K n).eval
    (fun j _ => Poly.read_var K (x j) n j) p ((proper_at hs h).1 l p hp))

/-- Every solution has the computed coefficients. -/
theorem Solves.holds (hs : proper n s = true) {u : Nat → Series K (n+1)}
    (hu : Solves n t x s u) (r : Nat) : Holds n s r (run n t x s r) u := by
  induction r with
  | zero =>
    intro i e he k hk
    have lt : k < e.initial.length := hk
    have hp := List.getElem?_eq_getElem lt
    have hv := (hu i e he).1 k _ hp
    rw [ticks_at, Nat.zero_add] at hv
    rw [initial_at hs he hp, ← hv, scale_cancel]
  | succ r ih =>
    intro i e he k hk
    by_cases hk' : k < e.initial.length + r
    · rw [stable he hk' (Nat.le_succ r)]
      exact ih i e he k hk'
    · have eq : k = ((run n t x s r).row i).length := by rw [row_length he]; omega
      have hr := ih.rate (t := t) (x := x) (proper_at hs he).2 r (Nat.lt_succ_self r)
      rw [← (hu i e he).2, ticks_at] at hr
      rw [row_succ he, eq, coeff_last, next, Poly.read_scale, hr, scale_cancel, row_length he,
        Nat.add_comm]

/-- The coefficients found by the solver, as one function per unknown. -/
def limit (K : Type) [Scalars K] (n : Nat) (t : Rat) (x : Nat → Rat) (s : List Equation) (i : Nat) :
    Series K (n+1) :=
  fun k => Poly.read K n (Poly.coeff n ((run n t x s (k+1)).row i) k)

theorem limit_holds (r : Nat) : Holds n s r (run n t x s r) (limit K n t x s) := by
  intro i e he k hk
  refine congrArg (Poly.read K n) ?_
  rcases Nat.le_total r (k+1) with h | h
  · exact (stable he hk h).symm
  · exact stable he (by omega) h

theorem existence (hs : proper n s = true) : Solves n t x s (limit K n t x s) := by
  intro i e he
  constructor
  · intro l p hp
    have lt : l < e.initial.length + 0 := (List.getElem?_eq_some_iff.mp hp).1
    rw [ticks_at, Nat.zero_add, ← limit_holds 0 i e he l lt, initial_at hs he hp, scale_restore]
  · funext r
    have hr := (limit_holds (K := K) (n := n) (t := t) (x := x) (s := s) r).rate (t := t) (x := x)
      (proper_at hs he).2 r (Nat.lt_succ_self r)
    rw [ticks_at, ← hr, ← limit_holds (r+1) i e he _ (by omega), row_succ he]
    have eq : r + e.initial.length = ((run n t x s r).row i).length := by
      rw [row_length he]; omega
    rw [eq, coeff_last, next, Poly.read_scale, scale_restore]

/-- The equations and the initial data determine every unknown. -/
theorem unique (hs : proper n s = true) {u w : Nat → Series K (n+1)} (hu : Solves n t x s u)
    (hw : Solves n t x s w) {i : Nat} (hi : i < s.length) : u i = w i := by
  funext k
  have he := List.getElem?_eq_getElem hi
  have lt : k < s[i].initial.length + (k+1) := by omega
  exact (hu.holds hs (k+1) i _ he k lt).symm.trans (hw.holds hs (k+1) i _ he k lt)

end Agreement

/-- A commutative ring of functions of time and n space variables, with a
    derivative for each variable and evaluation at a base point. Time is
    variable 0. The intended example is the smooth real functions near a point,
    for which these laws are ordinary calculus. -/
structure Functions (K R : Type) [Scalars K] [Scalars R] (n : Nat) where
  diff : Nat → R → R
  coordinate : Nat → R
  value : R → K
  diff_const : ∀ j c, diff j (ofRat c) = 0
  diff_add : ∀ j a b, diff j (a+b) = diff j a + diff j b
  diff_mul : ∀ j a b, diff j (a*b) = diff j a * b + a * diff j b
  diff_comm : ∀ i j a, diff i (diff j a) = diff j (diff i a)
  diff_coordinate : ∀ i j, i ≤ n → j ≤ n → diff i (coordinate j) = if i = j then 1 else 0
  value_const : ∀ c, value (ofRat c) = ofRat c
  value_add : ∀ a b, value (a+b) = value a + value b
  value_mul : ∀ a b, value (a*b) = value a * value b

namespace Functions
variable {K R : Type} [Scalars K] [Scalars R] {n : Nat} (F : Functions K R n)

/-- The k-th Taylor coefficient in variable j, which is still a function. -/
def part (j : Nat) : Nat → R → R
  | 0, a => a
  | k+1, a => ofRat (1 / (k+1 : Nat)) * F.diff j (part j k a)

/-- The Taylor series at the base point in the variables j to j+m-1. -/
def taylor : (m j : Nat) → R → Series K m
  | 0, _, a => F.value a
  | m+1, j, a => fun k => taylor m (j+1) (F.part j k a)

theorem diff_zero (j : Nat) : F.diff j 0 = 0 := by
  rw [← ofRat_zero, F.diff_const, ofRat_zero]

theorem diff_scale (j : Nat) (c : Rat) (a : R) :
    F.diff j (ofRat c * a) = ofRat c * F.diff j a := by
  rw [F.diff_mul, F.diff_const]; grind

theorem part_add (j k : Nat) (a b : R) : F.part j k (a+b) = F.part j k a + F.part j k b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [part, ih, F.diff_add, part, part]; grind

theorem part_scale (j k : Nat) (c : Rat) (a : R) :
    F.part j k (ofRat c * a) = ofRat c * F.part j k a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [part, ih, F.diff_scale, part]; grind

theorem part_diff (i j k : Nat) (a : R) : F.part j k (F.diff i a) = F.diff i (F.part j k a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [part, ih, F.diff_comm, part, F.diff_scale]

theorem part_step (j k : Nat) (a : R) :
    ofRat (k+1 : Nat) * F.part j (k+1) a = F.diff j (F.part j k a) := by
  have ne : ((k+1 : Nat) : Rat) ≠ 0 := fun h => absurd (Rat.natCast_eq_zero_iff.mp h) (by omega)
  rw [part, nest, Rat.mul_comm, Rat.div_mul_cancel ne, unit]

theorem part_flat {j : Nat} {a : R} (h : F.diff j a = 0) (k : Nat) : F.part j (k+1) a = 0 := by
  induction k with
  | zero => rw [part, part, h]; grind
  | succ k ih => rw [part, ih, diff_zero]; grind

theorem diff_sum (j : Nat) (f : Nat → Series R 0) (k : Nat) :
    F.diff j (Series.sum (K := R) 0 f k) = Series.sum (K := R) 0 (fun i => F.diff j (f i)) k := by
  induction k with
  | zero => exact F.diff_zero j
  | succ k ih => exact (F.diff_add j _ _).trans (congrArg (fun a : R => a + F.diff j (f k)) ih)

/-- Leibniz' rule for Taylor coefficients. -/
theorem part_mul (j k : Nat) (a b : R) :
    F.part j k (a*b) =
      Series.sum (K := R) 0 (fun i => (F.part j i a * F.part j (k-i) b : R)) (k+1) := by
  induction k with
  | zero => exact (show a * b = 0 + a * b by grind)
  | succ k ih =>
    have ne : ((k+1 : Nat) : Rat) ≠ 0 := fun h => absurd (Rat.natCast_eq_zero_iff.mp h) (by omega)
    have rule := Series.product_rule (K := R) 0 (fun i => F.part j i a) (fun i => F.part j i b) k
    let whole : R := Series.sum (K := R) 0 (fun i => (F.part j i a * F.part j (k+1-i) b : R)) (k+2)
    have step : F.diff j (F.part j k (a*b)) = ofRat (k+1 : Nat) * whole := by
      refine (congrArg (F.diff j) ih).trans ((F.diff_sum j _ _).trans (Eq.trans ?_ rule.symm))
      refine Eq.trans (Series.sum_congr 0 fun i _ => ?_) (Series.sum_add 0 _ _ (k+1))
      refine (F.diff_mul j _ _).trans ?_
      rw [← F.part_step j i a, ← F.part_step j (k-i) b]
      rfl
    rw [part, step, nest, Rat.div_mul_cancel ne, unit]

theorem taylor_add (m j : Nat) (a b : R) :
    F.taylor m j (a+b) = Series.add m (F.taylor m j a) (F.taylor m j b) := by
  induction m generalizing j a b with
  | zero => exact F.value_add a b
  | succ m ih =>
    exact funext fun k => (congrArg (F.taylor m (j+1)) (F.part_add j k a b)).trans (ih _ _ _)

theorem taylor_scale (m j : Nat) (c : Rat) (a : R) :
    F.taylor m j (ofRat c * a) = Series.scale c m (F.taylor m j a) := by
  induction m generalizing j a with
  | zero => exact (F.value_mul _ a).trans (congrArg (fun q : K => q * F.value a) (F.value_const c))
  | succ m ih =>
    exact funext fun k => (congrArg (F.taylor m (j+1)) (F.part_scale j k c a)).trans (ih _ _)

theorem taylor_zero (m j : Nat) : F.taylor m j 0 = Series.zero m := by
  have h := F.taylor_scale m j 0 0
  rw [nothing, Series.zero_scale] at h
  exact h

theorem taylor_sum (m j : Nat) (f : Nat → Series R 0) (k : Nat) :
    F.taylor m j (Series.sum (K := R) 0 f k) = Series.sum m (fun i => F.taylor m j (f i)) k := by
  induction k with
  | zero => exact F.taylor_zero m j
  | succ k ih =>
    exact (F.taylor_add m j _ _).trans (congrArg (fun a => Series.add m a (F.taylor m j (f k))) ih)

theorem taylor_mul (m j : Nat) (a b : R) :
    F.taylor m j (a*b) = Series.mul m (F.taylor m j a) (F.taylor m j b) := by
  induction m generalizing j a b with
  | zero => exact F.value_mul a b
  | succ m ih =>
    funext k
    refine (congrArg (F.taylor m (j+1)) (F.part_mul j k a b)).trans ?_
    exact (F.taylor_sum m (j+1) _ _).trans (Series.sum_congr m fun i _ => ih _ _ _)

theorem taylor_flat (m j : Nat) (a : R) (c : Rat) (h : ∀ i, j ≤ i → i < j+m → F.diff i a = 0)
    (hv : F.value a = ofRat c) : F.taylor m j a = Series.const c m := by
  induction m generalizing j with
  | zero => exact hv
  | succ m ih =>
    funext k
    cases k with
    | zero => exact ih (j+1) fun i hi hm => h i (by omega) (by omega)
    | succ k =>
      refine (congrArg (F.taylor m (j+1)) (F.part_flat (h j (by omega) (by omega)) k)).trans ?_
      exact F.taylor_zero m (j+1)

theorem taylor_const (m j : Nat) (c : Rat) : F.taylor m j (ofRat c) = Series.const c m :=
  F.taylor_flat m j _ c (fun i _ _ => F.diff_const i c) (F.value_const c)

theorem taylor_var (m j p : Nat) (c : Rat) (hp : p < m) (hn : j + m ≤ n+1)
    (hv : F.value (F.coordinate (j+p)) = ofRat c) :
    F.taylor m j (F.coordinate (j+p)) = Series.var c m p := by
  induction m generalizing j p with
  | zero => exact absurd hp (Nat.not_lt_zero p)
  | succ m ih =>
    have other (i : Nat) (hi : i < j + (m+1)) (ne : i ≠ j+p) : F.diff i (F.coordinate (j+p)) = 0 := by
      rw [F.diff_coordinate i (j+p) (by omega) (by omega), ite_eq_right ne]
    funext k
    cases p with
    | zero =>
      have one : F.part j 1 (F.coordinate j) = ofRat 1 := by
        have unity : (1 / ((0+1 : Nat) : Rat)) = 1 := by decide +kernel
        rw [part, part, F.diff_coordinate j j (by omega) (by omega), ite_eq_left rfl, unity]
        grind
      match k with
      | 0 => exact F.taylor_flat m (j+1) _ c (fun i hi hm => other i (by omega) (by omega)) hv
      | 1 => exact (congrArg (F.taylor m (j+1)) one).trans (F.taylor_const m (j+1) 1)
      | k+2 =>
        have none : F.part j (k+2) (F.coordinate j) = 0 := by
          induction k with
          | zero => rw [part, one, F.diff_const]; grind
          | succ k ih => rw [part, ih, diff_zero]; grind
        exact (congrArg (F.taylor m (j+1)) none).trans (F.taylor_zero m (j+1))
    | succ p =>
      have shift : j + (p+1) = j+1+p := by omega
      cases k with
      | zero =>
        change F.taylor m (j+1) (F.coordinate (j+(p+1))) = Series.var c m p
        rw [shift] at hv ⊢
        exact ih (j+1) p (by omega) (by omega) hv
      | succ k =>
        refine (congrArg (F.taylor m (j+1)) (F.part_flat (other j (by omega) (by omega)) k)).trans ?_
        exact F.taylor_zero m (j+1)

theorem taylor_diff (m j p : Nat) (a : R) (hp : p < m) :
    F.taylor m j (F.diff (j+p) a) = Series.diff m p (F.taylor m j a) := by
  induction m generalizing j p a with
  | zero => exact absurd hp (Nat.not_lt_zero p)
  | succ m ih =>
    funext k
    refine (congrArg (F.taylor m (j+1)) (F.part_diff (j+p) j k a)).trans ?_
    cases p with
    | zero =>
      refine (congrArg (F.taylor m (j+1)) (F.part_step j k a).symm).trans ?_
      exact F.taylor_scale m (j+1) _ _
    | succ p =>
      rw [show j + (p+1) = j+1+p by omega]
      exact ih (j+1) p _ (by omega)

theorem taylor_origin (m j : Nat) (a : R) : Series.origin m (F.taylor m j a) = F.value a := by
  induction m generalizing j a with
  | zero => rfl
  | succ m ih => exact ih (j+1) a

theorem compatible (m j : Nat) :
    Compatible (Ops.ring R) (Series.ops K m) (fun a f => F.taylor m j a = f) where
  const c := F.taylor_const m j c
  scale c _ _ h := h ▸ F.taylor_scale m j c _
  add h k := h ▸ k ▸ F.taylor_add m j _ _
  mul h k := h ▸ k ▸ F.taylor_mul m j _ _

/-- All space derivatives agree at the base point. Two functions that agree at
    the initial time have this property. -/
def Agree (a b : R) : Prop :=
  ∀ js : List Nat, (∀ j ∈ js, 1 ≤ j ∧ j ≤ n) →
    F.value (js.foldr F.diff a) = F.value (js.foldr F.diff b)

theorem foldr_scale (js : List Nat) (c : Rat) (a : R) :
    js.foldr F.diff (ofRat c * a) = ofRat c * js.foldr F.diff a := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.foldr_cons, ih, F.diff_scale, List.foldr_cons]

variable {F} in
theorem Agree.part {a b : R} (h : F.Agree a b) {j : Nat} (hj : 1 ≤ j ∧ j ≤ n) (k : Nat) :
    F.Agree (F.part j k a) (F.part j k b) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro js hs
    have more := ih (js ++ [j]) (by
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hs i hi
      · exact List.mem_singleton.mp hi ▸ hj)
    rw [List.foldr_append, List.foldr_append] at more
    simp only [Functions.part, foldr_scale, F.value_mul]
    exact congrArg _ more

variable {F} in
theorem Agree.taylor {a b : R} (h : F.Agree a b) (m j : Nat) (hj : 1 ≤ j) (hm : j + m ≤ n+1) :
    F.taylor m j a = F.taylor m j b := by
  induction m generalizing j a b with
  | zero => exact h [] (fun _ hi => absurd hi List.not_mem_nil)
  | succ m ih =>
    exact funext fun k => ih (h.part ⟨hj, by omega⟩ k) (j+1) (by omega) (by omega)

def ticks : Nat → R → R
  | 0, a => a
  | l+1, a => ticks l (F.diff 0 a)

def jet (u : Nat → R) (d : Jet) : R :=
  d.space.foldr (fun j => F.diff (j+1)) (F.ticks d.time (u d.unknown))

def symbol (u : Nat → R) : Symbol → R
  | .time => F.coordinate 0
  | .space j => F.coordinate (j+1)
  | .jet d => F.jet u d

/-- The functions satisfy every equation and all initial data. -/
def Solves (s : List Equation) (u : Nat → R) : Prop :=
  ∀ i e, s[i]? = some e →
    (∀ l p, e.initial[l]? = some p →
      F.Agree (F.ticks l (u i)) (p.eval (Ops.ring R) fun j => F.coordinate (j+1))) ∧
    F.ticks e.initial.length (u i) = e.rate.eval (Ops.ring R) (F.symbol u)

/-- The base point is (t,x). -/
def Based (t : Rat) (x : Nat → Rat) : Prop :=
  F.value (F.coordinate 0) = ofRat t ∧ ∀ j, j < n → F.value (F.coordinate (j+1)) = ofRat (x j)

theorem taylor_ticks (l : Nat) (a : R) :
    F.taylor (n+1) 0 (F.ticks l a) = Evolution.ticks n l (F.taylor (n+1) 0 a) := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih =>
    exact (ih _).trans (congrArg (Evolution.ticks n l) (F.taylor_diff (n+1) 0 0 a (Nat.succ_pos n)))

theorem taylor_jet (u : Nat → R) (d : Jet) (h : ∀ j ∈ d.space, j < n) :
    F.taylor (n+1) 0 (F.jet u d) = d.of n fun i => F.taylor (n+1) 0 (u i) := by
  unfold jet Jet.of
  revert h
  induction d.space with
  | nil => exact fun _ => F.taylor_ticks _ _
  | cons j js ih =>
    intro h
    have step := F.taylor_diff (n+1) 0 (j+1) (js.foldr (fun j => F.diff (j+1)) (F.ticks d.time (u d.unknown)))
      (Nat.succ_lt_succ (h j List.mem_cons_self))
    rw [Nat.zero_add] at step
    exact step.trans (congrArg _ (ih fun i hi => h i (List.mem_cons_of_mem j hi)))

variable {F} {t : Rat} {x : Nat → Rat} {s : List Equation} {u : Nat → R}

/-- Taylor series turn a solution into a formal solution. -/
theorem Solves.taylor (hs : proper n s = true) (hb : F.Based t x) (hu : F.Solves s u) :
    Evolution.Solves n t x s fun i => F.taylor (n+1) 0 (u i) := by
  have space (j : Nat) (hj : j < n) :
      F.value (F.coordinate (0+(j+1))) = ofRat (x j) := by rw [Nat.zero_add]; exact hb.2 j hj
  intro i e he
  constructor
  · intro l p hp
    have agree := ((hu i e he).1 l p hp).taylor n 1 (Nat.le_refl 1) (by omega)
    refine (congrFun (F.taylor_ticks l (u i)) 0).symm.trans (agree.trans ?_)
    refine (F.compatible n 1).eval (fun j hj => ?_) p ((proper_at hs he).1 l p hp)
    have lt := _root_.of_decide_eq_true hj
    have h := F.taylor_var n 1 j (x j) lt (by omega) (by rw [Nat.add_comm]; exact hb.2 j lt)
    rw [Nat.add_comm 1 j] at h
    exact h
  · refine (F.taylor_ticks _ _).symm.trans ((congrArg _ (hu i e he).2).trans ?_)
    refine (F.compatible (n+1) 0).eval (fun a ha => ?_) e.rate (proper_at hs he).2
    cases a with
    | time => exact F.taylor_var (n+1) 0 0 t (Nat.succ_pos n) (by omega) hb.1
    | space j =>
      have lt := _root_.of_decide_eq_true ha
      have h := F.taylor_var (n+1) 0 (j+1) (x j) (Nat.succ_lt_succ lt) (by omega) (space j lt)
      rw [Nat.zero_add] at h
      exact h
    | jet d =>
      refine F.taylor_jet u d fun j hj => ?_
      exact _root_.of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).1 j hj)

end Functions

/-- Choose by the equations and the initial data alone. -/
noncomputable def solution (n : Nat) (t : Rat) (x : Nat → Rat) (s : List Equation) :
    Nat → Series Rat (n+1) := by
  classical
  exact if h : ∃ u, Solves n t x s u then h.choose else fun _ => Series.zero (n+1)

theorem solution_solves {n : Nat} {t : Rat} {x : Nat → Rat} {s : List Equation}
    (hs : proper n s = true) : Solves n t x s (solution n t x s) := by
  have h : ∃ u, Solves (K := Rat) n t x s u := ⟨_, existence hs⟩
  rw [solution, dite_eq_left h]
  exact h.choose_spec

/-- Observations may use derivatives of any order. -/
def Jet.exists (n : Nat) (s : List Equation) (d : Jet) : Bool :=
  d.space.all (fun j => decide (j < n)) && decide (d.unknown < s.length)

/-- The value of a derivative at the base point. -/
def Jet.value (n : Nat) (u : Nat → Series Rat (n+1)) (d : Jet) : Rat :=
  Series.origin (n+1) (d.of n u)

section Values
variable {K : Type} [Scalars K] {n : Nat} {t : Rat} {x : Nat → Rat} {s : List Equation}

theorem Solves.value (hs : proper n s = true) {u : Nat → Series K (n+1)} (hu : Solves n t x s u)
    {d : Jet} (hd : d.exists n s = true) {r : Nat} (hr : d.time < r) :
    Series.origin (n+1) (d.of n u) = ofRat (Poly.origin (n+1) (d.compute n (run n t x s r))) := by
  have he := List.getElem?_eq_getElem (_root_.of_decide_eq_true (Bool.and_eq_true_iff.mp hd).2)
  have h := d.upto (r := 1) (fun k hk => hu.holds hs r _ _ he k (by omega)) 0 Nat.one_pos
  rw [← Poly.read_origin]
  exact congrArg (Series.origin n) h.symm

/-- Every solution in a ring of functions has the same derivatives at the base
    point as the formal solution. -/
theorem Functions.Solves.value {R : Type} [Scalars R] {F : Functions K R n} {u : Nat → R}
    (hs : proper n s = true) (hb : F.Based t x) (hu : F.Solves s u) {d : Jet}
    (hd : d.exists n s = true) :
    F.value (F.jet u d) = ofRat (d.value n (solution n t x s)) := by
  have lt := Nat.lt_succ_self d.time
  have mem (j : Nat) (hj : j ∈ d.space) : j < n :=
    _root_.of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hd).1 j hj)
  rw [← F.taylor_origin (n+1) 0, F.taylor_jet u d mem, (hu.taylor hs hb).value hs hd lt]
  exact congrArg _ ((solution_solves hs).value hs hd lt).symm

end Values

/-- After r steps every time coefficient is zero. -/
def Ends (n : Nat) (s : List Equation) (r : Nat) (u : Nat → Series Rat (n+1)) : Prop :=
  ∀ i e, s[i]? = some e → ∀ k, e.initial.length + r ≤ k → u i k = Series.zero n

/-- The computed polynomials satisfy the equations exactly. -/
def closes (n : Nat) (t : Rat) (x : Nat → Rat) (s : List Equation) (r : Nat) : Bool :=
  let us := run n t x s r
  (List.range s.length).all fun i =>
    match s[i]? with
    | none => true
    | some e => Poly.same (n+1) (Poly.ticks n e.initial.length (us.row i))
        (e.rate.eval (Poly.ops (n+1)) (Symbol.compute n t x us))

section Polynomial
variable {n : Nat} {t : Rat} {x : Nat → Rat} {s : List Equation}

theorem read_ticks (l : Nat) (a : Poly (n+1)) :
    Poly.read Rat (n+1) (Poly.ticks n l a) = ticks n l (Poly.read Rat (n+1) a) := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih => exact (ih _).trans (congrArg (ticks n l) (Poly.read_diff Rat (n+1) 0 a))

theorem read_jet (us : Table n) (d : Jet) :
    Poly.read Rat (n+1) (d.compute n us) = d.of n fun i => Poly.read Rat (n+1) (us.row i) := by
  unfold Jet.compute Jet.of
  induction d.space with
  | nil => exact read_ticks _ _
  | cons j js ih => exact (Poly.read_diff Rat (n+1) (j+1) _).trans (congrArg _ ih)

theorem read_symbol (us : Table n) (a : Symbol) :
    Poly.read Rat (n+1) (a.compute n t x us) =
      symbol n t x (fun i => Poly.read Rat (n+1) (us.row i)) a := by
  cases a with
  | time => exact Poly.read_var Rat t (n+1) 0
  | space j => exact Poly.read_var Rat (x j) (n+1) (j+1)
  | jet d => exact read_jet us d

theorem closes_iff_solves (hs : proper n s = true) (r : Nat) : closes n t x s r = true ↔
    ∀ i e, s[i]? = some e → ticks n e.initial.length (Poly.read Rat (n+1) ((run n t x s r).row i)) =
      e.rate.eval (Series.ops Rat (n+1))
        (symbol n t x fun i => Poly.read Rat (n+1) ((run n t x s r).row i)) := by
  have each (i : Nat) (e : Equation) (he : s[i]? = some e) :
      Poly.same (n+1) (Poly.ticks n e.initial.length ((run n t x s r).row i))
        (e.rate.eval (Poly.ops (n+1)) (Symbol.compute n t x (run n t x s r))) = true ↔
      ticks n e.initial.length (Poly.read Rat (n+1) ((run n t x s r).row i)) =
        e.rate.eval (Series.ops Rat (n+1))
          (symbol n t x fun i => Poly.read Rat (n+1) ((run n t x s r).row i)) := by
    have rate := (Poly.compatible Rat (n+1)).eval
      (fun a _ => read_symbol (t := t) (x := x) (run n t x s r) a) e.rate (proper_at hs he).2
    refine (Poly.same_iff (n+1) _ _).trans ⟨fun h => ?_, fun h => ?_⟩
    · exact (read_ticks _ _).symm.trans (h.trans rate)
    · exact (read_ticks _ _).trans (h.trans rate.symm)
  constructor
  · intro h i e he
    have := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp he).1)
    simp only [he] at this
    exact (each i e he).mp this
  · intro h
    refine List.all_eq_true.mpr fun i hi => ?_
    have he := List.getElem?_eq_getElem (List.mem_range.mp hi)
    simp only [he]
    exact (each i _ he).mpr (h i _ he)

/-- The table is the whole solution exactly when the solution is a polynomial
    of this degree in time. -/
theorem closes_iff (hs : proper n s = true) (r : Nat) :
    closes n t x s r = true ↔ Ends n s r (limit Rat n t x s) := by
  let w := fun i => Poly.read Rat (n+1) ((run n t x s r).row i)
  have agree := limit_holds (K := Rat) (n := n) (t := t) (x := x) (s := s) r
  have late {i : Nat} {e : Equation} (he : s[i]? = some e) {k : Nat}
      (hk : e.initial.length + r ≤ k) : w i k = Series.zero n :=
    (congrArg (Poly.read Rat n) (Poly.coeff_beyond n _ k (by rw [row_length he]; exact hk))).trans
      (Poly.read_zero Rat n)
  rw [closes_iff_solves hs]
  constructor
  · intro h i e he k hk
    have solves : Solves n t x s w := by
      intro i e he
      refine ⟨fun l p hp => ?_, h i e he⟩
      have lt : l < e.initial.length := (List.getElem?_eq_some_iff.mp hp).1
      rw [← ((existence (K := Rat) hs) i e he).1 l p hp, ticks_at, ticks_at]
      exact congrArg _ (agree i e he (0+l) (by omega))
    rw [unique hs (existence hs) solves (List.getElem?_eq_some_iff.mp he).1]
    exact late he hk
  · intro h
    have same : w = limit Rat n t x s := by
      funext i k
      cases he : s[i]? with
      | none =>
        change Poly.read Rat n (Poly.coeff n ((run n t x s r).row i) k) =
          Poly.read Rat n (Poly.coeff n ((run n t x s (k+1)).row i) k)
        rw [row_none he, row_none he]
      | some e =>
        by_cases hk : k < e.initial.length + r
        · exact agree i e he k hk
        · rw [late he (Nat.le_of_not_lt hk), h i e he k (Nat.le_of_not_lt hk)]
    intro i e he
    change ticks n _ (w i) = Expr.eval _ (symbol n t x w) _
    rw [same]
    exact ((existence hs) i e he).2

/-- The sum of a_k τ^k over k < N, at the base point in space. -/
def total (n : Nat) (τ : Rat) : Nat → Series Rat (n+1) → Rat
  | 0, _ => 0
  | N+1, a => Series.origin n (a 0) + τ * total n τ N fun k => a (k+1)

def evaluate (n : Nat) (τ : Rat) : List (Poly n) → Rat
  | [] => 0
  | a :: as => Poly.origin n a + τ * evaluate n τ as

theorem evaluate_total (τ : Rat) (a : List (Poly n)) (N : Nat) (h : a.length ≤ N) :
    total n τ N (Poly.read Rat (n+1) a) = evaluate n τ a := by
  induction N generalizing a with
  | zero => rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]; rfl
  | succ N ih =>
    cases a with
    | nil =>
      have rest := ih [] (Nat.zero_le N)
      refine (congr (congrArg _ (Poly.read_origin Rat n (Poly.zero n))) (congrArg _ rest)).trans ?_
      have zero : Poly.origin n (Poly.zero n) = 0 := by cases n <;> rfl
      rw [zero, evaluate, Rat.mul_zero]
      exact Rat.add_zero 0
    | cons b bs =>
      exact congr (congrArg _ (Poly.read_origin Rat n b))
        (congrArg _ (ih bs (Nat.le_of_succ_le_succ h)))

theorem weigh_length (k : Nat) (a : List (Poly n)) : (Poly.weigh n k a).length = a.length := by
  induction a generalizing k with
  | nil => rfl
  | cons b bs ih => rw [Poly.weigh, List.length_cons, ih, List.length_cons]

theorem compute_length (us : Table n) (d : Jet) :
    List.length (d.compute n us) ≤ (us.row d.unknown).length := by
  have ticks (l : Nat) (a : List (Poly n)) : List.length (Poly.ticks n l a) ≤ a.length := by
    induction l generalizing a with
    | zero => exact Nat.le_refl _
    | succ l ih =>
      refine Nat.le_trans (ih _) ?_
      change (Poly.weigh n 1 a.tail).length ≤ _
      rw [weigh_length, List.length_tail]
      exact Nat.sub_le _ _
  unfold Jet.compute
  induction d.space with
  | nil => exact ticks _ _
  | cons j js ih => exact Nat.le_trans (Nat.le_of_eq (List.length_map ..)) ih

end Polynomial

def order (s : List Equation) (i : Nat) : Nat :=
  match s[i]? with
  | some e => e.initial.length
  | none => 0

/-- The value of a derivative at the same place, τ after the initial time. -/
def Jet.after (n : Nat) (s : List Equation) (r : Nat) (τ : Rat) (u : Nat → Series Rat (n+1))
    (d : Jet) : Rat :=
  total n τ (order s d.unknown + r) (d.of n u)

theorem after_exact {n : Nat} {t : Rat} {x : Nat → Rat} {s : List Equation} {r : Nat}
    (hs : proper n s = true) (he : Ends n s r (solution n t x s)) (τ : Rat) {d : Jet}
    (hd : d.exists n s = true) :
    d.after n s r τ (solution n t x s) = evaluate n τ (d.compute n (run n t x s r)) := by
  obtain ⟨e, hi⟩ : ∃ e, s[d.unknown]? = some e :=
    ⟨_, List.getElem?_eq_getElem (_root_.of_decide_eq_true (Bool.and_eq_true_iff.mp hd).2)⟩
  have length := row_length (n := n) (t := t) (x := x) hi r
  have row : solution n t x s d.unknown = Poly.read Rat (n+1) ((run n t x s r).row d.unknown) := by
    funext k
    by_cases hk : k < e.initial.length + r
    · exact ((solution_solves hs).holds hs r _ _ hi k hk).symm
    · have hk := Nat.le_of_not_lt hk
      rw [he _ _ hi k hk]
      exact ((congrArg (Poly.read Rat n)
        (Poly.coeff_beyond n _ k (by rw [length]; exact hk))).trans (Poly.read_zero Rat n)).symm
  have whole : d.of n (solution n t x s) = Poly.read Rat (n+1) (d.compute n (run n t x s r)) := by
    rw [read_jet, Jet.of, Jet.of, row]
  rw [Jet.after, whole, order, hi]
  exact evaluate_total τ _ _ (Nat.le_trans (compute_length _ d) (Nat.le_of_eq length))

abbrev Column := List (Option Rat)

def coordinate (xs : List Rat) (j : Nat) : Rat := (xs[j]?).getD 0

/-- Observations at one time and one point of space. -/
structure Station where
  time : Option Rat
  point : Column
  observations : List (Expr Jet)

/-- The largest time order among the derivatives. -/
def Expr.order : Expr Jet → Nat
  | .const _ => 0
  | .atom d => d.time
  | .add a b | .sub a b | .mul a b => max a.order b.order
  | .pow a _ => a.order

def horizon : List (Expr Jet) → Nat
  | [] => 0
  | e :: es => max e.order (horizon es)

theorem order_le_horizon {e : Expr Jet} {es : List (Expr Jet)} (h : e ∈ es) :
    e.order ≤ horizon es := by
  induction es with
  | nil => cases h
  | cons a es ih =>
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- Report each defined observation. -/
def report (n : Nat) (s : List Equation) (es : List (Expr Jet)) (value : Expr Jet → Rat) : Column :=
  es.map fun e => if e.all (Jet.exists n s) then some (value e) else none

theorem report_congr {n : Nat} {s : List Equation} {es : List (Expr Jet)} {f g : Expr Jet → Rat}
    (h : ∀ e ∈ es, e.all (Jet.exists n s) = true → f e = g e) : report n s es f = report n s es g := by
  refine List.map_congr_left fun e he => ?_
  split
  · exact congrArg some (h e he (by assumption))
  · rfl

open Classical in
/-- Every system has observations at the initial time. At any other time the
    solution must be a polynomial in time that ends after r steps. -/
noncomputable def Station.read (n : Nat) (t : Rat) (s : List Equation) (r : Nat) (q : Station) :
    Column :=
  match q.time, q.point.mapM id with
  | some t₁, some x =>
    let u := solution n t (coordinate x) s
    if x.length ≠ n then []
    else if t₁ = t then report n s q.observations (Expr.eval (Ops.ring Rat) (Jet.value n u))
    else if Ends n s r u then
      report n s q.observations (Expr.eval (Ops.ring Rat) (Jet.after n s r (t₁-t) u))
    else []
  | _, _ => []

def Station.run (n : Nat) (t : Rat) (s : List Equation) (r : Nat) (q : Station) : Column :=
  match q.time, q.point.mapM id with
  | some t₁, some x =>
    let table := Evolution.run n t (coordinate x) s
    if x.length ≠ n then []
    else if t₁ = t then
      let us := table (horizon q.observations + 1)
      report n s q.observations
        (Expr.eval (Poly.ops 0) fun d => Poly.origin (n+1) (d.compute n us))
    else if closes n t (coordinate x) s r then
      let us := table r
      report n s q.observations
        (Expr.eval (Poly.ops 0) fun d => evaluate n (t₁-t) (d.compute n us))
    else []
  | _, _ => []

/-- An undefined initial time, an undefined constant in the system or a
    right-hand side that needs a higher time derivative gives no observations. -/
noncomputable def reading (n : Nat) (t : Option Rat) (s : List Equation) (r : Nat)
    (qs : List Station) : Column :=
  match t with
  | none => []
  | some t => if proper n s then qs.flatMap (Station.read n t s r) else []

def solve (n : Nat) (t : Option Rat) (s : List Equation) (r : Nat) (qs : List Station) : Column :=
  match t with
  | none => []
  | some t => if proper n s then qs.flatMap (Station.run n t s r) else []

private theorem ring_ops : Compatible (Ops.ring Rat) (Poly.ops 0) (fun a b : Rat => a = b) where
  const _ := rfl
  scale _ _ _ h := h ▸ rfl
  add h k := h ▸ k ▸ rfl
  mul h k := h ▸ k ▸ rfl

theorem Expr.within {p : Jet → Bool} {v w : Jet → Rat} (e : Expr Jet) (he : e.all p = true)
    {r : Nat} (hr : e.order < r) (h : ∀ d, p d = true → d.time < r → v d = w d) :
    e.eval (Ops.ring Rat) v = e.eval (Poly.ops 0) w := by
  induction e with
  | const c => rfl
  | atom d => exact h d he hr
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    have := Bool.and_eq_true_iff.mp he
    have lt := Nat.max_lt.mp hr
    simp only [eval, ha this.1 lt.1, hb this.2 lt.2]
    rfl
  | pow a k ha =>
    change Ops.power _ (a.eval _ v) k = Ops.power _ (a.eval _ w) k
    rw [ha he hr]
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (Rat.mul _) (ih he hr)

theorem Station.exact {n : Nat} {t : Rat} {s : List Equation} (hs : proper n s = true) (r : Nat)
    (q : Station) : q.read n t s r = q.run n t s r := by
  simp only [read, run]
  split
  · rename_i t₁ x _ _
    have same : Ends n s r (solution n t (coordinate x) s) ↔ closes n t (coordinate x) s r = true := by
      rw [closes_iff hs]
      have eq {i : Nat} {e : Equation} (he : s[i]? = some e) :
          solution n t (coordinate x) s i = limit Rat n t (coordinate x) s i :=
        unique hs (solution_solves hs) (existence hs) (List.getElem?_eq_some_iff.mp he).1
      exact ⟨fun h i e he => eq he ▸ h i e he, fun h i e he => (eq he).symm ▸ h i e he⟩
    split
    · rfl
    split
    · refine report_congr fun e mem he => ?_
      refine e.within he (Nat.lt_succ_of_le (order_le_horizon mem)) fun d hd lt => ?_
      exact (solution_solves hs).value hs hd lt
    by_cases h : Ends n s r (solution n t (coordinate x) s)
    · rw [ite_eq_left h, ite_eq_left (same.mp h)]
      refine report_congr fun e _ he => ?_
      exact e.within he (Nat.lt_succ_self _) fun d hd _ => after_exact hs h _ hd
    · rw [ite_eq_right h, ite_eq_right (fun c => h (same.mpr c))]
  · rfl

theorem exact (n : Nat) (t : Option Rat) (s : List Equation) (r : Nat) (qs : List Station) :
    reading n t s r qs = solve n t s r qs := by
  cases t with
  | none => rfl
  | some t =>
    simp only [reading, solve]
    split
    · rename_i hs
      exact congrArg (fun f => qs.flatMap f) (funext fun q => q.exact hs r)
    · rfl

end Problema.Evolution

namespace Problema.Standard.Evolutions

structure Input where
  dimension : Nat
  start : Option Rat
  system : List Evolution.Equation
  steps : Nat
  stations : List Evolution.Station
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Evolution.reading i.dimension i.start i.system i.steps i.stations) i.bound

def run (i : Input) :=
  Rationals.solve
    (Fraction.domain (Evolution.solve i.dimension i.start i.system i.steps i.stations)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound
    (Evolution.exact i.dimension i.start i.system i.steps i.stations)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Evolutions
