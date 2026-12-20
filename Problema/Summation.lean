import Problema.Standard

namespace Problema.Summation

/-- Finite sum in the stated order, including the empty interval. -/
def total (n : Nat) (f : Nat → Rat) := ((List.range n).map f).sum

theorem extend (n : Nat) (f : Nat → Rat) : total (n+1) f = total n f + f n := by
  simp [total,List.range_succ,List.sum_append,Rat.add_zero]

theorem telescope (n : Nat) (f : Nat → Rat) :
    total n (fun i => f (i+1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp [total]; grind
  | succ n ih => rw [extend,ih]; grind

/-- Compute a binomial coefficient in work depending only on the lower index. -/
def choose (n : Nat) : Nat → Rat
  | 0 => 1
  | k+1 => choose n k * ((n : Rat) - k) / ((k : Rat) + 1)

private theorem nz (k : Nat) : (k : Rat) + 1 ≠ 0 := by
  rw [← Rat.natCast_ofNat (a := 1), ← Rat.natCast_add, ← Rat.natCast_ofNat (a := 0)]
  exact mt Rat.natCast_inj.mp (Nat.succ_ne_zero k)

theorem advance (n k : Nat) :
    choose n (k+1) * ((k : Rat) + 1) = choose n k * ((n : Rat) - k) := by
  rw [choose,Rat.div_mul_cancel (nz k)]

private theorem origin (k : Nat) : choose 0 (k+1) = 0 := by
  induction k with
  | zero => simp [choose,Rat.div_def]; grind
  | succ k ih => rw [choose,ih]; simp [Rat.div_def]

theorem pascal (n k : Nat) :
    choose (n+1) (k+1) = choose n (k+1) + choose n k := by
  induction k with
  | zero => simp [choose,Rat.natCast_add,Rat.div_def]; grind
  | succ k ih =>
    have h := advance n k
    have hu := advance n (k+1)
    have hv := advance (n+1) (k+1)
    rw [ih] at hv
    have hn := Rat.mul_inv_cancel _ (nz (k+1))
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at hu hv hn
    grind

/-- The sums of q^i times the binomial basis. The case q=1 uses
    the hockey-stick identity. Otherwise apply summation by parts. -/
def weight (q : Rat) (n : Nat) : Nat → Rat
  | 0 => if q = 1 then choose n 1 else (q^n - 1) / (q-1)
  | k+1 => if q = 1 then choose n (k+2)
    else (q^n * choose n (k+1) - q * weight q n k) / (q-1)

private theorem unit (n : Nat) : (1 : Rat)^n = 1 := by
  induction n with
  | zero => rw [Rat.pow_zero]
  | succ n ih => rw [Rat.pow_succ,ih,Rat.mul_one]

theorem weight_exact (q : Rat) (n k : Nat) :
    total n (fun i => q^i * choose i k) = weight q n k := by
  by_cases h : q = 1
  · subst q
    have e : weight 1 n k = choose n (k+1) := by cases k <;> simp [weight]
    rw [e]
    clear e
    induction n with
    | zero => rw [origin]; rfl
    | succ n ih => rw [extend,ih,unit,Rat.one_mul,pascal]
  have ne : q-1 ≠ 0 := by grind
  induction k with
  | zero =>
    have step : total n (fun i => q^i * choose i 0) * (q-1) = q^n - 1 := by
      induction n with
      | zero => simp [total,Rat.pow_zero]; grind
      | succ n ih => rw [extend,choose,Rat.pow_succ]; grind
    rw [weight,ite_eq_right h,← step,Rat.mul_div_cancel ne]
  | succ k ih =>
    have step : total n (fun i => q^i * choose i (k+1)) * (q-1) =
        q^n * choose n (k+1) - q * total n (fun i => q^i * choose i k) := by
      clear ih
      induction n with
      | zero => simp [total,origin]; grind
      | succ n ih => rw [extend,extend,pascal,Rat.pow_succ]; grind
    rw [weight,ite_eq_right h,← ih,← step,Rat.mul_div_cancel ne]

/-- Ordinary power coefficients, constant term first. -/
def poly (x : Rat) : List Rat → Rat
  | [] => 0
  | c :: cs => c + x * poly x cs

def dot (b : Nat → Rat) (k : Nat) : List Rat → Rat
  | [] => 0
  | c :: cs => c * b k + dot b (k+1) cs

def bump (c : Rat) : List Rat → List Rat
  | [] => [c]
  | d :: ds => (c+d) :: ds

theorem bump_exact (b : Nat → Rat) (k : Nat) (c : Rat) (cs : List Rat) :
    dot b k (bump c cs) = c * b k + dot b k cs := by
  cases cs <;> simp only [bump,dot] <;> grind

/-- Multiply a Newton expansion starting at index k by a+h*i. -/
def affine (a h : Rat) (k : Nat) : List Rat → List Rat
  | [] => []
  | c :: cs =>
    ((a+h*k)*c) :: bump (h*((k : Rat)+1)*c) (affine a h (k+1) cs)

theorem affine_exact (a h : Rat) (n k : Nat) (cs : List Rat) :
    dot (choose n) k (affine a h k cs) = (a+h*n) * dot (choose n) k cs := by
  induction cs generalizing k with
  | nil => simp [dot,affine]
  | cons c cs ih =>
    rw [affine,dot,bump_exact,ih,dot]
    have := advance n k
    grind

def expand (a h : Rat) : List Rat → List Rat
  | [] => []
  | c :: cs => bump c (affine a h 0 (expand a h cs))

theorem newton (a h : Rat) (n : Nat) (cs : List Rat) :
    dot (choose n) 0 (expand a h cs) = poly (a+h*n) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [expand,bump_exact,affine_exact,ih,choose,poly,Rat.mul_one]

private theorem distribute (n : Nat) (u v : Nat → Rat) (c : Rat) :
    total n (fun i => c * u i + v i) = c * total n u + total n v := by
  induction n with
  | zero => simp [total]; grind
  | succ n ih => rw [extend,ih,extend,extend]; grind

theorem dot_exact (n k : Nat) (q : Rat) (cs : List Rat) :
    total n (fun i => q^i * dot (choose i) k cs) = dot (weight q n) k cs := by
  induction cs generalizing k with
  | nil =>
    simp only [dot,Rat.mul_zero]
    induction n with
    | zero => rfl
    | succ n ih => rw [extend,ih,Rat.add_zero]
  | cons c cs ih =>
    have e (i : Nat) : q^i * dot (choose i) k (c :: cs) =
        c * (q^i * choose i k) + q^i * dot (choose i) (k+1) cs := by
      rw [dot]; grind
    simp only [e]
    rw [distribute,weight_exact,ih,dot]

/-- Every arithmetic grid and geometric weight, including q=0 and q=1. -/
theorem closed_form (n : Nat) (a h q : Rat) (cs : List Rat) :
    total n (fun i => q^i * poly (a+h*i) cs) = dot (weight q n) 0 (expand a h cs) := by
  rw [← dot_exact]
  simp only [newton]

/-- Pointwise combinations and arbitrary total forward differences. -/
inductive Series where
  | grid (a h q : Rat) (cs : List Rat)
  | delta (f : Nat → Rat)
  | add (x y : Series)
  | sub (x y : Series)

def Series.term : Series → Nat → Rat
  | .grid a h q cs, i => (if q = 1 then 1 else q^i) * poly (a+h*i) cs
  | .delta f, i => f (i+1) - f i
  | .add x y, i => x.term i + y.term i
  | .sub x y, i => x.term i - y.term i

def Series.reduce (n : Nat) : Series → Rat
  | .grid a h q cs => dot (weight q n) 0 (expand a h cs)
  | .delta f => f n - f 0
  | .add x y => x.reduce n + y.reduce n
  | .sub x y => x.reduce n - y.reduce n

theorem Series.correct (n : Nat) (s : Series) : total n s.term = s.reduce n := by
  induction s with
  | grid a h q cs =>
    have e : (grid a h q cs).term = fun i : Nat => q^i * poly (a+h*i) cs := by
      funext i
      by_cases hq : q = 1 <;> simp only [term,hq,unit,↓reduceIte]
    rw [e,closed_form,reduce]
  | delta f => exact telescope n f
  | add x y hx hy | sub x y hx hy =>
    rw [reduce,← hx,← hy]
    clear hx hy
    induction n with
    | zero => simp [total]; grind
    | succ n ih => rw [extend,ih,extend,extend,term]; grind

/-- Undefined data makes that series unavailable even on an empty range. -/
def grid (a h q : Option Rat) (cs : List (Option Rat)) : Option Series := do
  return .grid (← a) (← h) (← q) (← cs.mapM id)

def delta (s : Option Series) : Option Series := s.map fun x => .delta x.term

def add (s t : Option Series) : Option Series := do return .add (← s) (← t)
def sub (s t : Option Series) : Option Series := do return .sub (← s) (← t)

abbrev Query := Nat × Option Series

def reading (qs : List Query) := qs.map fun (n,s) => s.map fun x => total n (Series.term x)
def solve (qs : List Query) := qs.map fun (n,s) => s.map (Series.reduce n)

theorem exact (qs : List Query) : reading qs = solve qs := by
  simp only [reading,solve,Series.correct]

end Problema.Summation

namespace Problema.Standard.Summations

structure Input where
  queries : List Summation.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (Summation.reading i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Summation.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Summation.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Summations
