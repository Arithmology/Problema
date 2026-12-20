import Problema.Standard
import Problema.Polynomial
import Problema.PolynomialRoot

namespace Problema.PolySystem

/-- Each term is a coefficient and its vector of exponents. A row lists
    the coefficients below the implicit leading 1, constant term first. -/
abbrev Poly := List (Rat × List Nat)
abbrev Row := List Poly

structure System where
  rows : List Row
  zeros : List Poly
  image : Poly

abbrev Sparse := List (Option Rat × List Nat)

def input (rows : List (List Sparse)) (zeros : List Sparse) (image : Sparse) : Option System := do
  let read := fun (p : Sparse) => p.mapM fun (c,k) => c.map (·, k)
  return ⟨← rows.mapM (List.mapM read), ← zeros.mapM read, ← read image⟩

def eval (xs : List Rat) (p : Poly) : Rat :=
  (p.map fun (c,k) => c * Polynomial.weight k (fun i => xs[i]?.getD 0)).sum

/-- Ordinary sum of powers, starting at exponent i. -/
def powerSum (x : Rat) (i : Nat) : List Rat → Rat
  | [] => 0
  | c :: cs => c * x^i + powerSum x (i+1) cs

def equation (pre : List Rat) (r : Row) (x : Rat) : Prop :=
  powerSum x 0 (r.map (eval pre)) + x^r.length = 0

/-- Simultaneous equations on unrestricted rational tuples. The coefficient
    of each power in row i may depend on all coordinates preceding i. -/
def triangular (pre : List Rat) (rs : List Row) (xs : List Rat) : Prop :=
  xs.length = rs.length ∧ ∀ (i : Nat) r x, rs[i]? = some r → xs[i]? = some x →
    equation (pre ++ xs.take i) r x

def satisfies (s : System) (xs : List Rat) : Prop :=
  triangular [] s.rows xs ∧ ∀ p ∈ s.zeros, eval xs p = 0

private theorem series (x : Rat) (cs : List Rat) (i : Nat) :
    powerSum x i cs = x^i * PolynomialRoot.eval x cs := by
  induction cs generalizing i with
  | nil => simp [powerSum, PolynomialRoot.eval, Rat.mul_zero]
  | cons c cs ih =>
    rw [powerSum, ih, Rat.pow_succ, PolynomialRoot.eval, Rat.mul_add, Rat.mul_assoc,
      Rat.mul_comm c]

private theorem monic (x : Rat) (cs : List Rat) :
    PolynomialRoot.eval x (cs ++ [1]) = PolynomialRoot.eval x cs + x^cs.length := by
  induction cs with
  | nil => simp [PolynomialRoot.eval, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
  | cons c cs ih =>
    rw [List.cons_append, PolynomialRoot.eval, ih, PolynomialRoot.eval, List.length_cons,
      Rat.pow_succ, Rat.mul_add, Rat.add_assoc, Rat.mul_comm x (x ^ cs.length)]

/-- The reference checks the ordinary power sum on rational candidates. -/
def expanded (cs : List Rat) : List Rat :=
  (PolynomialRoot.candidates false (PolynomialRoot.clearDen (cs ++ [1]))).filter fun x =>
    powerSum x 0 cs + x^cs.length == 0

private theorem expanded_eq (cs : List Rat) :
    expanded cs = PolynomialRoot.roots false (cs ++ [1]) := by
  simp [expanded, PolynomialRoot.roots, PolynomialRoot.allZero, PolynomialRoot.inDomain,
    series, monic, Rat.one_mul]

def roots : List Rat → List Rat
  | [c] => [-c]
  | cs => expanded cs

private theorem root_equation (cs : List Rat) (x : Rat) :
    x ∈ roots cs ↔ PolynomialRoot.eval x (cs ++ [1]) = 0 := by
  unfold roots
  split
  · simp [PolynomialRoot.eval, Rat.mul_zero, Rat.add_zero, Rat.mul_one]
    grind
  · simp [expanded_eq, PolynomialRoot.roots_iff, PolynomialRoot.allZero, PolynomialRoot.inDomain]

theorem roots_iff (pre : List Rat) (r : Row) (x : Rat) :
    x ∈ roots (r.map (eval pre)) ↔ equation pre r x := by
  simp [root_equation, equation, series, monic, Rat.one_mul]

/-- Linear substitution needs no divisor search. At higher degrees use the
    rational root theorem and the homogeneous integer test. -/
def eliminate : List Rat → List Rat
  | [c] => [-c]
  | cs => PolynomialRoot.compute .rational (cs ++ [1])

theorem eliminate_exact (cs : List Rat) : roots cs = eliminate cs := by
  unfold roots eliminate
  split
  · rfl
  · exact (expanded_eq cs).trans (PolynomialRoot.computed .rational (cs ++ [1]))

def extend (f : List Rat → List Rat) (pre : List Rat) : List Row → List (List Rat)
  | [] => [[]]
  | r :: rs => (f (r.map (eval pre))).flatMap fun x =>
      (extend f (pre ++ [x]) rs).map (x :: ·)

private theorem step (pre : List Rat) (r : Row) (rs : List Row) (x : Rat) (xs : List Rat) :
    triangular pre (r :: rs) (x :: xs) ↔
      equation pre r x ∧ triangular (pre ++ [x]) rs xs := by
  simp only [triangular, List.length_cons, Nat.succ.injEq]
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨by simpa using h 0 r x rfl rfl, hl, ?_⟩
    intro i p y hi hy
    simpa using h (i+1) p y (by simpa using hi) (by simpa using hy)
  · rintro ⟨hx,hl,h⟩
    refine ⟨hl, ?_⟩
    intro i p y hi hy
    cases i with
    | zero =>
      simp at hi hy
      subst p y
      simpa using hx
    | succ i =>
      simpa using h i p y (by simpa using hi) (by simpa using hy)

theorem extend_iff (pre : List Rat) (rs : List Row) (xs : List Rat) :
    xs ∈ extend roots pre rs ↔ triangular pre rs xs := by
  induction rs generalizing pre xs with
  | nil => simp [extend, triangular]
  | cons r rs ih =>
    cases xs with
    | nil => simp [extend, triangular]
    | cons x xs =>
      simp [extend, List.mem_flatMap, List.mem_map, roots_iff, ih, step]

def project (f : List Rat → List Rat) (s : System) : List (Option Rat) :=
  ((extend f [] s.rows).filter fun xs => s.zeros.all fun p => eval xs p == 0).map
    fun xs => some (eval xs s.image)

def reading (s : Option System) := (s.map (project roots)).getD []
def solve (s : Option System) := (s.map (project eliminate)).getD []

theorem exact (s : Option System) : reading s = solve s := by
  rw [reading, solve, show roots = eliminate from funext eliminate_exact]

/-- Every solution of the original equations contributes its image, and
    every result comes from a solution. No box or coordinate grid occurs. -/
theorem solve_iff (s : System) (y : Rat) :
    some y ∈ solve (some s) ↔ ∃ xs, satisfies s xs ∧ eval xs s.image = y := by
  rw [← exact]
  simp [reading, project, List.mem_map, extend_iff, satisfies]

end Problema.PolySystem

namespace Problema.Standard.PolySystems

structure Input where
  system : Option PolySystem.System
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (PolySystem.reading i.system) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (PolySystem.solve i.system)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (PolySystem.exact i.system)

theorem complete : Complete reference run := composable.1

end Problema.Standard.PolySystems
