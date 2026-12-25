import Problema.Numbers
import Problema.Polynomial

namespace Problema.Number

/-- All lists of length k with entries from xs. -/
def vectors {R : Type} (xs : List R) : Nat → List (List R)
  | 0 => [[]]
  | k+1 => xs.flatMap fun x => (vectors xs k).map (x :: ·)

theorem mem_vectors {R : Type} (xs v : List R) (h : ∀ a ∈ v, a ∈ xs) :
    v ∈ vectors xs v.length := by
  induction v with
  | nil => simp [vectors]
  | cons a v ih =>
    simp only [List.length_cons, vectors, List.mem_flatMap, List.mem_map]
    exact ⟨a, h a (by simp), v, ih fun b hb => h b (by simp [hb]), rfl⟩

/-- Every element of an extension whose base has the listed elements. -/
def every {R : Type} (xs : List R) (m : List R) : List (Extension m) :=
  (vectors xs m.length).filterMap fun v => if h : v.length = m.length then some ⟨v, h⟩ else none

theorem every_complete {R : Type} {xs : List R} (h : ∀ a, a ∈ xs) (m : List R) (v : Extension m) :
    v ∈ every xs m := by
  simp only [every, List.mem_filterMap]
  refine ⟨v.val, ?_, ?_⟩
  · have := mem_vectors xs v.val fun a _ => h a
    rwa [v.property] at this
  · split
    · rfl
    · rename_i ne; exact absurd v.property ne

/-- An exact commutative ring: decidable equality and rational coordinates,
    its adjoined roots from the last one down, division where the ring
    defines it, and a complete list of elements when the ring is finite. -/
structure Ring where
  carrier : Type
  ring : Lean.Grind.CommRing carrier
  exact : Exact carrier
  roots : List carrier
  divide : carrier → carrier → Option carrier
  elements : Option (List carrier)
  complete : ∀ l, elements = some l → ∀ a, a ∈ l

attribute [instance] Ring.ring Ring.exact

instance (R : Ring) : DecidableEq R.carrier := R.exact.same

/-- The integers, without division. -/
def integers : Ring :=
  ⟨Int, inferInstance, inferInstance, [], fun _ _ => none, none, by simp⟩

/-- The residues modulo n, without division. -/
def residues (n : Nat) [NeZero n] : Ring :=
  ⟨Fin n, inferInstance, inferInstance, [], fun _ _ => none, some (List.finRange n),
    fun l h a => by cases h; exact List.mem_finRange a⟩

/-- A field as a ring: x / y for y ≠ 0. -/
def Field.ring (K : Field) (elements : Option (List K.carrier))
    (complete : ∀ l, elements = some l → ∀ a, a ∈ l) : Ring :=
  ⟨K.carrier, inferInstance, inferInstance, K.root.toList,
    fun x y => if y = 0 then none else some (x / y), elements, complete⟩

/-- A field without a list of its elements: the rationals and number fields. -/
def Field.infinite (K : Field) : Ring := K.ring none fun _ h => by cases h

/-- The integers modulo a prime, as a ring. -/
def prime (p : Nat) (h : Prime p) : Ring :=
  (modulo p h).ring (some (List.finRange p)) fun l e a => by cases e; exact List.mem_finRange a

/-- A finite field with p^d elements, as a ring. -/
def galois (p : Nat) (h : Prime p) (m : List (modulo p h).carrier)
    (irreducible : Extension.Irreducible m) : Ring :=
  (adjoin (modulo p h) m irreducible).ring (some (every (List.finRange p) m))
    fun l e v => by cases e; exact every_complete List.mem_finRange m v

/-- Integers in a ring. -/
def Ring.ints (R : Ring) (cs : List Int) : List R.carrier :=
  cs.map fun c => Lean.Grind.Ring.intCast.intCast c

/-- A root of any monic polynomial, without division. -/
def extend (R : Ring) (m : List R.carrier) : Ring :=
  ⟨Extension m, inferInstance, inferInstance,
    Extension.shift (Extension.constant 1) :: R.roots.map Extension.constant,
    fun _ _ => none, R.elements.map fun l => every l m,
    fun l h v => by
      cases e : R.elements with
      | none => rw [e] at h; cases h
      | some k =>
        rw [e] at h
        cases h
        exact every_complete (R.complete k e) m v⟩

/-- A root of a monic polynomial with integer coefficients. -/
def extendInts (R : Ring) (cs : List Int) : Ring := extend R (R.ints cs)

/-- Ring scalars: integers, the adjoined roots and the ring operations. -/
inductive Scalar where
  | int (n : Int)
  | root (level : Nat)
  | neg (a : Scalar)
  | add (a b : Scalar)
  | sub (a b : Scalar)
  | mul (a b : Scalar)
  | div (a b : Scalar)
  | pow (a : Scalar) (n : Nat)

/-- A missing root and division outside a field are undefined. -/
def Scalar.value (R : Ring) : Scalar → Option R.carrier
  | .int n => some (Lean.Grind.Ring.intCast.intCast n)
  | .root k => R.roots[k]?
  | .neg a => (a.value R).map fun x => -x
  | .add a b => (a.value R).bind fun x => (b.value R).map fun y => x + y
  | .sub a b => (a.value R).bind fun x => (b.value R).map fun y => x - y
  | .mul a b => (a.value R).bind fun x => (b.value R).map fun y => x * y
  | .div a b => (a.value R).bind fun x => (b.value R).bind fun y => R.divide x y
  | .pow a n => (a.value R).map fun x => x ^ n

end Problema.Number

namespace Problema.RingPolynomial

open Lean.Grind

set_option linter.unusedSectionVars false

abbrev Key (n : Nat) := Polynomial.Key n
abbrev Table (n : Nat) (R : Type) := List (Key n × R)
abbrev Point (R : Type) := Nat → R

section
variable {R : Type} [CommRing R] [DecidableEq R] {n : Nat}

def weight : List Nat → Point R → R
  | [], _ => 1
  | k :: ks, x => x 0 ^ k * weight ks (fun i => x (i+1))

private theorem weight_unit (n : Nat) (x : Point R) :
    weight (Polynomial.unitKey n).val x = 1 := by
  unfold Polynomial.unitKey
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, weight, ih, Semiring.pow_zero]; grind

private theorem weight_times (a b : Key n) (x : Point R) :
    weight (Polynomial.times a b).val x = weight a.val x * weight b.val x := by
  have aux (u v : List Nat) (p : Point R) (h : u.length = v.length) :
      weight (List.zipWith (· + ·) u v) p = weight u p * weight v p := by
    induction u generalizing v p with
    | nil => cases v <;> simp_all [weight] <;> grind
    | cons k ks ih =>
      cases v with
      | nil => simp at h
      | cons j js =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        rw [List.zipWith_cons_cons, weight, weight, weight, Semiring.pow_add, ih _ _ h]
        grind
  exact aux _ _ _ (a.property.trans b.property.symm)

private theorem weight_congr (a : List Nat) (x y : Point R)
    (h : ∀ i < a.length, x i = y i) : weight a x = weight a y := by
  induction a generalizing x y with
  | nil => rfl
  | cons k ks ih =>
    rw [weight, weight, h 0 (by simp), ih (fun i => x (i+1)) (fun i => y (i+1))
      fun i hi => h (i+1) (by simp; omega)]

def test (a : Table n R) (f : Key n → R) : R :=
  (a.map fun t => t.2 * f t.1).sum

def coefficient (a : Table n R) (k : Key n) : R :=
  test a fun j => if j = k then 1 else 0

def atPoint (a : Table n R) (x : Point R) := test a (fun k => weight k.val x)

def insert (p : Key n × R) : Table n R → Table n R
  | [] => if p.2 = 0 then [] else [p]
  | q :: qs =>
    if p.1 = q.1 then
      if p.2 + q.2 = 0 then qs else (p.1, p.2 + q.2) :: qs
    else q :: insert p qs

def group (a : Table n R) := a.foldr insert []

private theorem test_cons (p : Key n × R) (a : Table n R) (f : Key n → R) :
    test (p :: a) f = p.2 * f p.1 + test a f := by
  simp [test]

private theorem test_nil (f : Key n → R) : test ([] : Table n R) f = 0 := rfl

theorem group_exact (a : Table n R) (f : Key n → R) : test (group a) f = test a f := by
  have one (p : Key n × R) (b : Table n R) :
      test (insert p b) f = p.2 * f p.1 + test b f := by
    induction b with
    | nil =>
      rw [insert]
      split
      · rename_i h; rw [test_nil, h]; grind
      · rw [test_cons, test_nil]
    | cons q qs ih =>
      rw [insert]
      split
      · rename_i h
        split
        · rename_i e
          rw [test_cons, h]
          have : p.2 * f q.1 + q.2 * f q.1 = (p.2 + q.2) * f q.1 := by grind
          rw [← Semiring.add_assoc, this, e]; grind
        · rw [test_cons, test_cons, h]; grind
      · rw [test_cons, ih, test_cons]; grind
  induction a with
  | nil => rfl
  | cons p ps ih =>
    change test (insert p (group ps)) f = _
    rw [one, ih, test_cons]

def negate (a : Table n R) : Table n R := a.map fun p => (p.1, -p.2)

def product (a b : Table n R) : Table n R :=
  a.flatMap fun p => b.map fun q => (Polynomial.times p.1 q.1, p.2 * q.2)

private theorem test_add (a b : Table n R) (f : Key n → R) :
    test (a ++ b) f = test a f + test b f := by
  induction a with
  | nil => rw [List.nil_append, test_nil]; grind
  | cons p ps ih => rw [List.cons_append, test_cons, test_cons, ih]; grind

private theorem test_neg (a : Table n R) (f : Key n → R) :
    test (negate a) f = -test a f := by
  induction a with
  | nil => rw [negate, List.map_nil, test_nil]; grind
  | cons p ps ih =>
    rw [negate, List.map_cons, test_cons, ← negate, ih, test_cons]; grind

private theorem test_mul (a b : Table n R) (f : Key n → R) :
    test (product a b) f = test a (fun j => test b (fun k => f (Polynomial.times j k))) := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    have one : test (b.map (fun q => (Polynomial.times p.1 q.1, p.2 * q.2))) f =
        p.2 * test b (fun k => f (Polynomial.times p.1 k)) := by
      clear ih
      induction b with
      | nil => rw [List.map_nil, test_nil, test_nil]; grind
      | cons q qs step => rw [List.map_cons, test_cons, step, test_cons]; grind
    rw [product, List.flatMap_cons, test_add, one, ← product, ih, test_cons]

private theorem test_scale (a : Table n R) (r : R) (f : Key n → R) :
    test a (fun k => r * f k) = r * test a f := by
  induction a with
  | nil => rw [test_nil, test_nil]; grind
  | cons p ps ih => rw [test_cons, ih, test_cons]; grind

private theorem eval_mul (a b : Table n R) (x : Point R) :
    atPoint (product a b) x = atPoint a x * atPoint b x := by
  simp only [atPoint, test_mul, weight_times, test_scale]
  have : ∀ j : Key n, weight j.val x * test b (fun k => weight k.val x) =
      test b (fun k => weight k.val x) * weight j.val x := fun _ => CommSemiring.mul_comm _ _
  simp only [this, test_scale]
  exact CommSemiring.mul_comm _ _

/-- Direct algebraic syntax, independent of coefficient collection. -/
inductive Expr (n : Nat) (R : Type) where
  | const (r : R)
  | monomial (k : Key n)
  | add (p q : Expr n R)
  | mul (p q : Expr n R)
  | pow (p : Expr n R) (degree : Nat)

def Expr.sub (p q : Expr n R) := p.add (.mul (.const (-1)) q)

def Expr.eval (x : Point R) : Expr n R → R
  | .const r => r
  | .monomial k => weight k.val x
  | .add p q => p.eval x + q.eval x
  | .mul p q => p.eval x * q.eval x
  | .pow p k => p.eval x ^ k

private def power (reduce : Table n R → Table n R) (a : Table n R) : Nat → Table n R
  | 0 => [(Polynomial.unitKey n, 1)]
  | k+1 => reduce (product (power reduce a k) a)

/-- Full distributive expansion, keeping multiplicities. -/
def Expr.expand : Expr n R → Table n R
  | .const r => [(Polynomial.unitKey n, r)]
  | .monomial k => [(k, 1)]
  | .add p q => p.expand ++ q.expand
  | .mul p q => product p.expand q.expand
  | .pow p k => power id p.expand k

/-- Sparse expansion, combining like terms after every operation. -/
def Expr.normalize : Expr n R → Table n R
  | .const r => group [(Polynomial.unitKey n, r)]
  | .monomial k => [(k, 1)]
  | .add p q => group (p.normalize ++ q.normalize)
  | .mul p q => group (product p.normalize q.normalize)
  | .pow p k => power group p.normalize k

theorem Expr.evaluate (p : Expr n R) (x : Point R) : atPoint p.expand x = p.eval x := by
  induction p with
  | const => rw [expand, eval, atPoint, test_cons, test_nil, weight_unit]; grind
  | monomial => rw [expand, eval, atPoint, test_cons, test_nil]; grind
  | add p q l r => rw [expand, eval, atPoint, test_add, ← atPoint, ← atPoint, l, r]
  | mul p q l r => rw [expand, eval, eval_mul, l, r]
  | pow p k ih =>
    rw [expand, eval]
    induction k with
    | zero => rw [power, atPoint, test_cons, test_nil, weight_unit, Semiring.pow_zero]; grind
    | succ k step => rw [power, id_eq, eval_mul, step, ih, Semiring.pow_succ]

theorem Expr.preserve (p : Expr n R) (f : Key n → R) :
    test p.expand f = test p.normalize f := by
  induction p generalizing f with
  | const => rw [expand, normalize, group_exact]
  | monomial => rfl
  | add p q l r => rw [expand, normalize, group_exact, test_add, test_add, l, r]
  | mul p q l r => simp only [expand, normalize, group_exact, test_mul, l, r]
  | pow p k ih =>
    rw [expand, normalize]
    induction k generalizing f with
    | zero => rfl
    | succ k step => simp only [power, id_eq, group_exact, test_mul, step, ih]

theorem Expr.coefficients (p : Expr n R) (k : Key n) :
    coefficient p.expand k = coefficient p.normalize k := p.preserve _

theorem Expr.normalization (p : Expr n R) (x : Point R) :
    atPoint p.normalize x = p.eval x := by
  rw [← p.evaluate]
  exact (p.preserve _).symm

theorem Expr.eval_congr (p : Expr n R) (x y : Point R) (h : ∀ i < n, x i = y i) :
    p.eval x = p.eval y := by
  induction p with
  | const => rfl
  | monomial k => exact weight_congr k.val x y fun i hi => h i (k.property ▸ hi)
  | add p q l r => rw [eval, eval, l, r]
  | mul p q l r => rw [eval, eval, l, r]
  | pow p k ih => rw [eval, eval, ih]

def agrees (a b : Table n R) : Bool :=
  ((a ++ b).map Prod.fst).all fun k => coefficient a k == coefficient b k

private theorem absent (a : Table n R) (k : Key n) (h : k ∉ a.map Prod.fst) :
    coefficient a k = 0 := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, _root_.not_or] at h
    specialize ih h.2
    rw [coefficient, test_cons, ← coefficient, ih, ite_eq_right (Ne.symm h.1)]
    grind

theorem agrees_iff (a b : Table n R) :
    agrees a b ↔ (∀ k, coefficient a k = coefficient b k) := by
  simp only [agrees, List.all_eq_true, beq_iff_eq, List.map_append, List.mem_append]
  refine ⟨fun h k => ?_, fun h k _ => h k⟩
  by_cases e : k ∈ a.map Prod.fst ∨ k ∈ b.map Prod.fst
  · exact h k e
  · rw [absent a k (_root_.not_or.mp e).1, absent b k (_root_.not_or.mp e).2]

/-- A point from listed coordinates; later coordinates are zero. -/
def point (v : List R) : Point R := fun i => v.getD i 0

/-- Agreement at every listed point of a finite ring. -/
def everywhere (elements : List R) (a b : Table n R) : Bool :=
  (Number.vectors elements n).all fun v => atPoint a (point v) == atPoint b (point v)

theorem everywhere_iff (elements : List R) (complete : ∀ a, a ∈ elements) (p q : Expr n R) :
    everywhere elements p.normalize q.normalize ↔ ∀ x, p.eval x = q.eval x := by
  simp only [everywhere, List.all_eq_true, beq_iff_eq, Expr.normalization]
  refine ⟨fun h x => ?_, fun h v _ => h _⟩
  let v := (List.range n).map x
  have len : v.length = n := by simp [v]
  have mem := Number.mem_vectors elements v fun a _ => complete a
  rw [len] at mem
  have same : ∀ i < n, x i = point v i := fun i hi => by
    simp [point, v, List.getD_eq_getElem?_getD, hi]
  rw [p.eval_congr x _ same, q.eval_congr x _ same]
  exact h v mem

section
variable [Exact R]

/-- One rational coordinate of a ring element. -/
def view (part : Nat) (r : R) : Option Rat := (Exact.parts r)[part]?

/-- Distinct values of one coordinate of the nonzero coefficients. -/
private def spectrum (part : Nat) (a : Table n R) :=
  Fraction.domain (a.map fun t =>
    let r := coefficient a t.1
    if r = 0 then none else view part r)

private def place (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: place x ys

private theorem place_perm (x : Rat) (ys : List Rat) : (place x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [place]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

private theorem ordered (xs : List Rat) :
    (xs.foldr place []).Pairwise (· ≤ ·) ∧ (xs.foldr place []).Perm xs := by
  have step (x : Rat) (ys : List Rat) (h : ys.Pairwise (· ≤ ·)) :
      (place x ys).Pairwise (· ≤ ·) := by
    induction ys with
    | nil => simp [place]
    | cons y ys ih =>
      have hy := List.pairwise_cons.mp h
      rw [place]
      split
      · rename_i le
        refine List.pairwise_cons.mpr ⟨?_, h⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le
        · exact Rat.le_trans le (hy.1 _ hz)
      · rename_i gt
        refine List.pairwise_cons.mpr ⟨?_, ih hy.2⟩
        intro z hz
        rcases List.mem_cons.mp ((place_perm x ys).mem_iff.mp hz) with rfl | hz
        · exact Rat.le_of_lt (Rat.not_le.mp gt)
        · exact hy.1 _ hz
  induction xs with
  | nil => simp
  | cons x xs ih => exact ⟨step x _ ih.1, (place_perm x _).trans (ih.2.cons x)⟩

def coefficients (part : Nat) (a : Table n R) := (spectrum part a).values.foldr place []

private theorem spectrum_mem (part : Nat) (a : Table n R) (r : Rat) :
    r ∈ (spectrum part a).values ↔ ∃ k, coefficient a k ≠ 0 ∧ view part (coefficient a k) = some r := by
  rw [(spectrum part a).mem]
  change some r ∈ a.map _ ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨p, _, eq⟩
    dsimp only at eq
    split at eq
    · contradiction
    · rename_i h
      exact ⟨p.1, h, eq⟩
  · rintro ⟨k, h, e⟩
    have mem : k ∈ a.map Prod.fst := Classical.byContradiction fun ne => h (absent _ _ ne)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    exact ⟨p, hp, by dsimp only; rw [ite_eq_right h, e]⟩

theorem coefficients_exact (part : Nat) (p : Expr n R) :
    coefficients part p.expand = coefficients part p.normalize := by
  have l := ordered (spectrum part p.expand).values
  have r := ordered (spectrum part p.normalize).values
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => Rat.le_antisymm) l.1 r.1 ?_
  refine l.2.trans (List.Perm.trans ?_ r.2.symm)
  apply (List.perm_ext_iff_of_nodup (spectrum part p.expand).distinct
    (spectrum part p.normalize).distinct).mpr
  intro x
  simp only [spectrum_mem, p.coefficients]

inductive Query (n : Nat) (R : Type) where
  | coefficient (k : Key n)
  | coefficients
  | identity (q : Option (Expr n R))
  | functional (q : Option (Expr n R))
  | evaluate (xs : List (Option R))

private def points (n : Nat) (xs : List (Option R)) : Option (Point R) :=
  if xs.length = n then (xs.mapM id).map point else none

open Classical in
/-- Formal identity compares coefficients. Functional identity compares
    values at every point and is reported only for finite rings. -/
noncomputable def Query.read (part : Nat) (elements : Option (List R)) (p : Expr n R) :
    Query n R → List (Option Rat)
  | .coefficient k => [view part (RingPolynomial.coefficient p.expand k)]
  | .coefficients => (RingPolynomial.coefficients part p.expand).map some
  | .identity q => [q.map fun r => if agrees p.expand r.expand then 1 else 0]
  | .functional q => match elements with
    | none => [none]
    | some _ => [q.map fun r => if ∀ x, p.eval x = r.eval x then 1 else 0]
  | .evaluate xs => [(points n xs).bind fun x => view part (p.eval x)]

def Query.run (part : Nat) (elements : Option (List R)) (a : Table n R) :
    Query n R → List (Option Rat)
  | .coefficient k => [view part (RingPolynomial.coefficient a k)]
  | .coefficients => (RingPolynomial.coefficients part a).map some
  | .identity q => [q.map fun r => if agrees a r.normalize then 1 else 0]
  | .functional q => match elements with
    | none => [none]
    | some l => [q.map fun r => if everywhere l a r.normalize then 1 else 0]
  | .evaluate xs => [(points n xs).bind fun x => view part (atPoint a x)]

noncomputable def readAll (part : Nat) (elements : Option (List R)) (n : Nat)
    (p : Option (Expr n R)) (qs : List (Query n R)) :=
  match p with
  | none => []
  | some t => qs.flatMap (Query.read part elements t)

def runAll (part : Nat) (elements : Option (List R)) (n : Nat)
    (p : Option (Expr n R)) (qs : List (Query n R)) :=
  match p with
  | none => []
  | some t => qs.flatMap (Query.run part elements t.normalize)

theorem same (part : Nat) (elements : Option (List R))
    (complete : ∀ l, elements = some l → ∀ a, a ∈ l) (n : Nat)
    (p : Option (Expr n R)) (qs : List (Query n R)) :
    readAll part elements n p qs = runAll part elements n p qs := by
  cases p with
  | none => rfl
  | some t =>
    have h : Query.read part elements t = Query.run part elements t.normalize := by
      funext q
      cases q with
      | coefficient k => rw [Query.read, Query.run, t.coefficients]
      | coefficients => rw [Query.read, Query.run, coefficients_exact]
      | evaluate xs => simp only [Query.read, Query.run, ← t.normalization]
      | identity r =>
        cases r with
        | none => rfl
        | some s =>
          have iff : agrees t.expand s.expand ↔ agrees t.normalize s.normalize := by
            simp only [agrees_iff, t.coefficients, s.coefficients]
          simp only [Query.read, Query.run, Option.map_some, iff]
      | functional r =>
        cases e : elements with
        | none => rfl
        | some l =>
          cases r with
          | none => rfl
          | some s =>
            have iff := everywhere_iff l (complete l e) t s
            simp only [Query.read, Query.run, Option.map_some]
            by_cases w : ∀ x, t.eval x = s.eval x
            · rw [ite_eq_left_of_eq_true _ _ (eq_true w), ite_eq_left_of_eq_true _ _ (eq_true (iff.mpr w))]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false w),
                ite_eq_right_of_eq_false _ _ (eq_false (mt iff.mp w))]
    rw [readAll, runAll, h]

end
end

/-- The family over a ring bundle. -/
noncomputable def reading (R : Number.Ring) (part n : Nat)
    (p : Option (Expr n R.carrier)) (qs : List (Query n R.carrier)) : List (Option Rat) :=
  readAll part R.elements n p qs

def solve (R : Number.Ring) (part n : Nat)
    (p : Option (Expr n R.carrier)) (qs : List (Query n R.carrier)) : List (Option Rat) :=
  runAll part R.elements n p qs

theorem exact (R : Number.Ring) (part n : Nat)
    (p : Option (Expr n R.carrier)) (qs : List (Query n R.carrier)) :
    reading R part n p qs = solve R part n p qs :=
  same part R.elements R.complete n p qs

end Problema.RingPolynomial

namespace Problema.Standard.RingPolynomials

structure Input where
  ring : Number.Ring
  part : Nat
  n : Nat
  expression : Option (RingPolynomial.Expr n ring.carrier)
  queries : List (RingPolynomial.Query n ring.carrier)
  bound : Option Rat

noncomputable def reference (i : Input) :=
  Rationals.values (RingPolynomial.reading i.ring i.part i.n i.expression i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain
    (RingPolynomial.solve i.ring i.part i.n i.expression i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound
    (RingPolynomial.exact i.ring i.part i.n i.expression i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.RingPolynomials
