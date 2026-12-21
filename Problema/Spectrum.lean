import Problema.Standard
import Problema.Matrix

namespace Problema.Spectrum

abbrev Square := Matrix.Table 2 2
abbrev Pair := Rat × Rat

def Eigenvector (a : Square) (t : Rat) (v : Pair) : Prop :=
  (v.1 ≠ 0 ∨ v.2 ≠ 0) ∧
  a 0 0 * v.1 + a 0 1 * v.2 = t * v.1 ∧ a 1 0 * v.1 + a 1 1 * v.2 = t * v.2

instance (a : Square) (t : Rat) (v : Pair) : Decidable (Eigenvector a t v) := by
  unfold Eigenvector
  infer_instance

def Eigenvalue (a : Square) (t : Rat) := ∃ v, Eigenvector a t v

def characteristic (a : Square) (t : Rat) :=
  (t - a 0 0) * (t - a 1 1) - a 0 1 * a 1 0

/-- Rotate the first nonzero row of A - tI. Use the first axis for a scalar matrix. -/
def vector (a : Square) (t : Rat) : Pair :=
  if a 0 1 ≠ 0 ∨ t ≠ a 0 0 then (a 0 1, t - a 0 0)
  else if t ≠ a 1 1 ∨ a 1 0 ≠ 0 then (t - a 1 1, a 1 0)
  else (1, 0)

theorem vector_exact (a : Square) (t : Rat) (h : characteristic a t = 0) :
    Eigenvector a t (vector a t) := by
  unfold characteristic at h
  unfold vector
  split
  · simp only [Eigenvector]; grind
  split <;> simp only [Eigenvector] <;> grind

theorem characteristic_iff (a : Square) (t : Rat) :
    characteristic a t = 0 ↔ Eigenvalue a t := by
  refine ⟨fun h => ⟨_, vector_exact a t h⟩, ?_⟩
  rintro ⟨v,hv⟩
  unfold Eigenvector at hv
  have x : characteristic a t * v.1 = 0 := by unfold characteristic; grind
  have y : characteristic a t * v.2 = 0 := by unfold characteristic; grind
  rw [Rat.mul_eq_zero] at x y
  grind

private theorem sqrt_square (n : Nat) : Nat.sqrt (n ^ 2) = n := by
  rw [show n ^ 2 = n * n by simp [Nat.pow_succ]]
  have h := (Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (n * n)))
  have g := Nat.lt_succ_sqrt (n * n)
  rw [Nat.mul_self_lt_mul_self_iff] at g
  omega

/-- A reduced rational square already has a square numerator and denominator. -/
def radical (q : Rat) := mkRat q.num.natAbs.sqrt q.den.sqrt

theorem radical_square (r : Rat) (hr : 0 ≤ r) : radical (r ^ 2) = r := by
  simp only [radical, Rat.num_pow, Rat.den_pow, Int.natAbs_pow, sqrt_square,
    Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr), Rat.mkRat_self]

theorem radical_nonneg (q : Rat) : 0 ≤ radical q := by
  rw [radical, ← Rat.divInt_ofNat]
  exact Rat.divInt_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem radical_complete (q r : Rat) (h : r ^ 2 = q) :
    r = radical q ∨ r = -radical q := by
  subst q
  rcases (Rat.le_total : 0 ≤ r ∨ r ≤ 0) with hr | hr
  · exact Or.inl (radical_square r hr).symm
  have hn : 0 ≤ -r := by grind
  have he : r ^ 2 = (-r) ^ 2 := by grind
  rw [he, radical_square (-r) hn]
  grind

def trace (a : Square) := a 0 0 + a 1 1
def discriminant (a : Square) := (a 0 0 - a 1 1) ^ 2 + 4 * a 0 1 * a 1 0

def endpoints (a : Square) : Option Pair :=
  let r := radical (discriminant a)
  if r ^ 2 = discriminant a then some ((trace a - r) / 2, (trace a + r) / 2)
  else none

def IsSpectrum (a : Square) (p : Pair) :=
  p.1 ≤ p.2 ∧ ∀ t, Eigenvalue a t ↔ t = p.1 ∨ t = p.2

theorem square_iff (a : Square) (t : Rat) :
    Eigenvalue a t ↔ (2*t - trace a) ^ 2 = discriminant a := by
  rw [← characteristic_iff]
  unfold characteristic trace discriminant
  grind

private theorem found (a : Square) (p : Pair) (h : endpoints a = some p) :
    IsSpectrum a p := by
  unfold endpoints at h
  dsimp only at h
  split at h
  · cases h
    have := radical_nonneg (discriminant a)
    refine ⟨by dsimp only; grind, fun t => ?_⟩
    rw [square_iff]
    dsimp only
    constructor
    · intro he
      have := radical_complete _ _ he
      grind
    · grind
  · contradiction

theorem absent (a : Square) (h : endpoints a = none) (t : Rat) : ¬ Eigenvalue a t := by
  unfold endpoints at h
  dsimp only at h
  split at h
  · contradiction
  intro he
  have hs := (square_iff _ _).mp he
  have := radical_complete _ _ hs
  grind

theorem endpoints_iff (a : Square) (p : Pair) : endpoints a = some p ↔ IsSpectrum a p := by
  refine ⟨found a p, fun hp => ?_⟩
  cases h : endpoints a with
  | none => exact absurd ((hp.2 p.1).mpr (.inl rfl)) (absent a h _)
  | some q =>
    have hq := found a q h
    have eq (t : Rat) := (hp.2 t).symm.trans (hq.2 t)
    have h₁ := eq p.1
    have h₂ := eq p.2
    have h₃ := eq q.1
    have h₄ := eq q.2
    have := hp.1
    have := hq.1
    congr 1
    exact Prod.ext (by grind) (by grind)

def Independent (v w : Pair) : Prop := v.1*w.2 ≠ w.1*v.2

def Diagonalizable (a : Square) :=
  ∃ x y v w, Eigenvector a x v ∧ Eigenvector a y w ∧ Independent v w

def Scalar (a : Square) := a 0 1 = 0 ∧ a 1 0 = 0 ∧ a 0 0 = a 1 1

instance (a : Square) : Decidable (Scalar a) := by
  unfold Scalar
  infer_instance

theorem independent {a : Square} {x y : Rat} {v w : Pair}
    (hv : Eigenvector a x v) (hw : Eigenvector a y w) (h : x ≠ y) : Independent v w := by
  unfold Eigenvector at hv hw
  intro hd
  have h₁ : v.1 * w.2 = w.1 * v.2 := hd
  have hx : (x-y) * (v.1*w.1) = 0 := by grind
  have hy : (x-y) * (v.2*w.2) = 0 := by grind
  simp only [Rat.mul_eq_zero] at hx hy
  grind

theorem repeated {a : Square} {t : Rat} {v w : Pair}
    (hv : Eigenvector a t v) (hw : Eigenvector a t w) (h : Independent v w) : Scalar a := by
  unfold Eigenvector at hv hw
  unfold Independent at h
  let d := v.1*w.2 - w.1*v.2
  have hd : d ≠ 0 := by unfold d; grind
  have h₁ : (a 0 0 - t) * d = 0 := by unfold d; grind
  have h₂ : (a 1 1 - t) * d = 0 := by unfold d; grind
  have h₃ : a 1 0 * d = 0 := by unfold d; grind
  have h₄ : a 0 1 * d = 0 := by unfold d; grind
  simp only [Rat.mul_eq_zero] at h₁ h₂ h₃ h₄
  unfold Scalar
  grind

def left (a : Square) (p : Pair) : Pair :=
  if p.1 = p.2 then (1,0) else vector a p.1

def right (a : Square) (p : Pair) : Pair :=
  if p.1 = p.2 then (0,1) else vector a p.2

def splitPair (a : Square) : Option Pair :=
  (endpoints a).filter fun p => decide (p.1 ≠ p.2 ∨ Scalar a)

theorem split_basis {a : Square} {p : Pair} (h : splitPair a = some p) :
    Eigenvector a p.1 (left a p) ∧ Eigenvector a p.2 (right a p) ∧
    Independent (left a p) (right a p) := by
  simp only [splitPair, Option.filter_eq_some_iff, decide_eq_true_eq, endpoints_iff] at h
  have e₁ := (h.1.2 p.1).mpr (.inl rfl)
  have e₂ := (h.1.2 p.2).mpr (.inr rfl)
  by_cases he : p.1 = p.2
  · have hs := h.2.resolve_left (by simp [he])
    rw [← characteristic_iff] at e₁
    unfold Scalar at hs
    unfold characteristic at e₁
    simp only [left, right, he, ite_true, Eigenvector, Independent]
    grind
  · have v := vector_exact _ _ ((characteristic_iff _ _).mpr e₁)
    have w := vector_exact _ _ ((characteristic_iff _ _).mpr e₂)
    simp only [left, right, he, ite_false]
    exact ⟨v, w, independent v w he⟩

theorem split_iff (a : Square) (p : Pair) :
    splitPair a = some p ↔ IsSpectrum a p ∧ Diagonalizable a := by
  constructor
  · intro h
    obtain ⟨v,w,i⟩ := split_basis h
    exact ⟨(endpoints_iff a p).mp (Option.filter_eq_some_iff.mp h).1, _, _, _, _, v, w, i⟩
  · rintro ⟨hp,x,y,v,w,hv,hw,hi⟩
    simp only [splitPair, Option.filter_eq_some_iff, decide_eq_true_eq, endpoints_iff]
    refine ⟨hp, ?_⟩
    by_cases h : p.1 = p.2
    case neg => exact .inl h
    right
    have hx := (hp.2 x).mp ⟨_,hv⟩
    have hy := (hp.2 y).mp ⟨_,hw⟩
    have he : x = y := by grind
    subst y
    exact repeated hv hw hi

theorem diagonalizable_iff (a : Square) : (splitPair a).isSome ↔ Diagonalizable a := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨p,hp⟩
    exact ((split_iff _ _).mp hp).2
  · intro hd
    cases h : endpoints a with
    | none =>
      obtain ⟨x,_,v,_,hv,_⟩ := hd
      exact absurd ⟨v,hv⟩ (absent a h x)
    | some p => exact ⟨p, (split_iff _ _).mpr ⟨found a p h,hd⟩⟩

def coord (v : Pair) (i : Fin 2) := if i.val = 0 then v.1 else v.2

def columns (v w : Pair) : Square := fun i j =>
  if j.val = 0 then coord v i else coord w i

def basis (a : Square) (p : Pair) := columns (left a p) (right a p)
def diagonal (p : Pair) := columns (p.1,0) (0,p.2)

private theorem basis_mul {a : Square} {p : Pair} (h : splitPair a = some p) :
    Matrix.mul a (basis a p) = Matrix.mul (basis a p) (diagonal p) := by
  obtain ⟨v,w,_⟩ := split_basis h
  unfold Eigenvector at v w
  simp [funext_iff, Fin.forall_fin_succ, Matrix.mul, Matrix.sum, List.ofFn_succ, basis,
    columns, coord, diagonal, Fin.succ_zero_eq_one, Rat.add_zero, Rat.zero_add]
  grind

theorem diagonalization {a : Square} {p : Pair} (h : splitPair a = some p) :
    ∃ b, Matrix.IsInverse (basis a p) b ∧
      a = Matrix.mul (Matrix.mul (basis a p) (diagonal p)) b := by
  have hi := (split_basis h).2.2
  have hd : Matrix.det (by decide) (basis a p) ≠ 0 := by
    unfold Independent at hi
    simp [Matrix.det, basis, columns, coord]
    grind
  have inv : Matrix.IsInverse (basis a p)
      (Matrix.scale (Matrix.det (by decide) (basis a p))⁻¹ (Matrix.adj (by decide) (basis a p))) := by
    rw [← Matrix.inverse_iff (by decide)]
    simp only [Matrix.invert, hd, ite_false]
  refine ⟨_,inv,?_⟩
  rw [← basis_mul h, Matrix.associative, inv.1, Matrix.right_unit]

/-- The projection fixes its eigenspace and kills every other eigenvector. -/
def Projects (a : Square) (t : Rat) (b : Square) :=
  ∀ s v, Eigenvector a s v →
    b 0 0 * v.1 + b 0 1 * v.2 = (if s = t then v.1 else 0) ∧
    b 1 0 * v.1 + b 1 1 * v.2 = (if s = t then v.2 else 0)

def projector (a : Square) (p : Pair) (t : Rat) : Square :=
  let u := if t = p.1 then p.2 else p.1
  if t = u then Matrix.unit 2
  else fun i j => (a i j - u * Matrix.unit 2 i j) / (t - u)

private theorem component (a b x y t u s : Rat) (h : a*x + b*y = s*x)
    (hs : s = t ∨ s = u) (hne : t ≠ u) :
    (a-u)/(t-u)*x + b/(t-u)*y = if s = t then x else 0 := by
  have hn : t-u ≠ 0 := by grind
  have ha := Rat.div_mul_cancel (a := a-u) hn
  have hb := Rat.div_mul_cancel (a := b) hn
  have hc : ((a-u)/(t-u)*x + b/(t-u)*y - (if s = t then x else 0)) * (t-u) = 0 := by
    split <;> grind
  rw [Rat.mul_eq_zero] at hc
  grind

theorem projector_exact {a : Square} {p : Pair} {t : Rat} (h : splitPair a = some p)
    (ht : Eigenvalue a t) : Projects a t (projector a p t) := by
  intro s v hv
  have hp := ((split_iff _ _).mp h).1
  have he := (hp.2 t).mp ht
  have hs := (hp.2 s).mp ⟨_,hv⟩
  let u := if t = p.1 then p.2 else p.1
  have hsu : s = t ∨ s = u := by unfold u; grind
  have hpj : projector a p t = if t = u then Matrix.unit 2
      else fun i j => (a i j - u * Matrix.unit 2 i j) / (t - u) := rfl
  rw [hpj]
  by_cases hn : t = u
  · have eq : s = t := by grind
    simp [hn, eq, Matrix.unit, Rat.add_zero, Rat.zero_add]
  · have h₁ := component _ _ _ _ t u _ hv.2.1 hsu hn
    have h₂ := component (a 1 1) (a 1 0) v.2 v.1 t u s
      (by rw [Rat.add_comm]; exact hv.2.2) hsu hn
    simp [hn, Matrix.unit, show ∀ x : Rat, x - 0 = x by grind, h₁]
    exact (Rat.add_comm _ _).trans h₂

private theorem row_unique (v w : Pair) (x y : Rat) (hi : Independent v w)
    (hv : x*v.1 + y*v.2 = 0) (hw : x*w.1 + y*w.2 = 0) : x = 0 ∧ y = 0 := by
  unfold Independent at hi
  have h₁ : x * (v.1*w.2 - w.1*v.2) = 0 := by grind
  have h₂ : y * (v.1*w.2 - w.1*v.2) = 0 := by grind
  simp only [Rat.mul_eq_zero] at h₁ h₂
  grind

theorem projector_unique {a b c : Square} {t : Rat} (hd : Diagonalizable a)
    (hb : Projects a t b) (hc : Projects a t c) : b = c := by
  obtain ⟨x,y,v,w,hv,hw,hi⟩ := hd
  have bv := hb x v hv
  have cv := hc x v hv
  have bw := hb y w hw
  have cw := hc y w hw
  have h₁ := row_unique v w (b 0 0 - c 0 0) (b 0 1 - c 0 1) hi (by grind) (by grind)
  have h₂ := row_unique v w (b 1 0 - c 1 0) (b 1 1 - c 1 1) hi (by grind) (by grind)
  simp [funext_iff, Fin.forall_fin_succ, Fin.succ_zero_eq_one]
  grind

def projection (a : Square) (t : Rat) : Option Square :=
  if characteristic a t = 0 then (splitPair a).map fun p => projector a p t
  else none

theorem projection_iff (a : Square) (t : Rat) (b : Square) :
    projection a t = some b ↔ Diagonalizable a ∧ Eigenvalue a t ∧ Projects a t b := by
  unfold projection
  split
  · rename_i h
    have he := (characteristic_iff _ _).mp h
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨((split_iff _ _).mp hp).2, he, projector_exact hp he⟩
    · rintro ⟨hd,_,hb⟩
      obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp ((diagonalizable_iff _).mpr hd)
      exact ⟨p,hp,projector_unique hd (projector_exact hp he) hb⟩
  · rename_i hn
    simp [← characteristic_iff, hn]

open Classical in
private noncomputable def select {α : Type} (P : α → Prop) : Option α :=
  if h : ∃ x, P x then some (Classical.choose h) else none

private theorem select_exact {α : Type} {P : α → Prop} {x : Option α}
    (h : ∀ y, x = some y ↔ P y) : select P = x := by
  unfold select
  split
  · rename_i he
    exact ((h _).mpr (Classical.choose_spec he)).symm
  · rename_i hn
    cases x with
    | none => rfl
    | some y => exact absurd ⟨y,(h y).mp rfl⟩ hn

inductive Query where
  | eigenvalues
  | eigenvector (t : Option Rat) (i : Fin 2)
  | eigenpair (t x y : Option Rat)
  | diagonalizable
  | diagonal (i : Fin 2)
  | basis (i j : Fin 2)
  | projector (t : Option Rat) (i j : Fin 2)

def roots (p : Option Pair) := p.toList.flatMap fun q => [some q.1, some q.2]

open Classical in
noncomputable def Query.read (a : Square) : Query → List (Option Rat)
  | .eigenvalues => roots (select (IsSpectrum a))
  | .eigenvector t i => [t.bind fun x =>
      if Eigenvalue a x then some (coord (vector a x) i) else none]
  | .eigenpair t x y => [do
      let v := (← x, ← y)
      return if Eigenvector a (← t) v then 1 else 0]
  | .diagonalizable => [some (if Diagonalizable a then 1 else 0)]
  | .diagonal i => [(select (fun p => IsSpectrum a p ∧ Diagonalizable a)).map fun p => coord p i]
  | .basis i j => [(select (fun p => IsSpectrum a p ∧ Diagonalizable a)).map fun p =>
      Spectrum.basis a p i j]
  | .projector t i j => [t.bind fun x =>
      (select (fun b => Diagonalizable a ∧ Eigenvalue a x ∧ Projects a x b)).map fun b => b i j]

def Query.eval (a : Square) : Query → List (Option Rat)
  | .eigenvalues => roots (endpoints a)
  | .eigenvector t i => [t.bind fun x =>
      if characteristic a x = 0 then some (coord (vector a x) i) else none]
  | .eigenpair t x y => [do
      let v := (← x, ← y)
      return if Eigenvector a (← t) v then 1 else 0]
  | .diagonalizable => [some (if (splitPair a).isSome then 1 else 0)]
  | .diagonal i => [(splitPair a).map fun p => coord p i]
  | .basis i j => [(splitPair a).map fun p => Spectrum.basis a p i j]
  | .projector t i j => [t.bind fun x => (projection a x).map fun b => b i j]

theorem Query.correct (a : Square) (q : Query) : q.read a = q.eval a := by
  cases q <;> simp only [read, eval, select_exact (endpoints_iff a), select_exact (split_iff a),
    select_exact (projection_iff a _)]
  all_goals simp only [← characteristic_iff, ← diagonalizable_iff]

noncomputable def reading (rows : List (List (Option Rat))) (qs : List Query) :=
  (Matrix.literal 2 2 rows).toList.flatMap fun a => qs.flatMap (Query.read a)

def solve (rows : List (List (Option Rat))) (qs : List Query) :=
  (Matrix.literal 2 2 rows).toList.flatMap fun a => qs.flatMap (Query.eval a)

theorem exact (rows : List (List (Option Rat))) (qs : List Query) :
    reading rows qs = solve rows qs := by
  rw [reading, solve, show Query.read = Query.eval from funext fun a => funext (Query.correct a)]

end Problema.Spectrum

namespace Problema.Standard.Spectra

structure Input where
  rows : List (List (Option Rat))
  queries : List Spectrum.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Spectrum.reading i.rows i.queries) i.bound

def run (i : Input) := Rationals.solve (Fraction.domain (Spectrum.solve i.rows i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Spectrum.exact i.rows i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Spectra
