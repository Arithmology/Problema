import Problema.Standard

namespace Problema

open Lean.Grind

/-- Polynomials in a root r of x^d + m[d-1] x^(d-1) + … + m[0], given by the
    coefficients of 1, r, …, r^(d-1). -/
def Extension {R : Type} (m : List R) := {v : List R // v.length = m.length}

namespace Extension

section
variable {R : Type} [CommRing R] {m : List R}

def coeff (v : Extension m) (i : Nat) : R := v.val.getD i 0

theorem ext {u v : Extension m} (h : ∀ i, i < m.length → u.coeff i = v.coeff i) : u = v := by
  apply Subtype.ext
  apply List.ext_getElem (u.property.trans v.property.symm)
  intro i a b
  simpa [coeff, List.getD_eq_getElem?_getD, a, b] using h i (u.property ▸ a)

def add (u v : Extension m) : Extension m :=
  ⟨List.zipWith (· + ·) u.val v.val, by simp [u.property, v.property]⟩
def scale (c : R) (v : Extension m) : Extension m := ⟨v.val.map (c * ·), by simp [v.property]⟩
def zero : Extension m := ⟨List.replicate m.length 0, by simp⟩
/-- An element of the ring below. -/
def constant (c : R) : Extension m := ⟨(c :: List.replicate m.length 0).take m.length, by simp⟩

/-- Multiplication by the root. -/
def shift (v : Extension m) : Extension m :=
  let top := v.coeff (m.length-1)
  ⟨List.zipWith (fun a c => a - top * c) (0 :: v.val) m, by simp [v.property]⟩

/-- Multiplication by a polynomial in the root. -/
def act : List R → Extension m → Extension m
  | [], _ => zero
  | a :: as, v => add (scale a v) (shift (act as v))

theorem coeff_add (u v : Extension m) (i : Nat) : (add u v).coeff i = u.coeff i + v.coeff i := by
  simp only [add, coeff, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hi : i < m.length
  · simp [u.property, v.property, hi]
  · simp [u.property, v.property, hi]; grind
theorem coeff_scale (c : R) (v : Extension m) (i : Nat) : (scale c v).coeff i = c * v.coeff i := by
  simp only [scale, coeff, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v.val[i]? <;> simp <;> grind
theorem coeff_zero (i : Nat) : (zero : Extension m).coeff i = 0 := by
  simp [zero, coeff, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl
theorem coeff_constant (c : R) (i : Nat) (hi : i < m.length) :
    (constant c : Extension m).coeff i = if i = 0 then c else 0 := by
  cases i with
  | zero => simp [constant, coeff, List.getD_eq_getElem?_getD, hi]
  | succ i =>
    simp [constant, coeff, List.getD_eq_getElem?_getD, hi]
theorem coeff_shift (v : Extension m) (i : Nat) (hi : i < m.length) :
    (shift v).coeff i = (if i = 0 then 0 else v.coeff (i-1)) - v.coeff (m.length-1) * m.getD i 0 := by
  have a : i < v.val.length + 1 := by rw [v.property]; omega
  cases i with
  | zero => simp [shift, coeff, List.getD_eq_getElem?_getD, List.getElem?_zipWith, hi]
  | succ i =>
    have b : i < v.val.length := by omega
    simp [shift, coeff, List.getD_eq_getElem?_getD, List.getElem?_zipWith, b, hi]

macro "entries" : tactic => `(tactic| (
  apply ext; intro i hi
  simp only [coeff_add, coeff_scale, coeff_zero, coeff_constant _ _ hi, coeff_shift _ _ hi]
  grind))

theorem shift_add (u v : Extension m) : shift (add u v) = add (shift u) (shift v) := by entries
theorem shift_scale (c : R) (v : Extension m) : shift (scale c v) = scale c (shift v) := by entries
theorem shift_zero : shift (zero : Extension m) = zero := by entries
theorem scale_add (c : R) (u v : Extension m) : scale c (add u v) = add (scale c u) (scale c v) := by entries
theorem scale_scale (c d : R) (v : Extension m) : scale c (scale d v) = scale (c*d) v := by entries
theorem add_zero (v : Extension m) : add v zero = v := by entries
theorem zero_add (v : Extension m) : add zero v = v := by entries
theorem scale_zero (c : R) : scale c (zero : Extension m) = zero := by entries
private theorem exchange (a b c d : Extension m) :
    add (add a b) (add c d) = add (add a c) (add b d) := by entries

theorem act_add (a : List R) (u v : Extension m) : act a (add u v) = add (act a u) (act a v) := by
  induction a with
  | nil => exact (add_zero _).symm
  | cons a as ih => simp only [act, ih, scale_add, shift_add, exchange]
theorem act_scale (a : List R) (c : R) (v : Extension m) : act a (scale c v) = scale c (act a v) := by
  induction a with
  | nil => exact (scale_zero _).symm
  | cons a as ih =>
    simp only [act, ih, scale_add, shift_scale, scale_scale]
    rw [show a*c = c*a by grind]
theorem act_shift (a : List R) (v : Extension m) : act a (shift v) = shift (act a v) := by
  induction a with
  | nil => exact shift_zero.symm
  | cons a as ih => simp only [act, ih, shift_add, shift_scale]
theorem act_zero (a : List R) : act a (zero : Extension m) = zero := by
  induction a with
  | nil => rfl
  | cons a as ih => rw [act, ih, shift_zero, scale_zero, add_zero]

/-- Polynomials in the root commute. -/
theorem act_act (a b : List R) (v : Extension m) : act a (act b v) = act b (act a v) := by
  induction a with
  | nil => exact (act_zero b).symm
  | cons a as ih => simp only [act, ih, act_add, act_scale, act_shift]

/-- Applied to one, a polynomial of low degree gives its own coefficients. -/
theorem act_low (a : List R) (h : a.length ≤ m.length) (i : Nat) (hi : i < m.length) :
    (act a (constant 1 : Extension m)).coeff i = a.getD i 0 := by
  induction a generalizing i with
  | nil => rw [act, coeff_zero]; rfl
  | cons a as ih =>
    simp only [List.length_cons] at h
    have last := ih (by omega) (m.length-1) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at last
    rw [act, coeff_add, coeff_scale, coeff_constant _ _ hi, coeff_shift _ _ hi, last]
    cases i with
    | zero => simp [List.getD_eq_getElem?_getD]; grind
    | succ i =>
      rw [Nat.add_sub_cancel, ih (by omega) i (by omega)]
      simp [List.getD_eq_getElem?_getD]; grind

theorem act_one (v : Extension m) : act v.val (constant 1) = v :=
  ext fun i hi => act_low _ (Nat.le_of_eq v.property) i hi

def mul (u v : Extension m) : Extension m := act u.val v

theorem mul_comm (u v : Extension m) : mul u v = mul v u := by
  have h := act_act u.val v.val (constant 1 : Extension m)
  rwa [act_one, act_one] at h
theorem mul_assoc (u v w : Extension m) : mul (mul u v) w = mul u (mul v w) := by
  rw [mul_comm, mul_comm v w]
  exact act_act w.val u.val v

theorem add_comm (u v : Extension m) : add u v = add v u := by entries
theorem add_assoc (u v w : Extension m) : add (add u v) w = add u (add v w) := by entries
theorem constant_add (a b : R) : (constant (a+b) : Extension m) = add (constant a) (constant b) := by entries
theorem constant_zero : (constant 0 : Extension m) = zero := by entries
theorem constant_scale (a b : R) : scale a (constant b : Extension m) = constant (a*b) := by entries
theorem mul_constant (c : R) (v : Extension m) : mul v (constant c) = scale c v := by
  rw [show (constant c : Extension m) = scale c (constant 1) by entries, mul, act_scale, act_one]

attribute [local instance] Semiring.natCast Ring.intCast

instance : CommRing (Extension m) where
  add := add
  mul := mul
  natCast := ⟨fun n => constant (n : R)⟩
  ofNat n := ⟨constant (OfNat.ofNat n)⟩
  nsmul := ⟨fun n v => mul (constant (n : R)) v⟩
  npow := ⟨fun v n => n.rec (constant 1) fun _ w => mul w v⟩
  neg v := scale (-1) v
  sub u v := add u (scale (-1) v)
  intCast := ⟨fun n => constant (n : R)⟩
  zsmul := ⟨fun n v => mul (constant (n : R)) v⟩
  add_zero v := by
    change add v (constant 0) = v
    rw [constant_zero, add_zero]
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one v := act_one v
  one_mul v := (mul_comm (constant 1) v).trans (act_one v)
  left_distrib u v w := act_add u.val v w
  right_distrib u v w := by
    change mul (add u v) w = add (mul u w) (mul v w)
    rw [mul_comm, mul_comm u, mul_comm v]
    exact act_add w.val u v
  mul_zero v := by
    change act v.val (constant 0) = constant 0
    rw [constant_zero, act_zero]
  zero_mul v := by
    change mul (constant 0) v = constant 0
    rw [mul_comm, constant_zero]
    exact act_zero v.val
  mul_comm := mul_comm
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change constant (OfNat.ofNat (n+1)) = add (constant (OfNat.ofNat n)) (constant 1 : Extension m)
    rw [← constant_add, Semiring.ofNat_succ]
  ofNat_eq_natCast n := congrArg constant (Semiring.ofNat_eq_natCast n)
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel v := by
    change add (scale (-1) v) v = constant 0
    entries
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n v := by
    change mul (constant ((-n : Int) : R)) v = scale (-1) (mul (constant (n : R)) v)
    rw [mul_comm, mul_constant, mul_comm, mul_constant, Ring.intCast_neg]
    entries
  zsmul_natCast_eq_nsmul n v := by
    change mul (constant ((n : Int) : R)) v = mul (constant (n : R)) v
    congr 2
    exact Ring.intCast_natCast n
  intCast_ofNat n := congrArg constant (Ring.intCast_ofNat n)
  intCast_neg n := by
    change constant ((-n : Int) : R) = scale (-1) (constant (n : R) : Extension m)
    rw [Ring.intCast_neg]
    entries


theorem act_null (n : Nat) (v : Extension m) : act (List.replicate n 0) v = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, act, ih, shift_zero]; entries
theorem act_padded (f : List R) (n : Nat) (v : Extension m) :
    act (f ++ List.replicate n 0) v = act f v := by
  induction f with
  | nil => exact act_null n v
  | cons a f ih => rw [List.cons_append, act, act, ih]
theorem act_zip (a b : List R) (h : a.length = b.length) (v : Extension m) :
    act (List.zipWith (· + ·) a b) v = add (act a v) (act b v) := by
  induction a generalizing b with
  | nil => cases b <;> first | contradiction | exact (add_zero _).symm
  | cons a as ih =>
    cases b with
    | nil => contradiction
    | cons b bs =>
      rw [List.zipWith_cons_cons, act, act, act, ih bs (by simpa using h), shift_add]
      entries
theorem act_map (c : R) (f : List R) (v : Extension m) :
    act (f.map (c * ·)) v = scale c (act f v) := by
  induction f with
  | nil => exact (scale_zero c).symm
  | cons a f ih => rw [List.map_cons, act, act, ih, shift_scale]; entries

/-- The monic polynomial with lower coefficients g divides f. -/
def Divides (g f : List R) : Prop := act f (constant 1 : Extension g) = zero

theorem Divides.kills {g f : List R} (h : Divides g f) (v : Extension g) : act f v = zero := by
  rw [← act_one v, act_act, h, act_zero]

/-- Division by a monic polynomial, from the highest coefficient down. -/
def quotient (g : List R) : List R → List R
  | [] => []
  | _ :: f => (act f (constant 1 : Extension g)).coeff (g.length-1) :: quotient g f

private theorem act_monic (g : List R) (t : R) (u : List R) (h : u.length = g.length+1)
    (last : u.getD g.length 0 = t) (v : Extension m) :
    act (List.zipWith (fun a c => a - t*c) u g) v =
      add (act u v) (scale (-t) (act (g ++ [1]) v)) := by
  induction g generalizing u with
  | nil =>
    match u, h with
    | [a], _ =>
      have : a = t := by simpa [List.getD_eq_getElem?_getD] using last
      subst this
      simp only [List.zipWith_nil_right, List.nil_append, act, shift_zero]
      entries
  | cons c g ih =>
    match u, h with
    | a :: u, h =>
      rw [List.zipWith_cons_cons, List.cons_append, act, act, act,
        ih u (by simpa using h) (by simpa [List.getD_eq_getElem?_getD] using last)]
      entries

private theorem act_shifted {g : List R} (hg : 0 < g.length) (r : Extension g) (v : Extension m) :
    act (shift r).val v = add (shift (act r.val v))
      (scale (-r.coeff (g.length-1)) (act (g ++ [1]) v)) := by
  have h := act_monic g (r.coeff (g.length-1)) (0 :: r.val) (by simp [r.property]) (by
    obtain ⟨k, hk⟩ : ∃ k, g.length = k+1 := ⟨g.length-1, by omega⟩
    simp [hk, coeff, List.getD_eq_getElem?_getD]) v
  rw [act] at h
  refine h.trans ?_
  entries

/-- Division with remainder, stated for every ring in which the root has an image. -/
theorem division {g : List R} (hg : 0 < g.length) (f : List R) (v : Extension m) :
    act f v = add (act (quotient g f) (act (g ++ [1]) v))
      (act (act f (constant 1 : Extension g)).val v) := by
  induction f with
  | nil => exact ((congrArg (add zero) (act_null _ v)).trans (add_zero _)).symm
  | cons a f ih =>
    have unit : act (constant 1 : Extension g).val v = v := by
      obtain ⟨k, hk⟩ : ∃ k, g.length = k+1 := ⟨g.length-1, by omega⟩
      have : (constant 1 : Extension g).val = 1 :: List.replicate k 0 := by
        simp [constant, hk, List.take_replicate]
      rw [this, act, act_null, shift_zero]; entries
    have e : act (act (a :: f) (constant 1 : Extension g)).val v =
        add (scale a v) (act (shift (act f (constant 1 : Extension g))).val v) := by
      rw [act]
      refine (act_zip _ _ ((scale a (constant 1 : Extension g)).property.trans
        (shift (act f (constant 1 : Extension g))).property.symm) v).trans ?_
      rw [show (scale a (constant 1 : Extension g)).val = (constant 1 : Extension g).val.map (a * ·) from rfl,
        act_map, unit]
    rw [e, act_shifted hg, quotient, act, act]
    conv => lhs; rw [ih, shift_add]
    entries

/-- A monic polynomial divides itself. -/
theorem divides_self (g : List R) (hg : 0 < g.length) : Divides g (g ++ [1]) := by
  cases g with
  | nil => contradiction
  | cons c g =>
    apply ext
    intro i hi
    have low (j) (hj : j < g.length+1) := act_low (m := c :: g) (g ++ [1]) (by simp) j hj
    have last := low g.length (by omega)
    rw [show (g ++ [(1 : R)]).getD g.length 0 = 1 by simp [List.getD_eq_getElem?_getD]] at last
    rw [List.cons_append, act, coeff_add, coeff_scale, coeff_constant _ _ hi,
      coeff_shift _ _ hi, coeff_zero, List.length_cons, Nat.add_sub_cancel, last]
    cases i with
    | zero => simp [List.getD_eq_getElem?_getD]; grind
    | succ i =>
      have hi : i < g.length := by simpa using hi
      rw [Nat.add_sub_cancel, low i (by omega)]
      simp [List.getD_eq_getElem?_getD, hi, List.getElem?_append_left hi]
      grind

private theorem quotient_short (g f : List R) (h : f.length ≤ g.length) :
    quotient g f = List.replicate f.length 0 := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    simp only [List.length_cons] at h
    rw [quotient, ih (by omega), act_low f (by omega) _ (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

private theorem quotient_monic {g : List R} (hg : 0 < g.length) (f : List R)
    (h : g.length ≤ f.length) :
    ∃ u : List R, u.length = f.length - g.length ∧
      quotient g (f ++ [1]) = u ++ 1 :: List.replicate g.length 0 := by
  induction f with
  | nil => exact absurd (Nat.lt_of_lt_of_le hg h) (Nat.lt_irrefl _)
  | cons a f ih =>
    rw [List.length_cons] at h ⊢
    rw [List.cons_append, quotient]
    by_cases e : g.length = f.length + 1
    · refine ⟨[], by simp [e], ?_⟩
      rw [quotient_short _ _ (by simp [e]), act_low _ (by simp [e]) _ (by omega)]
      simp [e, List.getD_eq_getElem?_getD]
    · obtain ⟨u, len, eq⟩ := ih (by omega)
      exact ⟨(act (f ++ [1]) (constant 1 : Extension g)).coeff (g.length-1) :: u,
        by rw [List.length_cons, len]; omega, by rw [eq]; rfl⟩

/-- A monic divisor of smaller degree has a monic cofactor. -/
theorem Divides.cofactor {g f : List R} (hg : 0 < g.length) (h : g.length < f.length)
    (hd : Divides g (f ++ [1])) :
    ∃ u : List R, u.length = f.length - g.length ∧ Divides u (f ++ [1]) ∧
      ∀ (m : List R) (v : Extension m), act (f ++ [1]) v = act (u ++ [1]) (act (g ++ [1]) v) := by
  obtain ⟨u, len, eq⟩ := quotient_monic hg f (by omega)
  have all (m : List R) (v : Extension m) :
      act (f ++ [1]) v = act (u ++ [1]) (act (g ++ [1]) v) := by
    rw [division hg, hd, eq, show u ++ 1 :: List.replicate g.length 0 =
      (u ++ [1]) ++ List.replicate g.length 0 by simp, act_padded]
    exact (congrArg _ (act_null _ v)).trans (add_zero _)
  refine ⟨u, len, ?_, all⟩
  rw [Divides, all]
  exact (divides_self u (by omega)).kills _

/-- No monic polynomial of smaller positive degree divides this one. -/
def Irreducible (m : List R) : Prop :=
  0 < m.length ∧ ∀ g : List R, 0 < g.length → g.length < m.length → ¬ Divides g (m ++ [1])

/-- One of two factors has at most half of the degree. -/
theorem irreducible_iff (m : List R) : Irreducible m ↔ 0 < m.length ∧
    ∀ g : List R, 0 < g.length → 2*g.length ≤ m.length → ¬ Divides g (m ++ [1]) := by
  refine and_congr_right fun hm => ⟨fun h g hg le => h g hg (by omega), fun h g hg lt hd => ?_⟩
  by_cases le : 2*g.length ≤ m.length
  · exact h g hg le hd
  · obtain ⟨u, len, hu, _⟩ := Divides.cofactor hg lt hd
    exact h u (by omega) (by omega) hu

end

section
variable {F : Type} [Field F] [DecidableEq F] {m : List F}

/-- Split off the leading coefficient, dropping zeros above it. -/
def lead : List F → Option (List F × F)
  | [] => none
  | a :: f =>
    match lead f with
    | some (g, c) => some (a :: g, c)
    | none => if a = 0 then none else some ([], a)

theorem lead_none {f : List F} (h : lead f = none) (v : Extension m) : act f v = zero := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    rw [lead] at h
    split at h
    · contradiction
    · rename_i e
      split at h
      · rename_i z
        rw [act, ih e, shift_zero, z]; entries
      · contradiction

theorem lead_some {f g : List F} {c : F} (h : lead f = some (g, c)) :
    c ≠ 0 ∧ g.length < f.length ∧
      ∀ (m : List F) (v : Extension m), act f v = act (g ++ [c]) v := by
  induction f generalizing g with
  | nil => contradiction
  | cons a f ih =>
    rw [lead] at h
    split at h
    · rename_i g' c' e
      cases h
      obtain ⟨nz, len, eq⟩ := ih e
      exact ⟨nz, by simp [len], fun m v => by rw [act, eq, List.cons_append, act]⟩
    · rename_i e
      split at h
      · contradiction
      · cases h
        exact ⟨by assumption, by simp, fun m v => by rw [act, lead_none e, List.nil_append, act, act]⟩

omit [DecidableEq F] in
private theorem act_leading {c : F} (nz : c ≠ 0) (g : List F) (v : Extension m) :
    act (g ++ [c]) v = scale c (act (g.map (c⁻¹ * ·) ++ [1]) v) := by
  induction g with
  | nil => simp only [List.map_nil, List.nil_append, act, shift_zero]; entries
  | cons a g ih =>
    rw [List.map_cons, List.cons_append, List.cons_append, act, act, ih, shift_scale]
    have := Field.mul_inv_cancel nz
    entries

/-- Extended Euclid. The values of g + r^d and of f at the root are s and t
    times one element. A constant remainder yields its inverse. -/
def euclid : Nat → List F → Extension m → List F → Extension m → Option (Extension m)
  | 0, _, _, _, _ => none
  | k+1, g, s, f, t =>
    match lead f with
    | none => none
    | some ([], c) => some (scale c⁻¹ t)
    | some (a :: h, c) =>
      let h := (a :: h).map (c⁻¹ * ·)
      let t := scale c⁻¹ t
      euclid k h t (act (g ++ [1]) (constant 1 : Extension h)).val
        (add s (scale (-1) (act (quotient h (g ++ [1])) t)))

theorem euclid_sound (a : Extension m) (k : Nat) (g : List F) (s : Extension m) (f : List F)
    (t x : Extension m) (hg : act (g ++ [1]) (constant 1) = mul a s)
    (hf : act f (constant 1) = mul a t) (h : euclid k g s f t = some x) :
    mul a x = constant 1 := by
  have scaled (c : F) (u : Extension m) : mul a (scale c u) = scale c (mul a u) := act_scale ..
  induction k generalizing g s f t with
  | zero => contradiction
  | succ k ih =>
    rw [euclid] at h
    split at h
    · contradiction
    · rename_i c e
      cases h
      have ⟨nz, _, eq⟩ := lead_some e
      rw [scaled, ← hf, eq, List.nil_append, act, act, shift_zero]
      have := Field.mul_inv_cancel nz
      entries
    · rename_i b u c e
      have ⟨nz, _, eq⟩ := lead_some e
      have unit : act ((b :: u).map (c⁻¹ * ·) ++ [1]) (constant 1 : Extension m) = mul a (scale c⁻¹ t) := by
        rw [scaled, ← hf, eq, act_leading nz]
        have := Field.mul_inv_cancel nz
        entries
      refine ih _ _ _ _ unit ?_ h
      have d := division (g := (b :: u).map (c⁻¹ * ·)) (by simp) (g ++ [1]) (constant 1 : Extension m)
      rw [hg, unit] at d
      have swap : act (quotient ((b :: u).map (c⁻¹ * ·)) (g ++ [1])) (mul a (scale c⁻¹ t)) =
          mul a (act (quotient ((b :: u).map (c⁻¹ * ·)) (g ++ [1])) (scale c⁻¹ t)) := act_act ..
      rw [swap] at d
      have sum : mul a (add s (scale (-1) (act (quotient ((b :: u).map (c⁻¹ * ·)) (g ++ [1])) (scale c⁻¹ t)))) =
          add (mul a s) (scale (-1) (mul a (act (quotient ((b :: u).map (c⁻¹ * ·)) (g ++ [1])) (scale c⁻¹ t)))) := by
        rw [← scaled]; exact act_add ..
      rw [sum, d]
      entries

theorem euclid_complete (k : Nat) (g : List F) (s : Extension m) (f : List F) (t : Extension m)
    (hk : f.length < k) (hg : 0 < g.length) (hf : f.length ≤ g.length)
    (h : euclid k g s f t = none) :
    ∃ u : List F, 0 < u.length ∧ u.length ≤ g.length ∧ Divides u (g ++ [1]) ∧ Divides u f ∧
      (lead f ≠ none → u.length < f.length) := by
  induction k generalizing g s f t with
  | zero => omega
  | succ k ih =>
    rw [euclid] at h
    split at h
    · rename_i e
      exact ⟨g, hg, Nat.le_refl _, divides_self g hg, lead_none e _, fun ne => absurd e ne⟩
    · contradiction
    · rename_i b w c e
      have ⟨nz, len, eq⟩ := lead_some e
      have size : ((b :: w).map (c⁻¹ * ·)).length = (b :: w).length := List.length_map _
      have rest := (act (g ++ [1]) (constant 1 : Extension ((b :: w).map (c⁻¹ * ·)))).property
      obtain ⟨u, pos, le, hu, hr, _⟩ := ih _ _ _ _ (by omega) (by simp) (by omega) h
      refine ⟨u, pos, by omega, ?_, ?_, fun _ => by omega⟩
      · rw [Divides, division (g := (b :: w).map (c⁻¹ * ·)) (by simp) (g ++ [1]), hu, act_zero, hr, add_zero]
      · rw [Divides, eq, act_leading nz, hu, scale_zero]

/-- The inverse in the extension, or zero when there is none. -/
def inverse (a : Extension m) : Extension m :=
  (euclid (m.length+1) m zero a.val (constant 1)).getD zero

theorem inverse_correct (h : Irreducible m) (a : Extension m) (ne : a ≠ zero) :
    mul a (inverse a) = constant 1 := by
  unfold inverse
  cases e : euclid (m.length+1) m zero a.val (constant 1 : Extension m) with
  | some x =>
    refine euclid_sound a _ _ _ _ _ x ?_ ?_ e
    · rw [divides_self m h.1]; exact (act_zero _).symm
    · rw [act_one]; exact (act_one a).symm
  | none =>
    obtain ⟨u, pos, _, hu, _, lt⟩ := euclid_complete _ _ _ _ _ (by rw [a.property]; omega) h.1
      (Nat.le_of_eq a.property) e
    refine absurd hu (h.2 u pos (a.property ▸ lt fun none => ne ?_))
    rw [← act_one a, lead_none none]

theorem inverse_zero : inverse (zero : Extension m) = zero := by
  have : lead (zero : Extension m).val = none := by
    change lead (List.replicate m.length (0 : F)) = none
    generalize m.length = n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, lead, ih]; simp
  rw [inverse, euclid, this]
  rfl
end

/- Changing the ring of coefficients. -/
section
variable {R S : Type} [CommRing R] [CommRing S]

structure Hom (R S : Type) [CommRing R] [CommRing S] where
  map : R → S
  add : ∀ a b, map (a+b) = map a + map b
  mul : ∀ a b, map (a*b) = map a * map b
  one : map 1 = 1

theorem Hom.zero (φ : Hom R S) : φ.map 0 = 0 := by
  have h := φ.add 0 0
  rw [show (0 : R) + 0 = 0 by grind] at h
  grind
theorem Hom.sub (φ : Hom R S) (a b : R) : φ.map (a-b) = φ.map a - φ.map b := by
  have h := φ.add (a-b) b
  rw [show a - b + b = a by grind] at h
  grind

variable {m : List R}

def Hom.lift (φ : Hom R S) (v : Extension m) : Extension (m.map φ.map) :=
  ⟨v.val.map φ.map, by simp [v.property]⟩

theorem Hom.coeff (φ : Hom R S) (v : Extension m) (i : Nat) : (φ.lift v).coeff i = φ.map (v.coeff i) := by
  simp only [lift, Extension.coeff, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v.val[i]? <;> simp [φ.zero]

theorem Hom.act (φ : Hom R S) (f : List R) (v : Extension m) :
    φ.lift (Extension.act f v) = Extension.act (f.map φ.map) (φ.lift v) := by
  induction f with
  | nil =>
    apply ext; intro i _
    rw [φ.coeff, Extension.act, List.map_nil, Extension.act, coeff_zero, coeff_zero, φ.zero]
  | cons a f ih =>
    rw [List.map_cons, Extension.act, Extension.act, ← ih]
    apply ext; intro i hi
    have hj : i < m.length := by simpa using hi
    have entry : (m.map φ.map).getD i 0 = φ.map (m.getD i 0) := by
      simp [List.getD_eq_getElem?_getD, hj]
    rw [φ.coeff, coeff_add, coeff_add, coeff_scale, coeff_scale, coeff_shift _ _ hj, coeff_shift _ _ hi,
      φ.add, φ.mul, φ.sub, φ.mul, φ.coeff, φ.coeff, φ.coeff, entry, List.length_map]
    split <;> simp [φ.zero]

theorem Hom.unit (φ : Hom R S) : φ.lift (constant 1 : Extension m) = constant 1 := by
  apply ext; intro i hi
  have hj : i < m.length := by simpa using hi
  rw [φ.coeff, coeff_constant _ _ hj, coeff_constant _ _ hi]
  split <;> simp [φ.zero, φ.one]

theorem Hom.divides (φ : Hom R S) {g f : List R} (h : Divides g f) :
    Divides (g.map φ.map) (f.map φ.map) := by
  rw [Divides, ← φ.unit, ← φ.act, h]
  apply ext; intro i _
  rw [φ.coeff, coeff_zero, coeff_zero, φ.zero]

theorem Hom.divides_iff (φ : Hom R S) (inj : ∀ a, φ.map a = 0 → a = 0) {g f : List R} :
    Divides (g.map φ.map) (f.map φ.map) ↔ Divides g f := by
  refine ⟨fun h => ?_, φ.divides⟩
  rw [Divides, ← φ.unit, ← φ.act] at h
  apply ext; intro i _
  apply inj _ ?_ |>.trans (coeff_zero i).symm
  rw [← φ.coeff, h, coeff_zero]
end
end Extension
end Problema
