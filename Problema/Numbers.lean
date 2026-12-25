import Problema.Irreducible
import Problema.Elimination

namespace Problema.Extension

open Lean.Grind

section
variable {F : Type} [Field F] [DecidableEq F] {m : List F}

/-- Adjoining a root of an irreducible polynomial gives a field. -/
@[implicit_reducible] def field (h : Irreducible m) : Field (Extension m) :=
  fieldOf inverse (by
      intro e
      have := congrArg (fun v : Extension m => v.coeff 0) e
      change (constant 0 : Extension m).coeff 0 = (constant 1 : Extension m).coeff 0 at this
      rw [coeff_constant _ _ h.1, coeff_constant _ _ h.1] at this
      exact Field.zero_ne_one (by simpa using this))
    (by change inverse (constant 0) = constant 0; rw [constant_zero]; exact inverse_zero)
    (fun a ne => by
      change mul a (inverse a) = constant 1
      exact inverse_correct h a (fun e => ne (e.trans constant_zero.symm)))
end

/- Evaluation of integer polynomials at an integer. -/
section
attribute [local instance] Ring.intCast

def value (f : List Int) (t : Int) : Int := f.foldr (fun a acc => a + t * acc) 0

private theorem act_value (t : Int) (f : List Int) :
    act f (constant 1 : Extension [-t]) = ⟨[value f t], rfl⟩ := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    rw [act, ih]
    apply Subtype.ext
    simp only [add, scale, shift, constant, coeff, value, List.foldr_cons]
    simp
    grind

private theorem act_scaled (t c : Int) (f : List Int) :
    act f (⟨[c], rfl⟩ : Extension [-t]) = ⟨[c * value f t], rfl⟩ := by
  have : (⟨[c], rfl⟩ : Extension [-t]) = scale c (constant 1) := by
    apply Subtype.ext; simp [scale, constant]
  rw [this, act_scale, act_value]
  apply Subtype.ext; simp [scale]

theorem value_mul {f g h : List Int}
    (e : ∀ (m : List Int) (v : Extension m), act f v = act g (act h v)) (t : Int) :
    value f t = value g t * value h t := by
  have := e [-t] (constant 1)
  rw [act_value, act_value, act_scaled] at this
  have := congrArg (fun v : Extension [-t] => v.val) this
  simp only [List.cons.injEq, and_true] at this
  rw [this, Int.mul_comm]

/-- Signed divisors of a nonzero integer. -/
def divisors (n : Int) : List Int :=
  ((List.range (n.natAbs + 1)).filter fun d => n.natAbs % d == 0).flatMap
    fun (d : Nat) => ([(d : Int), -(d : Int)] : List Int)

theorem mem_divisors {d n : Int} (h : d ∣ n) (ne : n ≠ 0) : d ∈ divisors n := by
  have dv : d.natAbs ∣ n.natAbs := Int.natAbs_dvd_natAbs.mpr h
  have le := Nat.le_of_dvd (by omega) dv
  simp only [divisors, List.mem_flatMap, List.mem_filter, List.mem_range, beq_iff_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨d.natAbs, ⟨by omega, Nat.mod_eq_zero_of_dvd dv⟩, ?_⟩
  omega

/-- All lists that choose one entry from each list. -/
def tuples : List (List Int) → List (List Int)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (tuples rest).map (x :: ·)

theorem mem_tuples (v : List Int) (ls : List (List Int)) (len : v.length = ls.length)
    (h : ∀ p ∈ v.zip ls, p.1 ∈ p.2) : v ∈ tuples ls := by
  induction ls generalizing v with
  | nil => cases v <;> simp_all [tuples]
  | cons xs rest ih =>
    cases v with
    | nil => contradiction
    | cons x v =>
      simp only [tuples, List.mem_flatMap, List.mem_map]
      refine ⟨x, h (x, xs) (by simp), v, ih v (by simpa using len) fun p hp => h p ?_, rfl⟩
      simp [hp]

/-- The rows that fix a monic polynomial of degree e by its values. -/
def interpolation (e : Nat) (ts vs : List Int) : List (Elimination.Row Rat) :=
  (ts.zip vs).map fun (t, y) =>
    ⟨(List.range e).map fun k => ((t : Rat))^k, (y : Rat) - (t : Rat)^e⟩

/-- Kronecker: no monic integer factor of degree e has the possible values at ts. -/
def kronecker (m : List Int) (e : Nat) (ts : List Int) : Bool :=
  ts.length == e && ts.all (fun t => value (m ++ [1]) t != 0) &&
    (tuples (ts.map fun t => divisors (value (m ++ [1]) t))).all fun vs =>
      let f := Elimination.compile e (interpolation e ts vs)
      !f.ok || (f.mask.all (· == false) &&
        !decide (Divides (f.back 1 []) (m.map (Hom.integers Rat).map ++ [1])))

inductive Evidence where
  /-- No monic factor of the degree modulo n. -/
  | modulo (n : Nat)
  /-- Kronecker's search at the given points. -/
  | values (ts : List Int)

def Evidence.refutes (m : List Int) (e : Nat) : Evidence → Bool
  | .modulo 0 => false
  | .modulo (n+1) => clear (List.finRange (n+1)) (m.map (Hom.integers (Fin (n+1))).map) e
  | .values ts => kronecker m e ts

/-- One piece of evidence for each degree from 1 to half the degree. -/
def certify (m : List Int) (ev : List Evidence) : Bool :=
  Nat.blt 0 m.length && ev.length == m.length / 2 &&
    (List.range ev.length).all fun i => (ev.getD i (.modulo 0)).refutes m (i+1)

private theorem value_append (w c : List Int) (t : Int) :
    value (w ++ c) t = value w t + t ^ w.length * value c t := by
  induction w with
  | nil => simp [value]
  | cons a w ih =>
    simp only [List.cons_append, value, List.foldr_cons] at *
    rw [ih, List.length_cons, Int.pow_succ]
    grind

def powers (x : Rat) (n : Nat) : List Rat := (List.range n).map (x ^ ·)

private theorem powers_succ (x : Rat) (n : Nat) : powers x (n+1) = 1 :: (powers x n).map (x * ·) := by
  rw [powers, List.range_succ_eq_map, List.map_cons, List.map_map, powers, List.map_map]
  congr 1
  · exact Rat.pow_zero x
  · exact List.map_congr_left fun k _ => by
      simp only [Function.comp_apply, Rat.pow_succ]; grind

private theorem dot_scale (as xs : List Rat) (c : Rat) :
    Elimination.dot (as.map (c * ·)) xs = c * Elimination.dot as xs := by
  induction as generalizing xs with
  | nil => cases xs <;> simp [Elimination.dot]
  | cons b as ih => cases xs <;> simp [Elimination.dot, ih] <;> grind

private theorem value_cast (w : List Int) (t : Int) :
    ((value w t : Int) : Rat) = Elimination.dot (powers (t : Rat) w.length) (w.map (Hom.integers Rat).map) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons, powers_succ, List.map_cons, Elimination.dot, dot_scale, ← ih]
    simp only [value, List.foldr_cons]
    change (((a + t * value w t : Int)) : Rat) = 1 * (a : Rat) + (t : Rat) * ((value w t : Int) : Rat)
    rw [Rat.intCast_add, Rat.intCast_mul]
    grind

private theorem zip_value (ts : List Int) (f : Int → Int) {t y : Int} (h : (t, y) ∈ ts.zip (ts.map f)) :
    y = f t := by
  induction ts with
  | nil => simp at h
  | cons s ts ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rfl
    · exact ih h

private theorem zip_map (ts : List Int) (f : Int → Int) (h : Int → List Int) :
    ∀ p ∈ (ts.map f).zip (ts.map h), ∃ t ∈ ts, p = (f t, h t) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro p hp
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨t, by simp, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := ih p hp
      exact ⟨s, by simp [hs], rfl⟩

/-- Accepted evidence proves the polynomial irreducible over the rationals. -/
theorem certify_sound (m : List Int) (ev : List Evidence) (h : certify m ev = true) :
    Irreducible (m.map (Hom.integers Rat).map) := by
  simp only [certify, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨pos, len⟩, all⟩ := h
  refine (irreducible_iff _).mpr ⟨by simpa using pos, fun g gpos le hd => ?_⟩
  rw [List.length_map] at le
  obtain ⟨w, hw, wd⟩ := Divides.integral gpos (by omega) hd
  have wl : w.length = g.length := by rw [← hw, List.length_map]
  have refute := all (g.length - 1) (by omega)
  rw [show g.length - 1 + 1 = g.length by omega] at refute
  generalize ev.getD (g.length - 1) (.modulo 0) = x at refute
  cases x with
  | modulo n =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [Evidence.refutes, clear] at refute
      have d := (Hom.integers (Fin (n+1))).divides wd
      rw [List.map_append, List.map_singleton, (Hom.integers (Fin (n+1))).one] at d
      have := (every_iff List.mem_finRange _ _).mp refute (w.map (Hom.integers (Fin (n+1))).map)
        (by rw [List.length_map, wl])
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this d
  | values ts =>
    simp only [Evidence.refutes, kronecker, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      bne_iff_ne, ne_eq] at refute
    obtain ⟨⟨tl, nz⟩, cases⟩ := refute
    obtain ⟨u, _, _, prod⟩ := wd.cofactor (by omega) (by omega)
    let vs := ts.map fun t => value (w ++ [1]) t
    have mem : vs ∈ tuples (ts.map fun t => divisors (value (m ++ [1]) t)) := by
      refine mem_tuples _ _ (by simp [vs]) fun p hp => ?_
      obtain ⟨t, ht, rfl⟩ := zip_map ts _ _ p hp
      exact mem_divisors ⟨_, (value_mul prod t).trans (Int.mul_comm _ _)⟩ (nz t ht)
    have fits : Elimination.Fits g.length (interpolation g.length ts vs) 1 g := by
      refine ⟨rfl, fun r hr => ?_⟩
      simp only [interpolation, vs, List.mem_map] at hr
      obtain ⟨⟨t, y⟩, hp, rfl⟩ := hr
      rw [zip_value ts _ hp, value_append, wl, show value [1] t = 1 by simp [value], Int.mul_one]
      change Elimination.dot (powers (t : Rat) g.length) g =
        ((((value w t + t ^ g.length : Int)) : Rat) - (t : Rat) ^ g.length) * 1
      rw [Rat.intCast_add, value_cast, wl, hw, Rat.intCast_pow]
      grind
    have ok := (Elimination.consistent_iff _ _).mp ⟨g, fits⟩
    have c := cases vs mem
    simp only [ok, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at c
    obtain ⟨frees, nd⟩ := c
    have assigned : Elimination.Assigned g.length (interpolation g.length ts vs) [] g := by
      intro i hi
      have := (Elimination.free_iff _ _ _).mp hi
      have := frees _ (List.mem_of_getElem? this)
      contradiction
    have := ((Elimination.parametrization _ _ 1 [] g).mp ⟨fits, assigned⟩).2
    exact nd (this ▸ hd)
end
end Problema.Extension

namespace Problema.Number

open Lean.Grind

/-- A field with exact arithmetic, and the root it adjoins if it has one. -/
structure Field where
  carrier : Type
  field : Lean.Grind.Field carrier
  exact : Exact carrier
  root : Option carrier

attribute [instance] Field.field Field.exact

instance (K : Field) : DecidableEq K.carrier := K.exact.same

def rationals : Field := ⟨Rat, inferInstance, inferInstance, none⟩

/-- The residues modulo a prime. -/
def modulo (p : Nat) (h : Prime p) : Field :=
  ⟨Fin p, Residue.field h, inferInstance, none⟩

/-- Adjoin a root of a monic irreducible polynomial x^d + m[d-1] x^(d-1) + … + m[0]. -/
def adjoin (K : Field) (m : List K.carrier) (h : Extension.Irreducible m) : Field :=
  ⟨Extension m, Extension.field h, inferInstance, some (Extension.shift (Extension.constant 1))⟩

/-- Scalars built from integers and the adjoined root. -/
inductive Term where
  | int (n : Int)
  | root
  | neg (a : Term)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  | div (a b : Term)
  | pow (a : Term) (n : Nat)

/-- Division by zero and a missing root are undefined. -/
def Term.eval (K : Field) : Term → Option K.carrier
  | .int n => some (Ring.intCast.intCast n)
  | .root => K.root
  | .neg a => (a.eval K).map fun x => -x
  | .add a b => (a.eval K).bind fun x => (b.eval K).map fun y => x + y
  | .sub a b => (a.eval K).bind fun x => (b.eval K).map fun y => x - y
  | .mul a b => (a.eval K).bind fun x => (b.eval K).map fun y => x * y
  | .div a b => (a.eval K).bind fun x => (b.eval K).bind fun y => if y = 0 then none else some (x / y)
  | .pow a n => (a.eval K).map fun x => x ^ n

/-- Counts as themselves, field elements by one coordinate. -/
def view (K : Field) (part : Nat) : Option (Elimination.Value K.carrier) → Option Rat
  | some (.number n) => some n
  | some (.element a) => (Exact.parts a)[part]?
  | none => none

end Problema.Number
