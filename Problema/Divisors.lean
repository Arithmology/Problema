import Problema.Standard

namespace Problema.Divisors

inductive Op where
  | gcd | lcm | exactdiv | divides | coprime

open Classical in
/-- Order by divisibility. Nonnegativity picks one of the two associates.
    The same universal properties cover zero arguments. -/
def Op.holds (x y z : Int) : Op → Prop
  | .gcd => 0 ≤ z ∧ ∀ d : Int, d ∣ z ↔ d ∣ x ∧ d ∣ y
  | .lcm => 0 ≤ z ∧ ∀ m : Int, z ∣ m ↔ x ∣ m ∧ y ∣ m
  | .exactdiv => y ≠ 0 ∧ y * z = x
  | .divides => z = if ∃ k : Int, y = x * k then 1 else 0
  | .coprime => z = if ∀ d : Int, d ∣ x → d ∣ y → d ∣ 1 then 1 else 0

def Op.eval (x y : Int) : Op → Option Int
  | .gcd => some (Int.gcd x y)
  | .lcm => some (Int.lcm x y)
  | .exactdiv => if y ≠ 0 ∧ x % y = 0 then some (x / y) else none
  | .divides => some (if y % x = 0 then 1 else 0)
  | .coprime => some (if Int.gcd x y = 1 then 1 else 0)

theorem coprime_iff (x y : Int) :
    (∀ d : Int, d ∣ x → d ∣ y → d ∣ 1) ↔ Int.gcd x y = 1 := by
  constructor
  · intro h
    exact Int.natCast_inj.mp (Int.eq_one_of_dvd_one (Int.natCast_nonneg _)
      (h _ (Int.gcd_dvd_left x y) (Int.gcd_dvd_right x y)))
  · intro h d hx hy
    simpa [h] using Int.dvd_coe_gcd hx hy

theorem Op.correct (op : Op) (x y z : Int) :
    op.eval x y = some z ↔ op.holds x y z := by
  cases op <;> simp only [eval,holds,Option.some.injEq]
  case gcd =>
    constructor
    · rintro rfl
      exact ⟨Int.natCast_nonneg _, fun _ => Int.dvd_coe_gcd_iff⟩
    · rintro ⟨hz,h⟩
      exact Int.dvd_antisymm (Int.natCast_nonneg _) hz
        ((h _).mpr ⟨Int.gcd_dvd_left .., Int.gcd_dvd_right ..⟩)
        (Int.dvd_coe_gcd_iff.mpr ((h z).mp (Int.dvd_refl _)))
  case lcm =>
    constructor
    · rintro rfl
      exact ⟨Int.natCast_nonneg _, fun _ => Int.coe_lcm_dvd_iff⟩
    · rintro ⟨hz,h⟩
      exact Int.dvd_antisymm (Int.natCast_nonneg _) hz
        (Int.coe_lcm_dvd_iff.mpr ((h z).mp (Int.dvd_refl _)))
        ((h _).mpr (Int.coe_lcm_dvd_iff.mp (Int.dvd_refl _)))
  case exactdiv =>
    split
    · rename_i h
      rw [Option.some.injEq]
      exact ⟨fun e => ⟨h.1, e ▸ Int.mul_ediv_cancel_of_emod_eq_zero h.2⟩,
        fun ⟨hy,e⟩ => by rw [← e,Int.mul_ediv_cancel_left _ hy]⟩
    · rename_i h
      exact ⟨by simp,fun ⟨hy,e⟩ =>
        False.elim (h ⟨hy, Int.dvd_iff_emod_eq_zero.mp ⟨z,e.symm⟩⟩)⟩
  case divides =>
    have h : (∃ k : Int, y = x * k) ↔ y % x = 0 := Int.dvd_iff_emod_eq_zero
    simp only [h,eq_comm (a := z)]
  case coprime => simp only [coprime_iff,eq_comm (a := z)]

inductive Expr where
  | scalar (q : Option Rat)
  | binary (op : Op) (a b : Expr)

def Expr.denotes : Expr → Int → Prop
  | .scalar q, z => q = some (Rat.ofInt z)
  | .binary op a b, z => ∃ x y, a.denotes x ∧ b.denotes y ∧ op.holds x y z

def Expr.eval : Expr → Option Int
  | .scalar q => q.bind fun r => if r.den = 1 then some r.num else none
  | .binary op a b => a.eval.bind fun x => b.eval.bind fun y => op.eval x y

theorem Expr.correct (e : Expr) (z : Int) : e.eval = some z ↔ e.denotes z := by
  induction e generalizing z with
  | scalar q =>
    cases q with
    | none => simp [eval,denotes]
    | some r =>
      change (if r.den = 1 then some r.num else none) = some z ↔ some r = some (Rat.ofInt z)
      rw [Option.some.injEq]
      constructor
      · split
        · intro h
          exact Rat.ext (Option.some.inj h) (by assumption)
        · simp
      · rintro rfl
        simp
  | binary op a b ha hb =>
    simp only [eval,denotes,Option.bind_eq_some_iff,ha,hb,Op.correct]
    exact ⟨fun ⟨x,hx,y,hy,h⟩ => ⟨x,y,hx,hy,h⟩,fun ⟨x,y,hx,hy,h⟩ => ⟨x,hx,y,hy,h⟩⟩

open Classical in
noncomputable def Expr.read (e : Expr) : Option Int :=
  if h : ∃ z, e.denotes z then some (Classical.choose h) else none

theorem Expr.agree : Expr.read = Expr.eval := by
  funext e
  unfold read
  split
  · rename_i h
    exact ((e.correct _).mpr (Classical.choose_spec h)).symm
  · rename_i hn
    cases h : e.eval with
    | none => rfl
    | some z => exact absurd ⟨z,(e.correct z).mp h⟩ hn

inductive Mode where
  | divisor | multiple

def Mode.rel : Mode → Int → Int → Prop
  | .divisor, d, x => d ∣ x
  | .multiple, m, x => x ∣ m

def Mode.reduce : Mode → List Int → Int
  | .divisor => List.foldr (fun x y => Int.gcd x y) 0
  | .multiple => List.foldr (fun x y => Int.lcm x y) 1

theorem Mode.reduce_iff (k : Mode) (xs : List Int) (z : Int) :
    k.rel z (k.reduce xs) ↔ ∀ x ∈ xs, k.rel z x := by
  cases k <;> induction xs <;>
    simp_all [rel,reduce,Int.dvd_coe_gcd_iff,Int.coe_lcm_dvd_iff]

def window (start : Int) (width : Nat) :=
  (List.range width).map fun i : Nat => start + i

def Mode.check (k : Mode) (x z : Int) : Bool :=
  match k with
  | .divisor => decide (x % z = 0)
  | .multiple => decide (z % x = 0)

def Mode.list (k : Mode) (start : Int) (width : Nat) (xs : List Int) :=
  let v := k.reduce xs
  (window start width).filter (k.check v)

theorem Mode.check_iff (k : Mode) (xs : List Int) (z : Int) :
    k.check (k.reduce xs) z ↔ ∀ x ∈ xs, k.rel z x := by
  rw [← reduce_iff]
  cases k <;> simp only [check,rel,Int.dvd_iff_emod_eq_zero,decide_eq_true_eq]

theorem Mode.mem_list (k : Mode) (start z : Int) (width : Nat) (xs : List Int) :
    z ∈ k.list start width xs ↔
      (start ≤ z ∧ z < start + width) ∧ ∀ x ∈ xs, k.rel z x := by
  rw [list,List.mem_filter,check_iff]
  apply and_congr_left'
  simp only [window,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨(z-start).toNat,by omega,by omega⟩

inductive Query where
  | value (e : Expr)
  | within (k : Mode) (start : Expr) (width : Nat) (args : List Expr)

open Classical in
noncomputable def Query.read : Query → List (Option Rat)
  | .value e => [e.read.map Rat.ofInt]
  | .within k a n es =>
    a.read.toList.flatMap fun s => (es.mapM Expr.read).toList.flatMap fun xs =>
      ((window s n).filter fun z => decide (∀ x ∈ xs, k.rel z x)).map fun z => some (Rat.ofInt z)

def Query.eval : Query → List (Option Rat)
  | .value e => [e.eval.map Rat.ofInt]
  | .within k a n es =>
    a.eval.toList.flatMap fun s => (es.mapM Expr.eval).toList.flatMap fun xs =>
      (k.list s n xs).map fun z => some (Rat.ofInt z)

theorem Query.correct (q : Query) : q.read = q.eval := by
  classical
  have h (k : Mode) (xs : List Int) :
      (fun z => decide (∀ x ∈ xs, k.rel z x)) = k.check (k.reduce xs) := by
    funext z
    rw [Bool.eq_iff_iff,decide_eq_true_eq,k.check_iff]
  cases q <;> simp only [read,eval,Expr.agree,Mode.list,h]

noncomputable def reading (qs : List Query) := qs.flatMap Query.read
def solve (qs : List Query) := qs.flatMap Query.eval

theorem exact (qs : List Query) : reading qs = solve qs := by
  rw [reading,solve,show Query.read = Query.eval from funext Query.correct]

end Problema.Divisors

namespace Problema.Standard.Divisibility

structure Input where
  queries : List Divisors.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Divisors.reading i.queries) i.bound

def run (i : Input) := Rationals.solve (Fraction.domain (Divisors.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Divisors.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Divisibility
