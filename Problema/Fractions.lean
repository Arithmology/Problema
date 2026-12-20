import Problema.Composition

namespace Problema.Fraction

/-- All operations are strict. A zero divisor contributes no rational value.
    A guard keeps a value exactly when both operands exist and satisfy the test. -/
inductive Test where
  | eq | ne | lt | le | gt | ge

def Test.holds : Test → Rat → Rat → Prop
  | .eq, x, y => x = y
  | .ne, x, y => x ≠ y
  | .lt, x, y => x < y
  | .le, x, y => x ≤ y
  | .gt, x, y => y < x
  | .ge, x, y => y ≤ x

def Test.check : Test → Rat → Rat → Bool
  | .eq, x, y => decide (x = y)
  | .ne, x, y => decide (x ≠ y)
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .gt, x, y => decide (y < x)
  | .ge, x, y => decide (y ≤ x)

theorem Test.correct (t : Test) (x y : Rat) : t.check x y = true ↔ t.holds x y := by
  cases t <;> simp [check,holds]

inductive Term where
  | int (n : Int)
  | neg (a : Term)
  | abs (a : Term)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  | div (a b : Term)
  | min (a b : Term)
  | max (a b : Term)
  | guard (t : Test) (a b v : Term)

namespace Term

private def unary (f : Rat → Rat) (p : Rat → Prop) (z : Rat) :=
  ∃ x, p x ∧ f x = z
private def binary (f : Rat → Rat → Rat) (p q : Rat → Prop) (z : Rat) :=
  ∃ x y, p x ∧ q y ∧ f x y = z

/-- Direct partial arithmetic. Division is characterized by its defining equation. -/
def denotes : Term → Rat → Prop
  | .int n, z => Rat.ofInt n = z
  | .neg a, z => unary (· * (-1)) a.denotes z
  | .abs a, z => unary Rat.abs a.denotes z
  | .add a b, z => binary (· + ·) a.denotes b.denotes z
  | .sub a b, z => binary (· - ·) a.denotes b.denotes z
  | .mul a b, z => binary (· * ·) a.denotes b.denotes z
  | .div a b, z => ∃ x y, a.denotes x ∧ b.denotes y ∧ y ≠ 0 ∧ z*y = x
  | .min a b, z => binary Min.min a.denotes b.denotes z
  | .max a b, z => binary Max.max a.denotes b.denotes z
  | .guard t a b v, z => ∃ x y, a.denotes x ∧ b.denotes y ∧ t.holds x y ∧ v.denotes z

def eval : Term → Option Rat
  | .int n => some (Rat.ofInt n)
  | .neg a => a.eval.map (fun x => -x)
  | .abs a => a.eval.map Rat.abs
  | .add a b => a.eval.bind fun x => b.eval.map fun y => x+y
  | .sub a b => a.eval.bind fun x => b.eval.map fun y => x-y
  | .mul a b => a.eval.bind fun x => b.eval.map fun y => x*y
  | .div a b => a.eval.bind fun x => b.eval.bind fun y => if y = 0 then none else some (x/y)
  | .min a b => a.eval.bind fun x => b.eval.map fun y => Min.min x y
  | .max a b => a.eval.bind fun x => b.eval.map fun y => Max.max x y
  | .guard t a b v => a.eval.bind fun x => b.eval.bind fun y =>
      if t.check x y then v.eval else none

private theorem quotient (x y z : Rat) :
    (if y = 0 then none else some (x/y)) = some z ↔ y ≠ 0 ∧ z*y = x := by
  split
  · simp [*]
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun eq => ⟨h,by rw [← eq, Rat.div_mul_cancel h]⟩,
      fun eq => by rw [← eq.2, Rat.mul_div_cancel h]⟩

theorem correct (a : Term) (z : Rat) : a.eval = some z ↔ a.denotes z := by
  induction a generalizing z <;>
    simp_all only [eval,denotes,unary,binary,Option.map_eq_some_iff,Option.bind_eq_some_iff,
      Option.some.injEq,quotient,Rat.mul_neg,Rat.mul_one,← Test.correct] <;> grind

end Term

-- Keep the last occurrence, independent of how each fraction was written.
private def collect : List (Option Rat) → List Rat
  | [] => []
  | none::xs => collect xs
  | some x::xs =>
    let ys := collect xs
    if x ∈ ys then ys else x::ys

private theorem collected (xs : List (Option Rat)) :
    (collect xs).Nodup ∧ ∀ x, x ∈ collect xs ↔ some x ∈ xs := by
  induction xs with
  | nil => simp [collect]
  | cons a xs ih =>
    cases a with
    | none => simpa [collect] using ih
    | some a =>
      simp only [collect]
      split
      · refine ⟨ih.1,fun x => ?_⟩
        simp only [List.mem_cons,Option.some.injEq,← ih.2]
        grind
      · exact ⟨List.nodup_cons.mpr ⟨by assumption,ih.1⟩,
          fun x => by simp [ih.2]⟩

def domain (xs : List (Option Rat)) : Domain Rat :=
  ⟨fun x => some x ∈ xs, collect xs, (collected xs).2, (collected xs).1⟩

theorem exact (ts : List Term) :
    (fun x => ∃ t ∈ ts, t.denotes x) = (domain (ts.map Term.eval)).holds := by
  funext x
  change _ = (some x ∈ ts.map Term.eval)
  simp [List.mem_map,Term.correct]

/-- An integer objective for a finite set of rational values. -/
def rank : List Rat → Rat → Int
  | [], _ => 0
  | a::xs, x => (if a < x then 1 else 0) + rank xs x

private theorem step (a x y : Rat) (le : x ≤ y) :
    (if a < x then (1 : Int) else 0) ≤ (if a < y then 1 else 0) := by
  have : a < x → a < y :=
    fun h => Rat.not_le.mp fun he => Rat.not_le.mpr h (Rat.le_trans le he)
  split <;> split <;> grind

private theorem mono (xs : List Rat) (x y : Rat) (le : x ≤ y) : rank xs x ≤ rank xs y := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih => exact Int.add_le_add (step a x y le) ih

private theorem strict (xs : List Rat) (x y : Rat) (m : x ∈ xs) (lt : x < y) :
    rank xs x < rank xs y := by
  induction xs with
  | nil => simp at m
  | cons a xs ih =>
    rw [rank,rank]
    rcases List.mem_cons.mp m with rfl | m
    · have := mono xs x y (Rat.le_of_lt lt)
      rw [ite_eq_right Rat.lt_irrefl,ite_eq_left lt]
      omega
    · exact Int.add_lt_add_of_le_of_lt (step a x y (Rat.le_of_lt lt)) (ih m)

theorem order (xs : List Rat) (x y : Rat) (hy : y ∈ xs) :
    rank xs x ≤ rank xs y ↔ x ≤ y := by
  refine ⟨fun h => ?_,mono xs x y⟩
  apply Classical.byContradiction
  intro hn
  exact Int.not_lt.mpr h (strict xs y x hy (Rat.not_le.mp hn))

theorem minimum (d : Domain Rat) (x : Rat) :
    (Ask.optimize d.holds (rank d.values)).valid x ↔
      d.holds x ∧ ∀ y, d.holds y → x ≤ y := by
  exact and_congr_right fun _ => forall_congr' fun y =>
    forall_congr' fun hy => order _ x y ((d.mem y).mpr hy)

theorem maximum (d : Domain Rat) (x : Rat) :
    (Ask.optimize d.holds (fun y => -rank d.values y)).valid x ↔
      d.holds x ∧ ∀ y, d.holds y → y ≤ x := by
  exact and_congr_right fun hx => forall_congr' fun y =>
    forall_congr' fun _ => by
      dsimp only [id]
      rw [← order _ y x ((d.mem x).mpr hx)]
      omega

def upper (b : Option Rat) (x : Rat) : Bool :=
  b.any fun y => decide (x ≤ y)

theorem upper_exact (t : Term) (x : Rat) :
    (∃ y, t.denotes y ∧ x ≤ y) ↔ upper t.eval x = true := by
  simp [upper,← Term.correct, Option.any_eq_true]

theorem criterion (xs : List (Option Rat)) (b : Option Rat) :
    ((∃ x, (domain xs).holds x) ∧ (∀ x, (domain xs).holds x → upper b x = true)) ↔
    (domain xs).values ≠ [] ∧ (domain xs).values.all (upper b) = true := by
  simp only [List.all_eq_true, (domain xs).mem]
  constructor
  · exact fun ⟨h,ok⟩ => ⟨fun bad => (domain xs).empty bad h,ok⟩
  · rintro ⟨h,ok⟩
    exact ⟨(domain xs).exists_of_mem _ (List.head_mem h),ok⟩

end Problema.Fraction
