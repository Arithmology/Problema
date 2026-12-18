import Problema.Core

namespace Problema

/-- A compositional language of integer constraints. "move" shifts the solution set. -/
inductive Expr where
  | free
  | le (a b : Int)
  | meet (p q : Expr)
  | move (k : Int) (p : Expr)
  | reflect (p : Expr)

def Expr.holds : Expr → Int → Prop
  | .free, _ => True
  | .le a b, x => a * x ≤ b
  | .meet p q, x => p.holds x ∧ q.holds x
  | .move k p, x => p.holds (x - k)
  | .reflect p, x => p.holds (-x)

/-- Missing endpoints mean unbounded. Reversed endpoints denote the empty set. -/
structure Band where
  lo : Option Int
  hi : Option Int
  deriving DecidableEq

namespace Band

def has (b : Band) (x : Int) : Prop :=
  (match b.lo with | none => True | some l => l ≤ x) ∧
  (match b.hi with | none => True | some h => x ≤ h)

def combine (f : Int → Int → Int) : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (f a b)

def meet (a b : Band) : Band :=
  ⟨combine max a.lo b.lo, combine min a.hi b.hi⟩

def move (k : Int) (b : Band) : Band :=
  ⟨b.lo.map (· + k), b.hi.map (· + k)⟩

def reflect (b : Band) : Band := ⟨b.hi.map (-·), b.lo.map (-·)⟩

theorem meet_has (a b : Band) (x : Int) :
    (a.meet b).has x ↔ a.has x ∧ b.has x := by
  obtain ⟨l,h⟩ := a
  obtain ⟨u,v⟩ := b
  cases l <;> cases h <;> cases u <;> cases v <;>
    simp [meet, combine, has, Int.max_le, Int.le_min, and_assoc, and_left_comm, and_comm]

theorem move_has (k : Int) (a : Band) (x : Int) :
    (a.move k).has x ↔ a.has (x - k) := by
  obtain ⟨l,h⟩ := a
  cases l <;> cases h <;> simp [move, has] <;> omega

theorem reflect_has (a : Band) (x : Int) :
    a.reflect.has x ↔ a.has (-x) := by
  obtain ⟨l,h⟩ := a
  cases l <;> cases h <;> simp [reflect, has] <;> omega

def cut (a b : Int) : Band :=
  if 0 < a then ⟨none, some (b / a)⟩
  else if a < 0 then ⟨some (-(b / -a)), none⟩
  else if 0 ≤ b then ⟨none, none⟩ else ⟨some 1, some 0⟩

theorem cut_has (a b x : Int) : (cut a b).has x ↔ a * x ≤ b := by
  unfold cut
  split
  next h => simp [has, Int.le_ediv_iff_mul_le h, Int.mul_comm]
  next h =>
    split
    next hn =>
      have he : -x ≤ b / -a ↔ a * x ≤ b := by
        rw [Int.le_ediv_iff_mul_le (by omega), Int.neg_mul_neg, Int.mul_comm]
      simp only [has, and_true]
      rw [← he]
      omega
    next hz =>
      have ha : a = 0 := by omega
      subst a
      split <;> simp [has] <;> omega

end Band

def Expr.norm : Expr → Band
  | .free => ⟨none, none⟩
  | .le a b => Band.cut a b
  | .meet p q => p.norm.meet q.norm
  | .move k p => p.norm.move k
  | .reflect p => p.norm.reflect

/-- The compiler neither loses nor invents solutions, including at negative slopes. -/
theorem Expr.exact (e : Expr) (x : Int) : e.norm.has x ↔ e.holds x := by
  induction e generalizing x with
  | free => simp [norm, Band.has, holds]
  | le a b => exact Band.cut_has a b x
  | meet p q hp hq => simp only [norm, Band.meet_has, hp, hq, holds]
  | move k p hp => simp only [norm, Band.move_has, hp, holds]
  | reflect p hp => simp only [norm, Band.reflect_has, hp, holds]

/-- Replay an untrusted normalization certificate against the original expression. -/
theorem Expr.replay (e : Expr) (b : Band) (h : e.norm = b) : e.holds = b.has := by
  subst b
  exact funext fun x => propext (e.exact x).symm

end Problema
