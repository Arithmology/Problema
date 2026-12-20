import Problema.Fractions

namespace Problema.Ratio

/-- A proportion compares an affine numerator and denominator with a fixed
    rate. Each coefficient and the rate may itself be undefined. -/
inductive Formula where
  | ratio (a b c d rate : Option Rat)
  | both (p q : Formula)
  | either (p q : Formula)

def Formula.test : Formula → Rat → Bool
  | .ratio a b c d r, x =>
    a.any fun a => b.any fun b => c.any fun c => d.any fun d => r.any fun r =>
      decide (c*x+d ≠ 0 ∧ (a*x+b)/(c*x+d) = r)
  | .both p q, x => p.test x && q.test x
  | .either p q, x => p.test x || q.test x

def Formula.holds (e : Formula) (x : Rat) := e.test x = true

-- Clearing a denominator retains the nonzero condition, even in identities.
private theorem rearrange (a b c d r x : Rat) :
    (c*x+d ≠ 0 ∧ (a*x+b)/(c*x+d) = r) ↔
    (c*x ≠ -d ∧ (a-r*c)*x = r*d-b) := by
  have pole : c*x+d = 0 ↔ c*x = -d :=
    ⟨fun h => Rat.add_right_cancel d (by rw [h,Rat.neg_add_cancel]),
     fun h => by rw [h,Rat.neg_add_cancel]⟩
  have algebra : (a-r*c)*x = r*d-b ↔ a*x+b = r*(c*x+d) := by
    rw [Rat.sub_eq_add_neg a, Rat.add_mul, Rat.neg_mul,Rat.mul_assoc r,
        Rat.mul_add]
    constructor
    · intro h
      have t := congrArg (fun z => z+b) h
      rw [Rat.sub_add_cancel] at t
      rw [← t,← Rat.add_assoc,← Rat.add_assoc,Rat.add_comm (r*(c*x)) (a*x),
          Rat.add_assoc (a*x),Rat.add_neg_cancel,Rat.add_zero]
    · intro h
      apply Rat.add_right_cancel b
      rw [Rat.sub_add_cancel,Rat.add_assoc, Rat.add_comm (-(r*(c*x))),← Rat.add_assoc,
        h,Rat.add_comm (r*(c*x)),Rat.add_assoc, Rat.add_neg_cancel,Rat.add_zero]
  rw [algebra,Ne,Ne,← pole]
  exact and_congr_right fun h =>
    ⟨fun eq => by rw [← eq, Rat.div_mul_cancel h], fun eq => by rw [eq,Rat.mul_div_cancel h]⟩

private inductive Linear where
  | eq (slope value : Rat)
  | neg (p : Linear)
  | both (p q : Linear)
  | either (p q : Linear)

private def Linear.test : Linear → Rat → Bool
  | .eq a b, x => decide (a*x = b)
  | .neg p, x => !p.test x
  | .both p q, x => p.test x && q.test x
  | .either p q, x => p.test x || q.test x

private def Formula.compile : Formula → Linear
  | .ratio (some a) (some b) (some c) (some d) (some r) =>
    .both (.neg (.eq c (-d))) (.eq (a-r*c) (r*d-b))
  | .ratio .. => .eq 0 1
  | .both p q => .both p.compile q.compile
  | .either p q => .either p.compile q.compile

private theorem Formula.correct (e : Formula) (x : Rat) :
    e.compile.test x = e.test x := by
  induction e with
  | both p q hp hq | either p q hp hq => simp [compile,Linear.test,test,hp,hq]
  | ratio a b c d r =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases r <;>
      simp [compile,Linear.test,test,rearrange]

private def Linear.defaultValue : Linear → Bool
  | .eq a b => decide (a = 0 ∧ b = 0)
  | .neg p => !p.defaultValue
  | .both p q => p.defaultValue && q.defaultValue
  | .either p q => p.defaultValue || q.defaultValue

private def Linear.points : Linear → List Rat
  | .eq a b => if a = 0 then [] else [b/a]
  | .neg p => p.points
  | .both p q | .either p q => p.points ++ q.points

private theorem Linear.away (e : Linear) (x : Rat) (h : x ∉ e.points) :
    e.test x = e.defaultValue := by
  induction e with
  | both p q hp hq | either p q hp hq =>
    simp only [points,List.mem_append,not_or] at h
    simp [test,defaultValue,hp h.1,hq h.2]
  | neg p hp => simp [test,defaultValue,hp h]
  | eq a b =>
    by_cases hz : a = 0
    · simp [test,defaultValue,hz,eq_comm]
    have ne : a*x ≠ b := by
      intro eq
      rw [points,ite_eq_right hz] at h
      apply h
      rw [← eq,Rat.mul_comm,Rat.mul_div_cancel hz]
      exact List.mem_cons_self
    simp [test,defaultValue,hz,ne]

structure Space where
  outside : Bool
  exceptions : Domain Rat

def Space.holds (s : Space) (x : Rat) : Prop :=
  if s.outside then ¬ s.exceptions.holds x else s.exceptions.holds x

def Formula.space (e : Formula) : Space :=
  let p := e.compile
  let xs := p.points.filter fun x => p.test x != p.defaultValue
  ⟨p.defaultValue,Fraction.domain (xs.map some)⟩

theorem Formula.exact (e : Formula) : e.holds = e.space.holds := by
  funext x
  unfold holds
  rw [← e.correct]
  unfold space
  generalize e.compile = p
  have h := p.away x
  simp only [Space.holds,Fraction.domain,List.mem_map,Option.some.injEq,
    exists_eq_right,List.mem_filter,bne_iff_ne]
  cases hd : p.defaultValue <;> cases ht : p.test x <;> simp_all <;> grind

namespace Space

-- Outside a finite set we can always exhibit a larger or smaller integer.
private def radius : List Rat → Int
  | [] => 0
  | x::xs => max (max x.floor (-x.floor)) (radius xs)

private theorem bounded (xs : List Rat) (x : Rat) (h : x ∈ xs) :
    -radius xs ≤ x.floor ∧ x.floor ≤ radius xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [radius]
    rcases List.mem_cons.mp h with rfl | m
    · omega
    · have := ih m
      omega

private def high (d : Domain Rat) (k : Int) := max (radius d.values) k + 1
private def low (d : Domain Rat) (k : Int) := min (-radius d.values) k - 1

private theorem above (d : Domain Rat) (k : Int) :
    ¬ d.holds (high d k) ∧ k < (high d k : Rat).floor := by
  rw [Rat.floor_intCast]
  constructor
  · intro h
    have := (bounded _ _ ((d.mem _).mpr h)).2
    rw [Rat.floor_intCast] at this
    unfold high at this
    omega
  · unfold high; omega

private theorem below (d : Domain Rat) (k : Int) :
    ¬ d.holds (low d k) ∧ (low d k : Rat).floor < k := by
  rw [Rat.floor_intCast]
  constructor
  · intro h
    have := (bounded _ _ ((d.mem _).mpr h)).1
    rw [Rat.floor_intCast] at this
    unfold low at this
    omega
  · unfold low; omega

def cost (s : Space) : Rat → Int :=
  if s.outside then Rat.floor else Fraction.rank s.exceptions.values

def choose : (s : Space) → Decision (Ask.one s.holds)
  | ⟨false,d⟩ => d.choose
  | ⟨true,d⟩ =>
    let w : Rat := high d 0
    have h := (above d 0).1
    ⟨some w,show Certified (Ask.one (fun x => ¬ d.holds x)) w from ⟨⟨w,h⟩,h⟩⟩

def single : (s : Space) → Decision (Ask.unique s.holds)
  | ⟨false,d⟩ => d.single
  | ⟨true,d⟩ => ⟨none,by
    rintro ⟨x,_,only⟩
    have h := (above d x.floor).2
    rw [only _ (above d x.floor).1] at h
    omega⟩

def enumerate (s : Space) : Decision (Ask.all s.holds) :=
  ⟨some s.holds,show Certified (Ask.all s.holds) s.holds from ⟨trivial,fun _ => Iff.rfl⟩⟩

def cardinality : (s : Space) → Decision (Ask.count s.holds)
  | ⟨false,d⟩ => d.cardinality
  | ⟨true,d⟩ => ⟨some none,by
    change Certified (Ask.count (fun x => ¬ d.holds x)) none
    refine ⟨trivial,fun i => (high d ((radius d.values)+i) : Rat),?_,
        fun i => (above d _).1⟩
    intro i j h
    have := Rat.intCast_inj.mp h
    unfold high at this
    omega⟩

def minimum : (s : Space) → Decision (Ask.optimize s.holds s.cost)
  | ⟨false,d⟩ => d.optimum (Fraction.rank d.values)
  | ⟨true,d⟩ => ⟨none,by
    rintro ⟨x,_,opt⟩
    exact Int.not_lt.mpr (opt _ (below d x.floor).1) (below d x.floor).2⟩

def maximum : (s : Space) → Decision (Ask.optimize s.holds (fun x => -s.cost x))
  | ⟨false,d⟩ => d.optimum (fun x => -Fraction.rank d.values x)
  | ⟨true,d⟩ => ⟨none,by
    rintro ⟨x,_,opt⟩
    have h : -x.floor ≤ -(high d x.floor : Rat).floor := opt _ (above d x.floor).1
    have := (above d x.floor).2
    omega⟩

theorem min_exact (s : Space) (x : Rat) :
    (Ask.optimize s.holds s.cost).valid x ↔ s.holds x ∧ ∀ y, s.holds y → x ≤ y := by
  obtain ⟨_ | _, d⟩ := s
  · exact Fraction.minimum d x
  · have no := (Space.minimum ⟨true,d⟩).no rfl
    refine ⟨fun h => False.elim (no ⟨x,h⟩),fun h => False.elim ?_⟩
    exact Int.not_lt.mpr (Rat.floor_monotone (h.2 _ (below d x.floor).1)) (below d x.floor).2

theorem max_exact (s : Space) (x : Rat) :
    (Ask.optimize s.holds (fun y => -s.cost y)).valid x ↔
      s.holds x ∧ ∀ y, s.holds y → y ≤ x := by
  obtain ⟨_ | _, d⟩ := s
  · exact Fraction.maximum d x
  · have no := (Space.maximum ⟨true,d⟩).no rfl
    refine ⟨fun h => False.elim (no ⟨x,h⟩),fun h => False.elim ?_⟩
    exact Int.not_lt.mpr (Rat.floor_monotone (h.2 _ (above d x.floor).1)) (above d x.floor).2

private theorem no_upper (d : Domain Rat) (b : Option Rat) :
    ¬ ∀ x, ¬ d.holds x → Fraction.upper b x = true := by
  intro h
  cases b with
  | none => exact Bool.false_ne_true (h _ (above d 0).1)
  | some b =>
    have le := h _ (above d b.floor).1
    simp [Fraction.upper] at le
    exact Int.not_lt.mpr (Rat.floor_monotone le) (above d b.floor).2

def upper (b : Option Rat) :
    (s : Space) → Decision (Ask.prove (∀ x, s.holds x → Fraction.upper b x = true))
  | ⟨false,d⟩ => d.checkAll (Fraction.upper b)
  | ⟨true,d⟩ => ⟨none,no_upper d b⟩

def shape (s : Space) := s.cardinality.shape

theorem criterion (s : Space) (b : Option Rat) :
    ((∃ x, s.holds x) ∧ (∀ x, s.holds x → Fraction.upper b x = true)) ↔
    s.outside = false ∧ s.exceptions.values ≠ [] ∧
      s.exceptions.values.all (Fraction.upper b) = true := by
  obtain ⟨_ | _,d⟩ := s
  · simp only [holds, Bool.false_eq_true, ite_false, true_and, List.all_eq_true,d.mem]
    exact ⟨fun h => ⟨fun bad => d.empty bad h.1,h.2⟩,
      fun h => ⟨d.exists_of_mem _ (List.head_mem h.1),h.2⟩⟩
  · exact ⟨fun h => False.elim (no_upper d b h.2),fun h => False.elim (Bool.false_ne_true h.1.symm)⟩

end Space

def listing (outside : Bool) (xs : List Rat) (x : Rat) : Prop :=
  if outside then x ∉ xs else x ∈ xs

theorem Space.listed (s : Space) (outside : Bool) (xs : List Rat)
    (mode : s.outside = outside) (left : s.exceptions.values ⊆ xs)
    (right : xs ⊆ s.exceptions.values) :
    (Ask.all s.holds).valid (listing outside xs) := by
  intro x
  have eq : x ∈ xs ↔ s.exceptions.holds x :=
    Iff.trans ⟨fun h => right h,fun h => left h⟩ (s.exceptions.mem x)
  simp only [listing,holds,mode,eq]

theorem Space.classified (s : Space) (n : Option Nat) (shape : Ask.Shape)
    (h : s.cardinality.value = some n) (eq : cardinalShape n = shape) :
    (classifySize s.holds).valid shape :=
  ⟨n,(s.cardinality.yes _ h).validity,eq⟩

theorem Formula.criterion (e : Formula) (b : Option Rat) :
    ((∃ x, e.holds x) ∧ (∀ x, e.holds x → Fraction.upper b x = true)) ↔
    e.space.outside = false ∧ e.space.exceptions.values ≠ [] ∧
      e.space.exceptions.values.all (Fraction.upper b) = true := by
  rw [e.exact]
  exact e.space.criterion b

end Problema.Ratio
