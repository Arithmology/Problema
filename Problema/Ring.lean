import Problema.Standard

namespace Problema.Ring

/-- Associative rings with identity, including the zero ring. -/
structure Ops (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A

variable {A B : Type} {r : Ops A} {s : Ops B} {i : A → Bool}

structure Laws (r : Ops A) : Prop where
  comm : ∀ a b, r.add a b = r.add b a
  assoc : ∀ a b c, r.add (r.add a b) c = r.add a (r.add b c)
  zero_add : ∀ a, r.add r.zero a = a
  add_zero : ∀ a, r.add a r.zero = a
  inverse : ∀ a, ∃ b, r.add a b = r.zero
  mul_assoc : ∀ a b c, r.mul (r.mul a b) c = r.mul a (r.mul b c)
  one_mul : ∀ a, r.mul r.one a = a
  mul_one : ∀ a, r.mul a r.one = a
  left : ∀ a b c, r.mul a (r.add b c) = r.add (r.mul a b) (r.mul a c)
  right : ∀ a b c, r.mul (r.add a b) c = r.add (r.mul a c) (r.mul b c)

structure Ideal (r : Ops A) (i : A → Bool) : Prop where
  zero_mem : i r.zero
  add_mem : ∀ a b, i a → i b → i (r.add a b)
  neg_mem : ∀ a, i a → ∃ b, i b ∧ r.add a b = r.zero
  left_mem : ∀ a b, i b → i (r.mul a b)
  right_mem : ∀ a b, i a → i (r.mul a b)

structure Valid (r : Ops A) (i : A → Bool) : Prop extends Laws r, Ideal r i

structure Hom (r : Ops A) (s : Ops B) (f : A → B) : Prop where
  zero : f r.zero = s.zero
  one : f r.one = s.one
  add : ∀ a b, f (r.add a b) = s.add (f a) (f b)
  mul : ∀ a b, f (r.mul a b) = s.mul (f a) (f b)

theorem Laws.zero_mul (h : Laws r) (a : A) : r.mul r.zero a = r.zero := by
  obtain ⟨b,hb⟩ := h.inverse (r.mul r.zero a)
  have e := h.right r.zero r.zero a
  rw [h.zero_add] at e
  have t := congrArg (fun x => r.add x b) e
  rw [h.assoc,hb,h.add_zero] at t
  exact t.symm

def Shift (r : Ops A) (i : A → Bool) (x y : A) : Prop :=
  ∃ k, i k ∧ r.add x k = y

namespace Valid

variable (v : Valid r i)
include v

theorem refl (x : A) : Shift r i x x := ⟨_,v.zero_mem,v.add_zero _⟩

theorem symm {x y : A} (xy : Shift r i x y) : Shift r i y x := by
  obtain ⟨a,ha,rfl⟩ := xy
  obtain ⟨b,hb,e⟩ := v.neg_mem a ha
  exact ⟨b,hb,by rw [v.assoc,e,v.add_zero]⟩

theorem trans {x y z : A} (xy : Shift r i x y) (yz : Shift r i y z) : Shift r i x z := by
  obtain ⟨a,ha,rfl⟩ := xy
  obtain ⟨b,hb,rfl⟩ := yz
  exact ⟨_,v.add_mem _ _ ha hb,(v.assoc _ _ _).symm⟩

theorem add_shift {a b c d : A} (ac : Shift r i a c) (bd : Shift r i b d) :
    Shift r i (r.add a b) (r.add c d) := by
  obtain ⟨x,hx,rfl⟩ := ac
  obtain ⟨y,hy,rfl⟩ := bd
  refine ⟨_,v.add_mem _ _ hx hy,?_⟩
  rw [v.assoc,v.assoc a x,← v.assoc b x,v.comm b x,v.assoc]

theorem mul_shift {a b c d : A} (ac : Shift r i a c) (bd : Shift r i b d) :
    Shift r i (r.mul a b) (r.mul c d) := by
  obtain ⟨x,hx,rfl⟩ := ac
  obtain ⟨y,hy,rfl⟩ := bd
  exact v.trans ⟨_,v.right_mem _ b hx,(v.right a x b).symm⟩
    ⟨_,v.left_mem _ _ hy,(v.left _ _ _).symm⟩

def congruence (v : Valid r i) : Setoid A :=
  ⟨Shift r i,v.refl,v.symm,v.trans⟩

abbrev Factor (v : Valid r i) := Quotient v.congruence

def project (v : Valid r i) : A → v.Factor := Quotient.mk _

theorem project_eq (x y : A) : v.project x = v.project y ↔ Shift r i x y :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := v.congruence) h⟩

theorem kernel (x : A) : v.project r.zero = v.project x ↔ i x := by
  rw [v.project_eq]
  simp [Shift,v.zero_add]

def quotient (v : Valid r i) : Ops v.Factor where
  zero := v.project r.zero
  one := v.project r.one
  add := Quotient.lift₂ (fun a b => v.project (r.add a b))
    fun _ _ _ _ h k => (v.project_eq _ _).mpr (v.add_shift h k)
  mul := Quotient.lift₂ (fun a b => v.project (r.mul a b))
    fun _ _ _ _ h k => (v.project_eq _ _).mpr (v.mul_shift h k)

theorem projection : Hom r v.quotient v.project := ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem quotient_laws : Laws v.quotient := by
  constructor
  · exact fun a b => Quotient.inductionOn₂ a b fun x y => congrArg v.project (v.comm x y)
  · exact fun a b c => Quotient.inductionOn₃ a b c fun x y z => congrArg v.project (v.assoc x y z)
  · exact fun a => Quotient.inductionOn a fun x => congrArg v.project (v.zero_add x)
  · exact fun a => Quotient.inductionOn a fun x => congrArg v.project (v.add_zero x)
  · intro a
    refine Quotient.inductionOn a fun x => ?_
    obtain ⟨y,e⟩ := v.inverse x
    exact ⟨v.project y,congrArg v.project e⟩
  · exact fun a b c => Quotient.inductionOn₃ a b c fun x y z => congrArg v.project (v.mul_assoc x y z)
  · exact fun a => Quotient.inductionOn a fun x => congrArg v.project (v.one_mul x)
  · exact fun a => Quotient.inductionOn a fun x => congrArg v.project (v.mul_one x)
  · exact fun a b c => Quotient.inductionOn₃ a b c fun x y z => congrArg v.project (v.left x y z)
  · exact fun a b c => Quotient.inductionOn₃ a b c fun x y z => congrArg v.project (v.right x y z)

/-- Every unital homomorphism annihilating the ideal factors uniquely. -/
theorem universal (hs : Laws s) (f : A → B) (hf : Hom r s f)
    (kills : ∀ x, i x → f x = s.zero) :
    ∃ g : v.Factor → B, Hom v.quotient s g ∧ (∀ x, g (v.project x) = f x) ∧
      ∀ k : v.Factor → B, (∀ x, k (v.project x) = f x) → k = g := by
  have respects : ∀ x y, Shift r i x y → f x = f y := by
    rintro x _ ⟨a,ha,rfl⟩
    rw [hf.add,kills a ha,hs.add_zero]
  let g : v.Factor → B := Quotient.lift f respects
  refine ⟨g,⟨hf.zero,hf.one,?_,?_⟩,fun _ => rfl,?_⟩
  · exact fun a b => Quotient.inductionOn₂ a b hf.add
  · exact fun a b => Quotient.inductionOn₂ a b hf.mul
  · intro k hk
    funext a
    exact Quotient.inductionOn a hk

end Valid

variable {n : Nat}

/-- Check each tuple once. Commutativity supplies the other additive identity. -/
def ringTest (r : Ops (Fin n)) : Bool :=
  decide (∀ a, r.add a r.zero = a ∧ r.mul a r.one = a ∧ r.mul r.one a = a ∧
    (∃ b, r.add a b = r.zero) ∧ ∀ b, r.add a b = r.add b a ∧ ∀ c,
      r.add (r.add a b) c = r.add a (r.add b c) ∧
      r.mul (r.mul a b) c = r.mul a (r.mul b c) ∧
      r.mul a (r.add b c) = r.add (r.mul a b) (r.mul a c) ∧
      r.mul (r.add a b) c = r.add (r.mul a c) (r.mul b c))

theorem ringTest_iff (r : Ops (Fin n)) : ringTest r ↔ Laws r := by
  rw [ringTest,decide_eq_true_eq]
  constructor
  · intro h
    have comm := fun a b => ((h a).2.2.2.2 b).1
    have triples := fun a b c => ((h a).2.2.2.2 b).2 c
    exact ⟨comm,fun a b c => (triples a b c).1,fun a => (comm _ _).trans (h a).1,
      fun a => (h a).1,fun a => (h a).2.2.2.1,fun a b c => (triples a b c).2.1,
      fun a => (h a).2.2.1,fun a => (h a).2.1,
      fun a b c => (triples a b c).2.2.1,fun a b c => (triples a b c).2.2.2⟩
  · exact fun h a => ⟨h.add_zero a,h.mul_one a,h.one_mul a,h.inverse a,fun b =>
      ⟨h.comm a b,fun c => ⟨h.assoc a b c,h.mul_assoc a b c,h.left a b c,h.right a b c⟩⟩⟩

/-- Absorption by the additive inverse of one also checks inverse closure. -/
def idealTest (r : Ops (Fin n)) (i : Fin n → Bool) : Bool :=
  decide (i r.zero ∧ ∀ x, i x → ∀ y, (i y → i (r.add x y)) ∧ i (r.mul y x) ∧ i (r.mul x y))

theorem idealTest_iff {r : Ops (Fin n)} (hr : Laws r) (i : Fin n → Bool) :
    idealTest r i ↔ Ideal r i := by
  rw [idealTest,decide_eq_true_eq]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun x y hx => (k x hx y).1,?_,fun a b hb => (k b hb a).2.1,
      fun a b ha => (k a ha b).2.2⟩
    intro x hx
    obtain ⟨u,hu⟩ := hr.inverse r.one
    refine ⟨_,(k x hx u).2.1,?_⟩
    have e := hr.right r.one u x
    rw [hu,hr.zero_mul,hr.one_mul] at e
    exact e.symm
  · exact fun h => ⟨h.zero_mem,fun x hx y =>
      ⟨h.add_mem x y hx,h.left_mem y x hx,h.right_mem x y hx⟩⟩

/-- Constants denote source labels, with partial rational arithmetic. -/
def label (q : Option Rat) : Option (Fin n) := do
  let a ← q
  if h : a.den = 1 ∧ 0 ≤ a.num ∧ a.num.toNat < n then
    some ⟨a.num.toNat,h.2.2⟩
  else none

inductive Expr where
  | indeterminate
  | label (value : Option Rat)
  | plus (a b : Expr)
  | times (a b : Expr)

def Expr.eval (r : Ops A) (decode : Option Rat → Option A) (x : A) : Expr → Option A
  | .indeterminate => some x
  | .label q => decode q
  | .plus a b => return r.add (← a.eval r decode x) (← b.eval r decode x)
  | .times a b => return r.mul (← a.eval r decode x) (← b.eval r decode x)

theorem Expr.map (f : A → B) (hf : Hom r s f) (decode : Option Rat → Option A) (x : A)
    (e : Expr) :
    e.eval s (fun q => (decode q).map f) (f x) = (e.eval r decode x).map f := by
  induction e with
  | indeterminate | label => rfl
  | plus a b ha hb | times a b ha hb =>
    rw [eval,eval,ha,hb]
    cases a.eval r decode x <;> cases b.eval r decode x <;> simp [hf.add,hf.mul]

inductive Query where
  | isRing
  | ideal
  | order
  | coset (q : Option Rat)
  | units
  | roots (a b : Expr)

def IsUnit (r : Ops A) (x : A) : Prop :=
  ∃ y, r.mul x y = r.one ∧ r.mul y x = r.one

def Root (r : Ops A) (decode : Option Rat → Option A) (x : A) (a b : Expr) : Prop :=
  ∃ z, a.eval r decode x = some z ∧ b.eval r decode x = some z

variable {t : Ops (Fin n)} {u : Fin n → Bool}

def Least (v : Valid t u) (x : Fin n) : Prop :=
  ∀ y, v.project x = v.project y → x ≤ y

/-- Quotient order and listings count one label per class, even when zero
    or one is not the least label representing its class. -/
theorem representatives (v : Valid t u) (z : v.Factor) :
    ∃ x, v.project x = z ∧ Least v x ∧ ∀ y, v.project y = z → Least v y → y = x := by
  classical
  let xs := (List.finRange n).filter fun a => decide (v.project a = z)
  have mem (a) : a ∈ xs ↔ v.project a = z := by simp [xs]
  obtain ⟨a,ha⟩ := Quotient.exists_rep z
  have ne := List.ne_nil_of_mem ((mem a).mpr ha)
  have hx := (mem _).mp (List.min_mem ne)
  have le (y) (hy : v.project y = z) : xs.min ne ≤ y :=
    List.min_le_of_mem ((mem y).mpr hy)
  exact ⟨_,hx,fun y e => le y (e.symm.trans hx),
    fun y hy h => Fin.le_antisymm (h _ (hy.trans hx.symm)) (le y hy)⟩

def first (t : Ops (Fin n)) (u : Fin n → Bool) (x : Fin n) : Bool :=
  decide (∀ k, u k → x ≤ t.add x k)

def same (t : Ops (Fin n)) (u : Fin n → Bool) (x y : Fin n) : Bool :=
  decide (∃ k, u k ∧ t.add x k = y)

theorem first_iff (v : Valid t u) (x : Fin n) : first t u x ↔ Least v x := by
  rw [first,decide_eq_true_eq]
  constructor
  · intro h y e
    obtain ⟨k,hk,rfl⟩ := (v.project_eq _ _).mp e
    exact h k hk
  · exact fun h k hk => h _ ((v.project_eq _ _).mpr ⟨k,hk,rfl⟩)

theorem same_iff (v : Valid t u) (x y : Fin n) : same t u x y ↔ v.project x = v.project y := by
  rw [same,decide_eq_true_eq,v.project_eq]
  rfl

def invertible (t : Ops (Fin n)) (u : Fin n → Bool) (x : Fin n) : Bool :=
  decide (∃ y, same t u (t.mul x y) t.one ∧ same t u (t.mul y x) t.one)

theorem invertible_iff (v : Valid t u) (x : Fin n) :
    invertible t u x ↔ IsUnit v.quotient (v.project x) := by
  simp only [invertible,decide_eq_true_eq,same_iff v]
  constructor
  · exact fun ⟨y,h⟩ => ⟨v.project y,h⟩
  · rintro ⟨z,h⟩
    obtain ⟨y,rfl⟩ := Quotient.exists_rep z
    exact ⟨y,h⟩

def equalValues (t : Ops (Fin n)) (u : Fin n → Bool) (x : Fin n) (a b : Expr) : Bool :=
  (a.eval t label x).any fun y => (b.eval t label x).any (same t u y)

theorem equalValues_iff (v : Valid t u) (x : Fin n) (a b : Expr) :
    equalValues t u x a b ↔
      Root v.quotient (fun q => (label q).map v.project) (v.project x) a b := by
  simp only [equalValues,Root,Expr.map v.project v.projection]
  cases a.eval t label x <;> cases b.eval t label x <;> simp [same_iff v,eq_comm]

def indices (p : Fin n → Bool) : List (Option Rat) :=
  ((List.finRange n).filter p).map fun x => some x.val

def cardinality (p : Fin n → Bool) : List (Option Rat) :=
  [some ((List.finRange n).filter p).length]

/-- Interpret the equations and inverse witnesses in the quotient ring itself. -/
noncomputable def Query.read (v : Valid t u) : Query → List (Option Rat) := by
  classical
  exact fun
    | .isRing | .ideal => [some 1]
    | .order => cardinality fun x => decide (Least v x)
    | .coset q => indices fun x => decide ((label q).map v.project = some (v.project x))
    | .units => indices fun x => decide (Least v x ∧ IsUnit v.quotient (v.project x))
    | .roots a b => indices fun x => decide (Least v x ∧
        Root v.quotient (fun q => (label q).map v.project) (v.project x) a b)

def Query.eval (t : Ops (Fin n)) (u : Fin n → Bool) : Query → List (Option Rat)
  | .isRing | .ideal => [some 1]
  | .order => cardinality (first t u)
  | .coset q => indices fun x => (label q).any fun y => same t u y x
  | .units => indices fun x => first t u x && invertible t u x
  | .roots a b => indices fun x => first t u x && equalValues t u x a b

theorem Query.exact (v : Valid t u) (q : Query) : q.read v = q.eval t u := by
  classical
  cases q with
  | isRing | ideal => rfl
  | order =>
    apply congrArg cardinality
    funext x
    rw [Bool.eq_iff_iff,decide_eq_true_eq,first_iff v]
  | coset q =>
    apply congrArg indices
    funext x
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Option.any_eq_true,Option.map_eq_some_iff]
    simp only [same_iff v]
  | units =>
    apply congrArg indices
    funext x
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.and_eq_true_iff,first_iff v,invertible_iff v]
  | roots a b =>
    apply congrArg indices
    funext x
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.and_eq_true_iff,first_iff v,equalValues_iff v]

def invalid (ring : Bool) : Query → List (Option Rat)
  | .isRing => [some (if ring then 1 else 0)]
  | .ideal => [some 0]
  | _ => []

noncomputable def reading (n : Nat) (t : Ops (Fin n)) (u : Fin n → Bool)
    (qs : List Query) : List (Option Rat) := by
  classical
  exact if v : Valid t u then qs.flatMap (Query.read v)
    else qs.flatMap (invalid (decide (Laws t)))

def solve (n : Nat) (t : Ops (Fin n)) (u : Fin n → Bool) (qs : List Query) :=
  if ringTest t then
    if idealTest t u then qs.flatMap (Query.eval t u)
    else qs.flatMap (invalid true)
  else qs.flatMap (invalid false)

theorem exact (n : Nat) (t : Ops (Fin n)) (u : Fin n → Bool) (qs : List Query) :
    reading n t u qs = solve n t u qs := by
  classical
  unfold reading solve
  by_cases h : Laws t
  · rw [ite_eq_left ((ringTest_iff t).mpr h)]
    by_cases k : Ideal t u
    · have v : Valid t u := ⟨h,k⟩
      rw [dite_eq_left v,ite_eq_left ((idealTest_iff h u).mpr k),funext (Query.exact v)]
    · rw [dite_eq_right (fun v => k v.toIdeal),ite_eq_right (mt (idealTest_iff h u).mp k),
        decide_eq_true h]
  · rw [dite_eq_right (fun v => h v.toLaws),ite_eq_right (mt (ringTest_iff t).mp h),decide_eq_false h]

end Problema.Ring

namespace Problema.Standard.Rings

structure Input where
  n : Nat
  table : Ring.Ops (Fin n)
  ideal : Fin n → Bool
  queries : List Ring.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Ring.reading i.n i.table i.ideal i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Ring.solve i.n i.table i.ideal i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Ring.exact i.n i.table i.ideal i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Rings
