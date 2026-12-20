import Problema.Standard

namespace Problema.Field

/-- Labels name elements. Their natural order is used only for reporting. -/
structure Table (n : Nat) where
  zero : Fin n
  one : Fin n
  add : Fin n → Fin n → Fin n
  mul : Fin n → Fin n → Fin n

variable {n m : Nat} {f : Table n} {g : Table m}

/-- Field axioms on the full carrier. -/
structure IsField (f : Table n) : Prop where
  distinct : f.zero ≠ f.one
  add_comm : ∀ a b, f.add a b = f.add b a
  add_assoc : ∀ a b c, f.add (f.add a b) c = f.add a (f.add b c)
  add_zero : ∀ a, f.add a f.zero = a
  neg : ∀ a, ∃ b, f.add a b = f.zero
  mul_comm : ∀ a b, f.mul a b = f.mul b a
  mul_assoc : ∀ a b c, f.mul (f.mul a b) c = f.mul a (f.mul b c)
  mul_one : ∀ a, f.mul a f.one = a
  inv : ∀ a, a ≠ f.zero → ∃ b, f.mul a b = f.one
  distribute : ∀ a b c, f.mul a (f.add b c) = f.add (f.mul a b) (f.mul a c)

/-- Check cancellation for addition and for nonzero multipliers.
    On a finite carrier this replaces both existential inverse axioms. -/
def Valid (f : Table n) : Prop :=
  f.zero ≠ f.one ∧
  ∀ a, f.add a f.zero = a ∧ f.mul a f.one = a ∧
  ∀ b, f.add a b = f.add b a ∧ f.mul a b = f.mul b a ∧
  ∀ c, f.add (f.add a b) c = f.add a (f.add b c) ∧
    f.mul (f.mul a b) c = f.mul a (f.mul b c) ∧
    f.mul a (f.add b c) = f.add (f.mul a b) (f.mul a c) ∧
    (f.add a b = f.add a c → b = c) ∧
    (a ≠ f.zero → f.mul a b = f.mul a c → b = c)

instance (f : Table n) : Decidable (Valid f) := by
  unfold Valid
  infer_instance

private theorem finite_onto (s : Fin n → Bool) (t : Fin n → Fin n)
    (closed : ∀ x, s x → s (t x)) (inj : Function.Injective t)
    (y : Fin n) (hy : s y) : ∃ x, s x ∧ t x = y := by
  let xs := (List.finRange n).filter s
  have mem (x : Fin n) : x ∈ xs ↔ s x :=
    List.mem_filter.trans (and_iff_right (List.mem_finRange x))
  have nodup : (xs.map t).Nodup := by
    apply List.pairwise_map.mpr
    exact ((List.nodup_finRange n).filter s).imp fun h e => h (inj e)
  by_cases h : y ∈ xs.map t
  · obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    exact ⟨x,(mem _).mp hx,e⟩
  · have sub : y :: xs.map t ⊆ xs := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (mem _).mpr hy
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        exact (mem _).mpr (closed _ ((mem _).mp hx))
    have impossible := (List.nodup_cons.mpr ⟨h,nodup⟩).length_le_of_subset sub
    simp at impossible
    omega

theorem IsField.add_cancel (h : IsField f) (a : Fin n) : Function.Injective (f.add a) := by
  obtain ⟨b,hb⟩ := h.neg a
  intro x y he
  have eq := congrArg (f.add b) he
  rw [← h.add_assoc,← h.add_assoc,h.add_comm b a,hb,h.add_comm f.zero,
      h.add_zero,h.add_comm f.zero,h.add_zero] at eq
  exact eq

theorem IsField.mul_cancel (h : IsField f) (a : Fin n) (ha : a ≠ f.zero) :
    Function.Injective (f.mul a) := by
  obtain ⟨b,hb⟩ := h.inv a ha
  intro x y he
  have eq := congrArg (f.mul b) he
  rw [← h.mul_assoc,← h.mul_assoc,h.mul_comm b a,hb,h.mul_comm f.one,
      h.mul_one,h.mul_comm f.one,h.mul_one] at eq
  exact eq

theorem IsField.mul_zero (h : IsField f) (a : Fin n) : f.mul a f.zero = f.zero := by
  apply h.add_cancel (f.mul a f.zero)
  rw [← h.distribute,h.add_zero,h.add_zero]

theorem valid_iff (f : Table n) : Valid f ↔ IsField f := by
  constructor
  · rintro ⟨d,h⟩
    have pair (a b : Fin n) := (h a).2.2 b
    have triple (a b c : Fin n) := (pair a b).2.2 c
    refine ⟨d,fun a b => (pair a b).1,fun a b c => (triple a b c).1,
      fun a => (h a).1,?_,fun a b => (pair a b).2.1,fun a b c => (triple a b c).2.1,
      fun a => (h a).2.1,?_,fun a b c => (triple a b c).2.2.1⟩
    · intro a
      have inj : Function.Injective (f.add a) := fun {b c} => (triple a b c).2.2.2.1
      obtain ⟨b,_,e⟩ := finite_onto (fun _ => true) _ (fun _ _ => rfl) inj f.zero rfl
      exact ⟨b,e⟩
    · intro a ha
      have inj : Function.Injective (f.mul a) := fun {b c} => (triple a b c).2.2.2.2 ha
      obtain ⟨b,_,e⟩ := finite_onto (fun _ => true) _ (fun _ _ => rfl) inj f.one rfl
      exact ⟨b,e⟩
  · intro h
    exact ⟨h.distinct,fun a => ⟨h.add_zero a,h.mul_one a,fun b =>
      ⟨h.add_comm a b,h.mul_comm a b,fun c => ⟨h.add_assoc a b c,h.mul_assoc a b c,
       h.distribute a b c,fun e => h.add_cancel a e,fun ha e => h.mul_cancel a ha e⟩⟩⟩⟩

structure Subfield (f : Table n) (s : Fin n → Bool) : Prop where
  zero : s f.zero
  one : s f.one
  add : ∀ a b, s a → s b → s (f.add a b)
  mul : ∀ a b, s a → s b → s (f.mul a b)
  neg : ∀ a, s a → ∃ b, s b ∧ f.add a b = f.zero
  inv : ∀ a, s a → a ≠ f.zero → ∃ b, s b ∧ f.mul a b = f.one

def Closed (f : Table n) (s : Fin n → Bool) : Prop :=
  s f.one ∧ ∀ a, s a → ∀ b, s b → s (f.add a b) ∧ s (f.mul a b)

instance (f : Table n) (s : Fin n → Bool) : Decidable (Closed f s) := by
  unfold Closed
  infer_instance

/-- In a finite field, closure under the two operations and the presence
    of one force zero, additive inverses and nonzero reciprocals. -/
theorem subfield_iff (h : IsField f) (s : Fin n → Bool) : Subfield f s ↔ Closed f s := by
  constructor
  · exact fun k => ⟨k.one,fun a ha b hb => ⟨k.add a b ha hb,k.mul a b ha hb⟩⟩
  · rintro ⟨one,c⟩
    have translate (a : Fin n) (ha : s a) :=
      finite_onto s (f.add a) (fun b hb => (c a ha b hb).1) (h.add_cancel a)
    obtain ⟨z,hz,eq⟩ := translate f.one one f.one one
    have e := h.add_cancel f.one (eq.trans (h.add_zero f.one).symm)
    subst z
    exact ⟨hz,one,fun a b ha hb => (c a ha b hb).1,fun a b ha hb => (c a ha b hb).2,
      fun a ha => translate a ha f.zero hz,fun a ha nz =>
        finite_onto s (f.mul a) (fun b hb => (c a ha b hb).2) (h.mul_cancel a nz) f.one one⟩

structure Embedding (g : Table m) (f : Table n) (u : Fin m → Fin n) : Prop where
  zero : u g.zero = f.zero
  one : u g.one = f.one
  add : ∀ a b, u (g.add a b) = f.add (u a) (u b)
  mul : ∀ a b, u (g.mul a b) = f.mul (u a) (u b)
  injective : Function.Injective u

def Preserves (g : Table m) (f : Table n) (u : Fin m → Fin n) : Prop :=
  u g.one = f.one ∧ ∀ a b, u (g.add a b) = f.add (u a) (u b) ∧
    u (g.mul a b) = f.mul (u a) (u b)

instance (g : Table m) (f : Table n) (u : Fin m → Fin n) : Decidable (Preserves g f u) := by
  unfold Preserves
  infer_instance

/-- A unital map preserving both operations cannot collapse two elements. -/
theorem embedding_iff (k : IsField g) (h : IsField f) (u : Fin m → Fin n) :
    Embedding g f u ↔ Preserves g f u := by
  constructor
  · exact fun e => ⟨e.one,fun a b => ⟨e.add a b,e.mul a b⟩⟩
  · rintro ⟨one,p⟩
    have zero := h.add_cancel (u g.zero)
      ((p g.zero g.zero).1.symm.trans (by rw [k.add_zero,h.add_zero]))
    refine ⟨zero,one,fun a b => (p a b).1,fun a b => (p a b).2,?_⟩
    intro a b eq
    obtain ⟨c,hc⟩ := k.neg a
    have z : u (g.add b c) = f.zero := by rw [(p b c).1,← eq,← (p a c).1,hc,zero]
    by_cases ne : g.add b c = g.zero
    · apply k.add_cancel c
      rw [k.add_comm c a,k.add_comm c b,hc,ne]
    obtain ⟨d,hd⟩ := k.inv _ ne
    have bad := (p (g.add b c) d).2
    rw [hd,one,z,h.mul_comm,h.mul_zero] at bad
    exact (h.distinct bad.symm).elim

theorem Embedding.range (e : Embedding g f u) (h : IsField f) :
    Subfield f (fun y => decide (∃ x, u x = y)) := by
  apply (subfield_iff h _).mpr
  simp only [Closed,decide_eq_true_eq]
  refine ⟨⟨_,e.one⟩,?_⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  exact ⟨⟨_,e.add a b⟩,⟨_,e.mul a b⟩⟩

inductive Op where
  | add | sub | mul | div

def Op.Holds (f : Table n) (x y z : Fin n) : Op → Prop
  | .add => f.add x y = z
  | .sub => f.add y z = x
  | .mul => f.mul x y = z
  | .div => y ≠ f.zero ∧ f.mul y z = x

private def find (p : Fin n → Prop) [DecidablePred p] :=
  (List.finRange n).find? fun x => decide (p x)

private theorem find_exact (p : Fin n → Prop) [DecidablePred p]
    (unique : ∀ a b, p a → p b → a = b) (x : Fin n) : find p = some x ↔ p x := by
  have sound {y} (e : find p = some y) : p y :=
    of_decide_eq_true (List.find?_some (p := fun i => decide (p i)) e)
  refine ⟨sound,?_⟩
  intro hx
  have someValue : (find p).isSome := List.find?_isSome.mpr
    ⟨x,List.mem_finRange x,decide_eq_true hx⟩
  obtain ⟨y,e⟩ := Option.isSome_iff_exists.mp someValue
  exact e.trans (congrArg some (unique y x (sound e) hx))

def Op.eval (f : Table n) (x y : Fin n) : Op → Option (Fin n)
  | .add => some (f.add x y)
  | .sub => (find (fun b => f.add y b = f.zero)).map fun b => f.add b x
  | .mul => some (f.mul x y)
  | .div => if y = f.zero then none else
    (find (fun b => f.mul y b = f.one)).map fun b => f.mul b x

theorem Op.correct (h : IsField f) (x y z : Fin n) (op : Op) :
    op.eval f x y = some z ↔ op.Holds f x y z := by
  cases op with
  | add | mul => simp only [eval,Holds,Option.some.injEq]
  | sub =>
    obtain ⟨b,hb⟩ := h.neg y
    have e := (find_exact (fun t => f.add y t = f.zero)
      (fun _ _ l r => h.add_cancel y (l.trans r.symm)) b).mpr hb
    have eq : f.add y (f.add b x) = x := by
      rw [← h.add_assoc,hb,h.add_comm,h.add_zero]
    rw [eval,e,Option.map_some,Option.some.injEq,Holds]
    exact ⟨fun hz => hz ▸ eq,fun hz => h.add_cancel y (eq.trans hz.symm)⟩
  | div =>
    by_cases hy : y = f.zero
    · simp [eval,Holds,hy]
    obtain ⟨b,hb⟩ := h.inv y hy
    have e := (find_exact (fun t => f.mul y t = f.one)
      (fun _ _ l r => h.mul_cancel y hy (l.trans r.symm)) b).mpr hb
    have eq : f.mul y (f.mul b x) = x := by
      rw [← h.mul_assoc,hb,h.mul_comm,h.mul_one]
    rw [eval,ite_eq_right hy,e,Option.map_some,Option.some.injEq,Holds,and_iff_right hy]
    exact ⟨fun hz => hz ▸ eq,fun hz => h.mul_cancel y hy (eq.trans hz.symm)⟩

/-- A lift evaluates its argument in the source field before applying
    the proposed embedding into the enclosing field. -/
inductive Expr : Nat → Type where
  | label {n : Nat} (v : Option Rat) : Expr n
  | apply {n : Nat} (op : Op) (a b : Expr n) : Expr n
  | lift {n : Nat} (m : Nat) (g : Table m) (u : Fin m → Fin n) (a : Expr m) : Expr n

def Expr.Denotes {n : Nat} (f : Table n) (z : Fin n) : Expr n → Prop
  | .label v => v = some z.val
  | .apply op a b => ∃ x y, a.Denotes f x ∧ b.Denotes f y ∧ op.Holds f x y z
  | .lift _ g u a => IsField g ∧ Embedding g f u ∧ ∃ x, a.Denotes g x ∧ u x = z

def Expr.eval {n : Nat} (f : Table n) : Expr n → Option (Fin n)
  | .label v => find (fun x => v = some x.val)
  | .apply op a b => (a.eval f).bind fun x => (b.eval f).bind fun y => op.eval f x y
  | .lift _ g u a => if Valid g ∧ Preserves g f u then (a.eval g).map u else none

theorem Expr.correct (h : IsField f) (a : Expr n) (z : Fin n) :
    a.eval f = some z ↔ a.Denotes f z := by
  induction a with
  | label v =>
    rw [eval,Denotes]
    apply find_exact
    intro x y l r
    exact Fin.ext (Rat.natCast_inj.mp (Option.some.inj (l.symm.trans r)))
  | apply op a b i j =>
    simp only [eval,Denotes,Option.bind_eq_some_iff,i h,j h,Op.correct h]
    constructor
    · rintro ⟨x,hx,y,hy,hz⟩
      exact ⟨x,y,hx,hy,hz⟩
    · rintro ⟨x,y,hx,hy,hz⟩
      exact ⟨x,hx,y,hy,hz⟩
  | lift m g u a i =>
    by_cases k : Valid g
    · have gf := (valid_iff g).mp k
      simp only [eval,Denotes,k,gf,embedding_iff gf h,true_and]
      split
      · rename_i e
        simp only [e,true_and,Option.map_eq_some_iff,i gf]
      · rename_i e
        simp [e]
    · have bad := mt (valid_iff g).mpr k
      simp [eval,Denotes,k,bad]

open Classical in
noncomputable def Expr.read (f : Table n) (a : Expr n) : Option (Fin n) :=
  if e : ∃ z, a.Denotes f z then some (Classical.choose e) else none

theorem Expr.exact (h : IsField f) (a : Expr n) : a.read f = a.eval f := by
  unfold read
  split
  · rename_i e
    exact ((a.correct h _).mpr (Classical.choose_spec e)).symm
  · rename_i e
    cases result : a.eval f with
    | none => rfl
    | some z => exact (e ⟨z,(a.correct h _).mp result⟩).elim

inductive Query (n : Nat) where
  | field
  | value (a : Expr n)
  | subfield (s : Fin n → Bool)
  | embedding (m : Nat) (g : Table m) (u : Fin m → Fin n)

def indicator (p : Prop) [Decidable p] : Option Rat := some (if p then 1 else 0)

open Classical in
noncomputable def Query.read (f : Table n) : Query n → Option Rat
  | .field => indicator (IsField f)
  | .value a => if IsField f then (a.read f).map (fun x => x.val) else none
  | .subfield s => indicator (IsField f ∧ Subfield f s)
  | .embedding _ g u => indicator (IsField f ∧ IsField g ∧ Embedding g f u)

def Query.eval (f : Table n) : Query n → Option Rat
  | .field => some 1
  | .value a => (a.eval f).map (fun x => x.val)
  | .subfield s => indicator (Closed f s)
  | .embedding _ g u => indicator (Valid g ∧ Preserves g f u)

def Query.invalid : Query n → Option Rat
  | .value _ => none
  | _ => some 0

theorem Query.exact (h : IsField f) (q : Query n) : q.read f = q.eval f := by
  cases q with
  | field | value | subfield => simp [read,eval,indicator,h,subfield_iff h,Expr.exact h]
  | embedding m g u =>
    by_cases k : IsField g
    · simp [read,eval,indicator,h,valid_iff,k,embedding_iff k h]
    · simp [read,eval,indicator,h,valid_iff,k]

theorem Query.invalid_exact (h : ¬IsField f) (q : Query n) : q.read f = q.invalid := by
  cases q <;> simp [read,invalid,indicator,h]

noncomputable def reading (n : Nat) (f : Table n) (qs : List (Query n)) :=
  qs.map (Query.read f)

def solve (n : Nat) (f : Table n) (qs : List (Query n)) :=
  if Valid f then qs.map (Query.eval f) else qs.map Query.invalid

theorem exact (n : Nat) (f : Table n) (qs : List (Query n)) :
    reading n f qs = solve n f qs := by
  unfold reading solve
  split
  · rename_i h
    rw [funext (Query.exact ((valid_iff _).mp h))]
  · rename_i h
    rw [funext (Query.invalid_exact (mt (valid_iff _).mpr h))]

end Problema.Field

namespace Problema.Standard.Fields

structure Input where
  n : Nat
  table : Field.Table n
  queries : List (Field.Query n)
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Field.reading i.n i.table i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Field.solve i.n i.table i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Field.exact i.n i.table i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Fields
