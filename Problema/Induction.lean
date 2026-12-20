import Problema.Standard

namespace Problema.Induction

/-- Atoms may name different predicates and tuples in the same rule system. -/
structure Rule (α : Type) where
  conclusion : α
  premises : List α
  enabled : Bool := true

variable {α : Type} {n : Nat}

/-- Finite derivations. In particular, an unsupported cycle proves nothing. -/
inductive Generated (rs : List (Rule α)) : α → Prop
  | apply (r : Rule α) (rule : r ∈ rs) (active : r.enabled)
      (sub : ∀ a ∈ r.premises, Generated rs a) : Generated rs r.conclusion

def Consequence (rs : List (Rule α)) (P : α → Prop) (x : α) : Prop :=
  ∃ r ∈ rs, r.conclusion = x ∧ r.enabled ∧ ∀ a ∈ r.premises, P a

def Closed (rs : List (Rule α)) (P : α → Prop) : Prop :=
  ∀ x, Consequence rs P x → P x

def Fixed (rs : List (Rule α)) (P : α → Prop) : Prop :=
  ∀ x, Consequence rs P x ↔ P x

theorem monotone (rs : List (Rule α)) {P Q : α → Prop} (h : ∀ x, P x → Q x) (x : α) :
    Consequence rs P x → Consequence rs Q x := by
  rintro ⟨r,hr,e,t,f⟩
  exact ⟨r,hr,e,t,fun a ha => h a (f a ha)⟩

theorem fixed (rs : List (Rule α)) : Fixed rs (Generated rs) := by
  intro x
  constructor
  · rintro ⟨r,hr,rfl,t,f⟩
    exact .apply r hr t f
  · intro h
    cases h with
    | apply r hr t f => exact ⟨r,hr,rfl,t,f⟩

/-- Rule induction allows the parameter to change at each premise. -/
theorem rule_induction {β : Type} (rs : List (Rule α)) (P : α → β → Prop)
    (step : ∀ r ∈ rs, r.enabled →
      (∀ a ∈ r.premises, Generated rs a ∧ ∀ b, P a b) → ∀ b, P r.conclusion b)
    {x : α} (d : Generated rs x) : ∀ b, P x b := by
  induction d with
  | apply r hr t sub ih => exact step r hr t fun a ha => ⟨sub a ha,ih a ha⟩

/-- The strengthened induction condition is necessary as well as sufficient. -/
theorem induction_iff (rs : List (Rule α)) (P : α → Prop) :
    (∀ x, Generated rs x → P x) ↔ Closed rs (fun x => Generated rs x ∧ P x) := by
  constructor
  · rintro h x ⟨r,hr,rfl,t,f⟩
    have d := Generated.apply r hr t fun a ha => (f a ha).1
    exact ⟨d,h _ d⟩
  · intro h x d
    refine rule_induction rs (fun a (_ : Unit) => P a) ?_ d ()
    intro r hr t f _
    exact (h _ ⟨r,hr,rfl,t,fun a ha => ⟨(f a ha).1,(f a ha).2 ()⟩⟩).2

theorem least (rs : List (Rule α)) {P : α → Prop} (h : Closed rs P) :
    ∀ x, Generated rs x → P x := by
  refine (induction_iff rs P).mpr fun x e => ?_
  exact ⟨(fixed rs x).mp (monotone rs (fun _ => And.left) x e),
    h x (monotone rs (fun _ => And.right) x e)⟩

theorem least_fixed (rs : List (Rule α)) (x : α) :
    Generated rs x ↔ ∀ P, Fixed rs P → P x :=
  ⟨fun d _ h => least rs (fun a => (h a).mp) x d,fun h => h _ (fixed rs)⟩

/-- A proof may share earlier steps. The newest step is stored first. -/
inductive Trace (rs : List (Rule α)) : List α → Prop
  | empty : Trace rs []
  | step {xs : List α} {x : α} (before : Trace rs xs)
      (reason : Consequence rs (· ∈ xs) x) : Trace rs (x :: xs)

theorem Trace.sound {rs : List (Rule α)} {xs : List α} (t : Trace rs xs) :
    ∀ x ∈ xs, Generated rs x := by
  induction t with
  | empty => simp
  | step _ reason ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (fixed rs _).mp (monotone rs ih _ reason)
    · exact ih _ hx

/-- External certificates are in chronological order. Every step must be justified. -/
def Proves (rs : List (Rule α)) (x : α) (steps : List α) : Prop :=
  Trace rs steps.reverse ∧ x ∈ steps

section
variable [DecidableEq α]

def ready (p : α → Bool) (r : Rule α) := r.enabled && r.premises.all p

def supported (rs : List (Rule α)) (p : α → Bool) (x : α) :=
  rs.any fun r => decide (r.conclusion = x) && ready p r

theorem supported_iff (rs : List (Rule α)) (p : α → Bool) (x : α) :
    supported rs p x ↔ Consequence rs (fun a => p a) x := by
  simp only [supported,ready,Consequence,List.any_eq_true,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq]

private def replay (rs : List (Rule α)) : List α → Bool
  | [] => true
  | x :: xs => replay rs xs && supported rs (xs.contains ·) x

private theorem replay_iff (rs : List (Rule α)) (xs : List α) :
    replay rs xs ↔ Trace rs xs := by
  induction xs with
  | nil => exact ⟨fun _ => .empty, fun _ => rfl⟩
  | cons x xs ih =>
    simp only [replay,Bool.and_eq_true,ih,supported_iff,List.contains_iff_mem]
    exact ⟨fun h => .step h.1 h.2,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩

def check (rs : List (Rule α)) (x : α) (steps : List α) :=
  replay rs steps.reverse && steps.contains x

theorem check_iff (rs : List (Rule α)) (x : α) (steps : List α) :
    check rs x steps ↔ Proves rs x steps := by
  simp only [check,Proves,Bool.and_eq_true,replay_iff,List.contains_iff_mem]

theorem check_sound {rs : List (Rule α)} {x : α} {steps : List α}
    (h : check rs x steps) : Generated rs x := by
  have ⟨t,m⟩ := (check_iff _ _ _).mp h
  exact t.sound x (List.mem_reverse.mpr m)

end

abbrev Rules (n : Nat) := List (Rule (Fin n))

private def fresh (xs : List (Fin n)) (r : Rule (Fin n)) :=
  !xs.contains r.conclusion && ready (xs.contains ·) r

private def build (rs : Rules n) : Nat → List (Fin n) → List (Fin n)
  | 0, xs => xs
  | k+1, xs =>
    match rs.find? (fresh xs) with
    | none => xs
    | some r => build rs k (r.conclusion :: xs)

private theorem built (rs : Rules n) (k : Nat) (xs : List (Fin n)) (t : Trace rs xs)
    (d : xs.Nodup) (fuel : n ≤ k + xs.length) :
    Trace rs (build rs k xs) ∧ (build rs k xs).Nodup ∧ Closed rs (· ∈ build rs k xs) := by
  induction k generalizing xs with
  | zero =>
    refine ⟨t,d,fun x _ => ?_⟩
    change x ∈ xs
    apply Classical.byContradiction
    intro h
    have sub : x :: xs ⊆ List.finRange n := fun a _ => List.mem_finRange a
    have tooLong := (List.nodup_cons.mpr ⟨h,d⟩).length_le_of_subset sub
    simp only [List.length_cons,List.length_finRange] at tooLong
    omega
  | succ k ih =>
    rw [build]
    split
    · rename_i h
      refine ⟨t,d,?_⟩
      rintro x ⟨r,hr,rfl,e,f⟩
      apply Classical.byContradiction
      intro m
      exact List.find?_eq_none.mp h r hr (by simpa [fresh,ready,m,e,List.all_eq_true] using f)
    · rename_i r h
      have u := List.find?_some h
      simp only [fresh,ready,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
        List.all_eq_true,List.contains_iff_mem] at u
      refine ih _ (.step t ⟨r,List.mem_of_find?_eq_some h,rfl,u.2⟩)
        (List.nodup_cons.mpr ⟨fun m => u.1 (List.contains_iff_mem.mpr m),d⟩) ?_
      simp only [List.length_cons]
      omega

/-- One chronological certificate for every derivable atom at once. -/
def construct (rs : Rules n) := (build rs n []).reverse

theorem construct_correct (rs : Rules n) :
    Trace rs (construct rs).reverse ∧ (construct rs).Nodup ∧ Closed rs (· ∈ construct rs) := by
  have ⟨t,d,c⟩ := built rs n [] .empty (by simp) (by simp)
  exact ⟨by simpa [construct] using t,(List.reverse_perm _).symm.nodup d,by simpa [construct,Closed] using c⟩

theorem construct_iff (rs : Rules n) (x : Fin n) : x ∈ construct rs ↔ Generated rs x :=
  ⟨fun h => (construct_correct rs).1.sound x (List.mem_reverse.mpr h),
    least rs (construct_correct rs).2.2 x⟩

theorem check_complete (rs : Rules n) (x : Fin n) :
    check rs x (construct rs) ↔ Generated rs x := by
  rw [check_iff,Proves,and_iff_right (construct_correct rs).1,construct_iff]

def closedB (rs : Rules n) (p : Fin n → Bool) :=
  rs.all fun r => decide (ready p r = true → p r.conclusion = true)

theorem closed_iff (rs : Rules n) (p : Fin n → Bool) :
    closedB rs p ↔ Closed rs (fun x => p x) := by
  simp only [closedB,List.all_eq_true,decide_eq_true_eq,ready,Bool.and_eq_true]
  constructor
  · rintro h x ⟨r,hr,rfl,t,f⟩
    exact h r hr ⟨t,f⟩
  · rintro h r hr ⟨t,f⟩
    exact h _ ⟨r,hr,rfl,t,f⟩

def fixedB (rs : Rules n) (p : Fin n → Bool) :=
  (List.finRange n).all fun x => supported rs p x == p x

theorem fixed_iff (rs : Rules n) (p : Fin n → Bool) :
    fixedB rs p ↔ Fixed rs (fun x => p x) := by
  simp only [fixedB,List.all_eq_true,List.mem_finRange,forall_const,beq_iff_eq,Fixed]
  apply forall_congr'
  intro x
  rw [Bool.eq_iff_iff,supported_iff]

def derived (rs : Rules n) (x : Fin n) : Bool := (construct rs).contains x

theorem derived_iff (rs : Rules n) (x : Fin n) :
    derived rs x ↔ Generated rs x := by
  rw [derived,List.contains_iff_mem,construct_iff]

def inductiveCheck (rs : Rules n) (p : Fin n → Bool) :=
  closedB rs (fun x => derived rs x && p x)

theorem inductiveCheck_iff (rs : Rules n) (p : Fin n → Bool) :
    inductiveCheck rs p ↔ ∀ x, Generated rs x → p x := by
  simp only [inductiveCheck,closed_iff,Bool.and_eq_true,derived_iff,induction_iff]

def positive (v : Option Rat) : Bool := v.any fun q => decide (0 < q)

def atoms (xs : List (Fin n)) : Fin n → Bool := (xs.contains ·)

def predicate (values : List (Option Rat)) : Fin n → Bool :=
  fun i => positive (values[i.val]?.join)

inductive Query (n : Nat) where
  | members
  | size
  | project (labels : List (Option Rat))
  | derivable (x : Fin n)
  | invariant (p : Fin n → Bool)
  | closed (p : Fin n → Bool)
  | fixed (p : Fin n → Bool)
  | proof (x : Fin n) (steps : List (Fin n))

def indicator (p : Prop) [Decidable p] : List (Option Rat) := [some (if p then 1 else 0)]

open Classical in
noncomputable def Query.read (rs : Rules n) : Query n → List (Option Rat)
  | .members => ((List.finRange n).filter fun x => decide (Generated rs x)).map fun x => some x.val
  | .size => [some ((List.finRange n).filter fun x => decide (Generated rs x)).length]
  | .project labels =>
    ((List.finRange n).filter fun x => decide (Generated rs x)).map fun x => labels[x.val]?.join
  | .derivable x => indicator (Generated rs x)
  | .invariant p => indicator (∀ x, Generated rs x → p x)
  | .closed p => indicator (Closed rs (fun x => p x))
  | .fixed p => indicator (Fixed rs (fun x => p x))
  | .proof x steps => indicator (Proves rs x steps)

def Query.eval (rs : Rules n) : Query n → List (Option Rat)
  | .members => ((List.finRange n).filter (derived rs)).map fun x => some x.val
  | .size => [some (construct rs).length]
  | .project labels =>
    ((List.finRange n).filter (derived rs)).map fun x => labels[x.val]?.join
  | .derivable x => indicator (derived rs x)
  | .invariant p => indicator (inductiveCheck rs p)
  | .closed p => indicator (closedB rs p)
  | .fixed p => indicator (fixedB rs p)
  | .proof x steps => indicator (check rs x steps)

theorem size_eq (rs : Rules n) :
    ((List.finRange n).filter (derived rs)).length = (construct rs).length := by
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup
    ((List.nodup_finRange n).filter _) (construct_correct rs).2.1).mpr ?_)
  intro x
  simp only [List.mem_filter,List.mem_finRange,derived,List.contains_iff_mem,true_and]

theorem Query.exact (rs : Rules n) (q : Query n) : q.read rs = q.eval rs := by
  classical
  have eq : (fun x => decide (Generated rs x)) = derived rs := by
    funext x
    rw [Bool.eq_iff_iff,decide_eq_true_eq,derived_iff]
  cases q <;> simp only [read,eval,eq,size_eq,indicator,derived_iff,inductiveCheck_iff,
    closed_iff,fixed_iff,check_iff]

noncomputable def reading (n : Nat) (rs : Rules n) (qs : List (Query n)) := qs.flatMap (Query.read rs)
def solve (n : Nat) (rs : Rules n) (qs : List (Query n)) := qs.flatMap (Query.eval rs)

theorem exact (n : Nat) (rs : Rules n) (qs : List (Query n)) :
    reading n rs qs = solve n rs qs := by
  rw [reading,solve,funext (Query.exact rs)]

end Problema.Induction

namespace Problema.Standard.InductiveRules

structure Input where
  n : Nat
  rules : Induction.Rules n
  queries : List (Induction.Query n)
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Induction.reading i.n i.rules i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Induction.solve i.n i.rules i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Induction.exact i.n i.rules i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.InductiveRules
