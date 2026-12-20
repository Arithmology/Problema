import Problema.Standard
import Problema.Topology

namespace Problema.Measure

open Topology
variable {n : Nat}

/-- The usual sigma algebra axioms, spelling out membership in a countable union. -/
structure IsSigma (s : Topology.Region n → Prop) : Prop where
  whole : s (fun _ => true)
  complement : ∀ a, s a → s (fun x => !(a x))
  unions : ∀ (a : Nat → Topology.Region n) (u : Topology.Region n), (∀ i, s (a i)) →
    (∀ x, u x ↔ ∃ i, a i x) → s u

/-- On a finite carrier, pick at most one covering event per point. -/
theorem IsSigma.topology {s : Topology.Region n → Prop} (h : IsSigma s) : IsTopology s := by
  refine ⟨h.whole,?_,?_⟩
  · intro a b ha hb
    let f : Nat → Topology.Region n := fun i x => if i = 0 then !(a x) else !(b x)
    have hu : s (fun x => !(a x && b x)) := by
      apply h.unions f
      · intro i
        by_cases hi : i = 0
        · simpa only [f, hi, ite_true] using h.complement a ha
        · simpa only [f, hi, ite_false] using h.complement b hb
      · intro x
        constructor
        · intro hx
          by_cases ax : a x
          · exact ⟨1,by simpa [f,ax] using hx⟩
          · exact ⟨0,by simp [f,ax]⟩
        · rintro ⟨i,hi⟩
          by_cases e : i = 0 <;> simp [f,e] at hi <;> simp [hi]
    simpa using h.complement _ hu
  · intro u cover
    have empty : s (fun _ => false) := h.complement _ h.whole
    have events : ∀ x, ∃ v, s v ∧ (u x → v x) ∧ ∀ y, v y → u y := by
      intro x
      by_cases hx : u x
      · obtain ⟨v,hv,vx,sub⟩ := cover x hx
        exact ⟨v,hv,fun _ => vx,sub⟩
      · exact ⟨_,empty,fun k => absurd k hx,by simp⟩
    obtain ⟨v,hv⟩ := Classical.axiomOfChoice events
    let f : Nat → Topology.Region n := fun i => if hi : i < n then v ⟨i,hi⟩ else fun _ => false
    apply h.unions f
    · intro i
      unfold f
      split
      · exact (hv _).1
      · exact empty
    · intro x
      constructor
      · exact fun hx => ⟨x.val,by simpa only [f,dite_eq_left x.isLt] using (hv x).2.1 hx⟩
      · rintro ⟨i,hi⟩
        unfold f at hi
        split at hi
        · exact (hv _).2.2 x hi
        · contradiction

/-- Close the generators under complement before taking finite intersections
    and arbitrary unions. This is the independent event specification. -/
def cuts (gs : Family n) : Family n := gs ++ gs.map (fun g x => !(g x))
abbrev Event (gs : Family n) := IsOpen (cuts gs)

/-- The evaluator compares membership signatures, without building any unions. -/
def atom (gs : Family n) (x : Fin n) : Topology.Region n :=
  fun y => gs.all fun g => g x == g y

theorem atom_iff (gs : Family n) (x y : Fin n) :
    atom gs x y ↔ ∀ g ∈ gs, g x = g y := by simp [atom]

theorem principal_eq (gs : Family n) (x : Fin n) :
    principal (cuts gs) x = atom gs x := by
  funext y
  rw [Bool.eq_iff_iff,principal_iff,atom_iff]
  constructor
  · intro h g hg
    have pos := h g (List.mem_append_left _ hg)
    have neg := h (fun i => !(g i))
      (List.mem_append_right gs (List.mem_map.mpr ⟨g,hg,rfl⟩))
    cases hx : g x <;> cases hy : g y <;> simp_all
  · intro h a ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [h a ha]; exact id
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
      simp only [h g hg,imp_self]

theorem atom_event (gs : Family n) (x : Fin n) : Event gs (atom gs x) := by
  rw [← principal_eq]
  exact principal_open _ _

def ConstantOnAtoms (gs : Family n) {α : Type} (f : Fin n → α) :=
  ∀ x y, atom gs x y → f x = f y

instance (gs : Family n) {α : Type} [DecidableEq α] (f : Fin n → α) :
    Decidable (ConstantOnAtoms gs f) := by unfold ConstantOnAtoms; infer_instance

theorem event_iff (gs : Family n) (a : Topology.Region n) :
    Event gs a ↔ ConstantOnAtoms gs a := by
  rw [Event,upper_iff]
  simp only [Upper,principal_eq]
  constructor
  · intro h x y xy
    exact Bool.eq_iff_iff.mpr ⟨fun hx => h x hx y xy,fun hy =>
      h y hy x ((atom_iff _ _ _).mpr fun g hg => ((atom_iff _ _ _).mp xy g hg).symm)⟩
  · exact fun h x hx y xy => (h x y xy).symm.trans hx

theorem generated (gs : Family n) : IsSigma (Event gs) := by
  refine ⟨(Topology.generated _).whole,?_,?_⟩
  · intro a ha
    exact (event_iff _ _).mpr fun x y xy => congrArg Bool.not ((event_iff _ _).mp ha x y xy)
  · intro a u ha hu
    refine (event_iff _ _).mpr fun x y xy => ?_
    rw [Bool.eq_iff_iff,hu,hu]
    exact exists_congr fun i => Bool.eq_iff_iff.mp ((event_iff _ _).mp (ha i) x y xy)

theorem generator_event (gs : Family n) (g : Topology.Region n) (hg : g ∈ gs) : Event gs g :=
  generator_open _ _ (List.mem_append_left _ hg)

theorem least (gs : Family n) (s : Topology.Region n → Prop) (hs : IsSigma s)
    (contains : ∀ g ∈ gs, s g) (a : Topology.Region n) (ha : Event gs a) : s a := by
  refine Topology.least _ _ hs.topology ?_ a ha
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact contains _ hg
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
    exact hs.complement _ (contains _ hu)

theorem represented (s : Topology.Region n → Prop) (hs : IsSigma s) :
    ∃ gs : Family n, ∀ a, Event gs a ↔ s a := by
  obtain ⟨gs,h⟩ := Topology.represented s hs.topology
  refine ⟨gs,fun a => ⟨least gs s hs (fun g hg => (h g).mp (generator_open _ _ hg)) a,?_⟩⟩
  exact fun ha => Topology.least _ _ (Topology.generated _) (generator_event gs) _ ((h _).mpr ha)

abbrev Column (n : Nat) := Fin n → Rat

def fiber (f : Column n) (z : Rat) : Topology.Region n := fun x => decide (f x = z)

def Measurable (gs : Family n) (f : Column n) := ∀ x, Event gs (fiber f (f x))

instance (gs : Family n) (f : Column n) : Decidable (Measurable gs f) := by
  unfold Measurable
  infer_instance

theorem measurable_iff (gs : Family n) (f : Column n) :
    Measurable gs f ↔ ConstantOnAtoms gs f := by
  constructor
  · intro h x y xy
    have he := (event_iff _ _).mp (h y) x y xy
    simpa [fiber] using he
  · intro h x
    exact (event_iff _ _).mpr fun i j ij => congrArg (fun z => decide (z = f x)) (h i j ij)

theorem preimages (gs : Family n) (f : Column n) :
    Measurable gs f ↔ ∀ p : Rat → Bool, Event gs (fun x => p (f x)) :=
  ⟨fun h p => (event_iff _ _).mpr fun i j ij => congrArg p ((measurable_iff _ _).mp h i j ij),
   fun h x => h (fun z => decide (z = f x))⟩

def mass (w : Column n) (a : Topology.Region n) :=
  ((List.finRange n).map fun x => if a x then w x else 0).sum

private theorem sum_zero {α : Type} (xs : List α) :
    (xs.map (fun _ => (0 : Rat))).sum = 0 := by
  induction xs <;> simp_all [Rat.zero_add]

private theorem sum_add {α : Type} (xs : List α) (f g : α → Rat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [Rat.add_assoc,Rat.add_assoc,Rat.add_left_comm (g x)]

private theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,sum_zero]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,sum_add]

private theorem sum_hit {α : Type} [DecidableEq α] (xs : List α) (i : α) (z : Rat)
    (hd : xs.Nodup) :
    (xs.map fun j => if i = j then z else 0).sum = if i ∈ xs then z else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx,ht⟩ := List.nodup_cons.mp hd
    by_cases h : i = x
    · subst i; simp [ih ht,hx,Rat.add_zero]
    · simp [ih ht,h,Rat.zero_add]

theorem mass_empty (w : Column n) : mass w (fun _ => false) = 0 := by
  simp [mass,sum_zero]

theorem monotone (w : Column n) (hw : ∀ x, 0 ≤ w x)
    (a b : Topology.Region n) (h : ∀ x, a x → b x) : mass w a ≤ mass w b := by
  unfold mass
  induction List.finRange n with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Rat.le_trans _ (Rat.add_le_add_left.mpr ih)
    apply Rat.add_le_add_right.mpr
    by_cases ha : a x
    · simp only [ha,h x ha,ite_true,Rat.le_refl]
    · simp [ha]
      split
      · exact hw x
      · exact Rat.le_refl

theorem nonnegative (w : Column n) (hw : ∀ x, 0 ≤ w x) (a : Topology.Region n) :
    0 ≤ mass w a := by
  rw [← mass_empty w]
  exact monotone w hw _ _ (by simp)

private theorem finite_cover (a : Nat → Topology.Region n) (u : Topology.Region n)
    (hu : ∀ x, u x ↔ ∃ i, a i x) (xs : List (Fin n)) :
    ∃ k, ∀ x ∈ xs, u x → ∃ i < k, a i x := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases hx : u x
    · obtain ⟨i,hi⟩ := (hu x).mp hx
      refine ⟨k+i+1,fun y hy uy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨i,by omega,hi⟩
      · obtain ⟨j,hj,h⟩ := hk y hy uy
        exact ⟨j,by omega,h⟩
    · refine ⟨k,fun y hy uy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · contradiction
      · exact hk y hy uy

/-- Countable additivity as eventual equality of the partial sums.
    On a finite space no limiting argument or completeness of ℚ is needed. -/
theorem countable_additivity (w : Column n) (a : Nat → Topology.Region n)
    (disjoint : ∀ i j x, a i x → a j x → i = j) (u : Topology.Region n)
    (hu : ∀ x, u x ↔ ∃ i, a i x) :
    ∃ k, ∀ m ≥ k, ((List.range m).map fun i => mass w (a i)).sum = mass w u := by
  obtain ⟨k,hk⟩ := finite_cover a u hu (List.finRange n)
  refine ⟨k,fun m hm => ?_⟩
  unfold mass
  rw [sum_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  by_cases ux : u x
  · obtain ⟨i,hi,ax⟩ := hk x hx ux
    have eq (j : Nat) : a j x ↔ i = j :=
      ⟨fun h => disjoint i j x ax h,fun h => h ▸ ax⟩
    simp only [eq,sum_hit _ _ _ List.nodup_range,List.mem_range,
      Nat.lt_of_lt_of_le hi hm,ux,ite_true]
  · have no (i : Nat) : ¬ a i x := fun h => ux ((hu x).mpr ⟨i,h⟩)
    simp [no,ux,sum_zero]

def levels (f : Column n) := Fraction.domain ((List.finRange n).map fun x => some (f x))

/-- Simple integral by distinct levels and the masses of their inverse images. -/
def integral (w f : Column n) :=
  ((levels f).values.map fun z => z * mass w (fiber f z)).sum

def weighted (w f : Column n) := ((List.finRange n).map fun x => f x * w x).sum

private theorem mul_sum {α : Type} (xs : List α) (z : Rat) (f : α → Rat) :
    z * (xs.map f).sum = (xs.map fun x => z * f x).sum := by
  induction xs <;> simp_all [Rat.mul_add]

theorem integral_exact (w f : Column n) : integral w f = weighted w f := by
  simp only [integral,mass,mul_sum,weighted]
  rw [sum_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have mem := ((levels f).mem (f x)).mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have term (z : Rat) : z * (if fiber f z x then w x else 0) =
      if f x = z then f x * w x else 0 := by
    by_cases h : f x = z <;> simp [fiber,h]
  simp only [term,sum_hit _ _ _ (levels f).distinct,mem,ite_true]

theorem linear (w f g : Column n) (c d : Rat) :
    integral w (fun x => c * f x + d * g x) = c * integral w f + d * integral w g := by
  simp only [integral_exact,weighted,Rat.add_mul,Rat.mul_assoc,sum_add,mul_sum]

def core (gs : Family n) (a : Topology.Region n) : Topology.Region n :=
  fun x => decide (∀ y, atom gs x y → a y)

def hull (gs : Family n) (a : Topology.Region n) : Topology.Region n :=
  fun x => decide (∃ y, atom gs x y ∧ a y)

theorem core_eq (gs : Family n) (a : Topology.Region n) :
    interior (cuts gs) a = core gs a := by
  funext x
  simp only [interior_eq,inside,principal_eq,core]

theorem hull_eq (gs : Family n) (a : Topology.Region n) :
    closure (cuts gs) a = hull gs a := by
  funext x
  simp only [closure_eq,touches,principal_eq,hull]

theorem atom_eq (gs : Family n) (x y : Fin n) (xy : atom gs x y) :
    atom gs x = atom gs y := by
  funext z
  rw [Bool.eq_iff_iff,atom_iff,atom_iff]
  have h := (atom_iff _ _ _).mp xy
  exact ⟨fun a g hg => (h g hg).symm.trans (a g hg),fun a g hg => (h g hg).trans (a g hg)⟩

theorem inner_max (gs : Family n) (w : Column n) (hw : ∀ x, 0 ≤ w x)
    (a : Topology.Region n) :
    Event gs (core gs a) ∧ (∀ x, core gs a x → a x) ∧
    ∀ b, Event gs b → (∀ x, b x → a x) → mass w b ≤ mass w (core gs a) := by
  constructor
  · apply (event_iff _ _).mpr
    intro x y xy
    simp only [core,atom_eq gs x y xy]
  · constructor
    · exact fun x hx => of_decide_eq_true hx x ((atom_iff _ _ _).mpr (by simp))
    · intro b hb h
      exact monotone w hw _ _ fun x hx => decide_eq_true fun y xy =>
        h y (((event_iff _ _).mp hb x y xy).symm.trans hx)

theorem outer_min (gs : Family n) (w : Column n) (hw : ∀ x, 0 ≤ w x)
    (a : Topology.Region n) :
    Event gs (hull gs a) ∧ (∀ x, a x → hull gs a x) ∧
    ∀ b, Event gs b → (∀ x, a x → b x) → mass w (hull gs a) ≤ mass w b := by
  constructor
  · apply (event_iff _ _).mpr
    intro x y xy
    simp only [hull,atom_eq gs x y xy]
  · constructor
    · exact fun x hx => decide_eq_true ⟨x,(atom_iff _ _ _).mpr (by simp),hx⟩
    · intro b hb h
      apply monotone w hw
      intro x hx
      obtain ⟨y,xy,ay⟩ := of_decide_eq_true hx
      exact ((event_iff _ _).mp hb x y xy).trans (h y ay)

abbrev Terms := List (Option Rat)

def column (n : Nat) (xs : Terms) : Option (Column n) := do
  let ys ← xs.mapM id
  if h : ys.length = n then some (fun i => ys.get (i.cast h.symm)) else none

inductive Query (n : Nat) where
  | event (a : Topology.Region n)
  | mass (a : Topology.Region n)
  | inner (a : Topology.Region n)
  | outer (a : Topology.Region n)
  | atom (x : Fin n)
  | measurable (xs : Terms)
  | integrate (xs : Terms)

def Query.read (gs : Family n) (w : Column n) : Query n → Option Rat
  | .event a => some (indicator (Event gs a))
  | .mass a => if Event gs a then some (Measure.mass w a) else none
  | .inner a => some (Measure.mass w (interior (cuts gs) a))
  | .outer a => some (Measure.mass w (closure (cuts gs) a))
  | .atom x => some (Measure.mass w (neighborhood (cuts gs) x))
  | .measurable xs => (column n xs).map fun f => indicator (Measurable gs f)
  | .integrate xs => (column n xs).bind fun f =>
    if Measurable gs f then some (integral w f) else none

def Query.eval (gs : Family n) (w : Column n) : Query n → Option Rat
  | .event a => some (indicator (ConstantOnAtoms gs a))
  | .mass a => if ConstantOnAtoms gs a then some (Measure.mass w a) else none
  | .inner a => some (Measure.mass w (core gs a))
  | .outer a => some (Measure.mass w (hull gs a))
  | .atom x => some (Measure.mass w (Measure.atom gs x))
  | .measurable xs => (column n xs).map fun f => indicator (ConstantOnAtoms gs f)
  | .integrate xs => (column n xs).bind fun f =>
    if ConstantOnAtoms gs f then some (weighted w f) else none

theorem Query.correct (gs : Family n) (w : Column n) (q : Query n) :
    q.read gs w = q.eval gs w := by
  cases q <;> simp only [read,eval,indicator,event_iff,core_eq,hull_eq,neighborhood_eq,
    principal_eq,measurable_iff,integral_exact]

def answers (n : Nat) (ws : Terms) (qs : List (Query n)) (query : Column n → Query n → Option Rat) :=
  match column n ws with
  | none => []
  | some w => if ∀ x, 0 ≤ w x then qs.map (query w) else []

def reading (n : Nat) (gs : Family n) (ws : Terms) (qs : List (Query n)) :=
  answers n ws qs (Query.read gs)

def solve (n : Nat) (gs : Family n) (ws : Terms) (qs : List (Query n)) :=
  answers n ws qs (Query.eval gs)

theorem exact (n : Nat) (gs : Family n) (ws : Terms) (qs : List (Query n)) :
    reading n gs ws qs = solve n gs ws qs := by
  rw [reading,solve,show Query.read gs = Query.eval gs from funext fun w => funext (Query.correct gs w)]

end Problema.Measure

namespace Problema.Standard.Measures

structure Input where
  n : Nat
  generators : Topology.Family n
  weights : Measure.Terms
  queries : List (Measure.Query n)
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (Measure.reading i.n i.generators i.weights i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Measure.solve i.n i.generators i.weights i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Measure.exact i.n i.generators i.weights i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Measures
