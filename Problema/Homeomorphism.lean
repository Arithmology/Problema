import Problema.Standard
import Problema.Topology

namespace Problema.Homeomorphism

open Topology
variable {n m : Nat}

/-- The reference requires a continuous map and a continuous two-sided inverse.
    Continuity quantifies over all opens of the generated topologies. -/
def IsHomeomorphism (gs : Family n) (hs : Family m) (f : Fin n → Fin m) : Prop :=
  Continuous gs hs f ∧ ∃ g, Function.LeftInverse g f ∧ Function.RightInverse g f ∧ Continuous hs gs g

def Preserves (gs : Family n) (hs : Family m) (f : Fin n → Fin m) : Prop :=
  ∀ x y, principal gs x y = principal hs (f x) (f y)

instance (gs : Family n) (hs : Family m) (f : Fin n → Fin m) : Decidable (Preserves gs hs f) := by
  unfold Preserves
  infer_instance

theorem perm_iff (f : Fin n → Fin m) :
    (List.ofFn f).Perm (List.finRange m) ↔ Function.Injective f ∧ Function.Surjective f := by
  have nodup : (List.ofFn f).Nodup ↔ Function.Injective f := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    constructor
    · intro h i j e
      exact Fin.ext (h i.val j.val (by simp) (by simp) (by simpa using e))
    · intro h i j hi hj e
      rw [List.getElem_ofFn, List.getElem_ofFn] at e
      exact congrArg Fin.val (h e)
  constructor
  · intro h
    exact ⟨nodup.mp (h.symm.nodup (List.nodup_finRange _)),
      fun y => List.mem_ofFn.mp (h.mem_iff.mpr (List.mem_finRange y))⟩
  · rintro ⟨hi,hs⟩
    exact (List.perm_ext_iff_of_nodup (nodup.mpr hi) (List.nodup_finRange _)).mpr fun y =>
      ⟨fun _ => List.mem_finRange y, fun _ => List.mem_ofFn.mpr (hs y)⟩

/-- A bijection must preserve AND reflect specialization. -/
theorem homeomorphism_iff (gs : Family n) (hs : Family m) (f : Fin n → Fin m) :
    IsHomeomorphism gs hs f ↔ (List.ofFn f).Perm (List.finRange m) ∧ Preserves gs hs f := by
  rw [perm_iff]
  constructor
  · rintro ⟨hf,g,left,right,hg⟩
    refine ⟨⟨left.injective, right.surjective⟩, fun x y => Bool.eq_iff_iff.mpr
      ⟨(continuous_iff _ _ _).mp hf x y, fun h => ?_⟩⟩
    simpa only [left x, left y] using (continuous_iff _ _ _).mp hg (f x) (f y) h
  · rintro ⟨⟨hi,hsurj⟩,hp⟩
    let g := fun y => Classical.choose (hsurj y)
    have right : Function.RightInverse g f := fun y => Classical.choose_spec (hsurj y)
    refine ⟨(continuous_iff _ _ _).mpr (fun x y => (Bool.eq_iff_iff.mp (hp x y)).mp),
      g,fun x => hi (right (f x)),right,(continuous_iff _ _ _).mpr ?_⟩
    intro x y h
    rwa [hp (g x) (g y),right x,right y]

/-- At each step choose just one unused target, including the empty bijection. -/
def bijections : (k : Nat) → List (Fin m) → List (Fin k → Fin m)
  | 0, ys => if ys.isEmpty then [Fin.elim0] else []
  | k+1, ys => ys.flatMap fun y =>
      (bijections k (ys.erase y)).map fun f => Fin.cases y f

theorem mem_bijections (f : Fin n → Fin m) (ys : List (Fin m)) :
    f ∈ bijections n ys ↔ (List.ofFn f).Perm ys := by
  induction n generalizing ys with
  | zero =>
    have e : f = Fin.elim0 := funext fun x => Fin.elim0 x
    cases ys <;> simp [bijections,e]
  | succ n ih =>
    rw [bijections,List.mem_flatMap,List.ofFn_succ]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      simp only [Fin.cases_zero,Fin.cases_succ]
      exact (List.Perm.cons y ((ih _ _).mp hg)).trans (List.perm_cons_erase hy).symm
    · intro h
      have hy : f 0 ∈ ys := h.mem_iff.mp (by simp)
      refine ⟨f 0,hy,List.mem_map.mpr ⟨fun i => f i.succ,
        (ih _ _).mpr (h.trans (List.perm_cons_erase hy)).cons_inv,?_⟩⟩
      funext i
      cases i using Fin.cases <;> simp

def search (gs : Family n) (hs : Family m) : List (Fin n → Fin m) :=
  if n = m then (bijections n (List.finRange m)).filter fun f => decide (Preserves gs hs f)
  else []

theorem mem_search (gs : Family n) (hs : Family m) (f : Fin n → Fin m) :
    f ∈ search gs hs ↔ IsHomeomorphism gs hs f := by
  rw [search,homeomorphism_iff]
  split
  · simp only [List.mem_filter,mem_bijections,decide_eq_true_eq]
  · rename_i h
    exact ⟨by simp,fun ⟨p,_⟩ => False.elim (h (by simpa using p.length_eq))⟩

/-- The multiset of sizes of minimal open neighborhoods. Frequency at one
    counts isolated points. -/
def profile (u : Fin n → Topology.Region n) : List Rat :=
  (List.finRange n).map fun x => size (u x)

theorem profile_invariant (gs : Family n) (hs : Family m) (f : Fin n → Fin m)
    (h : IsHomeomorphism gs hs f) :
    (profile (neighborhood gs)).Perm (profile (neighborhood hs)) := by
  obtain ⟨p,hp⟩ := (homeomorphism_iff _ _ _).mp h
  have pm : ((List.finRange n).map f).Perm (List.finRange m) := by
    rw [List.finRange,List.map_ofFn]
    exact p
  have e (x : Fin n) : size (principal gs x) = size (principal hs (f x)) := by
    have e' : principal hs (f x) ∘ f = principal gs x := funext fun y => (hp x y).symm
    have eq := (pm.filter (principal hs (f x))).length_eq
    rw [List.filter_map,e',List.length_map] at eq
    exact congrArg Nat.cast eq
  simp only [profile,neighborhood_eq,e]
  simpa only [List.map_map,Function.comp_def] using pm.map (fun x => size (principal hs x))

def Kolmogorov (u : Fin n → Topology.Region n) : Prop :=
  ∀ x y, u x y → u y x → x = y

instance (u : Fin n → Topology.Region n) : Decidable (Kolmogorov u) := by
  unfold Kolmogorov
  infer_instance

theorem kolmogorov_invariant (gs : Family n) (hs : Family m) (f : Fin n → Fin m)
    (h : IsHomeomorphism gs hs f) :
    Kolmogorov (neighborhood gs) ↔ Kolmogorov (neighborhood hs) := by
  obtain ⟨p,hp⟩ := (homeomorphism_iff _ _ _).mp h
  obtain ⟨inj,surj⟩ := (perm_iff _).mp p
  rw [funext (neighborhood_eq gs),funext (neighborhood_eq hs)]
  constructor
  · intro h x y
    obtain ⟨i,rfl⟩ := surj x
    obtain ⟨j,rfl⟩ := surj y
    rw [← hp,← hp]
    exact fun a b => congrArg f (h i j a b)
  · intro h x y
    rw [hp,hp]
    exact fun a b => inj (h _ _ a b)

theorem search_iff (gs : Family n) (hs : Family m) :
    (search gs hs).isEmpty = false ↔ ∃ f, IsHomeomorphism gs hs f := by
  rw [List.isEmpty_eq_false_iff,← List.length_pos_iff,List.length_pos_iff_exists_mem]
  simp only [mem_search]

theorem images_iff (gs : Family n) (hs : Family m) (x : Fin n) (y : Fin m) :
    y ∈ (search gs hs).map (fun f => f x) ↔ ∃ f, IsHomeomorphism gs hs f ∧ f x = y := by
  simp only [List.mem_map,mem_search]

inductive Query (n : Nat) where
  | homeomorphic (m : Nat) (hs : Option (Family m))
  | images (m : Nat) (hs : Option (Family m)) (x : Fin n)
  | check (m : Nat) (hs : Option (Family m)) (f : Fin n → Fin m)
  | kolmogorov
  | profile
  | frequency (s : Option Rat)

open Classical in
noncomputable def Query.read (gs : Family n) : Query n → List (Option Rat)
  | .homeomorphic _ t => [t.map fun hs => indicator (∃ f, IsHomeomorphism gs hs f)]
  | .images _ t x => t.toList.flatMap fun hs =>
      members fun y => decide (∃ f, IsHomeomorphism gs hs f ∧ f x = y)
  | .check _ t f => [t.map fun hs => indicator (IsHomeomorphism gs hs f)]
  | .kolmogorov => [some (indicator (Kolmogorov (neighborhood gs)))]
  | .profile => (Homeomorphism.profile (neighborhood gs)).map some
  | .frequency s => [s.map fun q => (Homeomorphism.profile (neighborhood gs)).count q]

def Query.eval (gs : Family n) : Query n → List (Option Rat)
  | .homeomorphic _ t => [t.map fun hs => indicator ((search gs hs).isEmpty = false)]
  | .images _ t x => t.toList.flatMap fun hs =>
      members fun y => decide (y ∈ (search gs hs).map (fun f => f x))
  | .check _ t f => [t.map fun hs =>
      indicator ((List.ofFn f).Perm (List.finRange _) ∧ Preserves gs hs f)]
  | .kolmogorov => [some (indicator (Kolmogorov (principal gs)))]
  | .profile => (Homeomorphism.profile (principal gs)).map some
  | .frequency s => [s.map fun q => (Homeomorphism.profile (principal gs)).count q]

theorem Query.exact (gs : Family n) (q : Query n) : q.read gs = q.eval gs := by
  classical
  cases q <;> simp only [read,eval,indicator,funext (neighborhood_eq gs),
    search_iff,images_iff,homeomorphism_iff]

noncomputable def reading (n : Nat) (s : Option (Family n)) (qs : List (Query n)) :=
  s.toList.flatMap fun gs => qs.flatMap (Query.read gs)

def solve (n : Nat) (s : Option (Family n)) (qs : List (Query n)) :=
  s.toList.flatMap fun gs => qs.flatMap (Query.eval gs)

theorem exact (n : Nat) (s : Option (Family n)) (qs : List (Query n)) :
    reading n s qs = solve n s qs := by
  simp only [reading,solve,show @Query.read n = @Query.eval n from
    funext fun gs => funext (Query.exact gs)]

end Problema.Homeomorphism

namespace Problema.Standard.Homeomorphisms

structure Input where
  n : Nat
  generators : Option (Topology.Family n)
  queries : List (Homeomorphism.Query n)
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Homeomorphism.reading i.n i.generators i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Homeomorphism.solve i.n i.generators i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Homeomorphism.exact i.n i.generators i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Homeomorphisms
