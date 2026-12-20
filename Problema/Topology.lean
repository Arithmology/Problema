import Problema.Standard

namespace Problema.Topology

abbrev Region (n : Nat) := Fin n → Bool
abbrev Family (n : Nat) := List (Region n)
variable {n m : Nat}

/-- All finite intersections, including the empty intersection. -/
def meets : Family n → Family n
  | [] => [fun _ => true]
  | g :: gs =>
    let us := meets gs
    us ++ us.map (fun u x => g x && u x)

/-- Every point has a basic open set contained in the given set. -/
def IsOpen (gs : Family n) (u : Region n) : Prop :=
  ∀ x, u x → ∃ v ∈ meets gs, v x ∧ ∀ y, v y → u y

instance (gs : Family n) (u : Region n) : Decidable (IsOpen gs u) := by
  unfold IsOpen
  infer_instance

/-- An independent reading can range over every open set. The solver
    never constructs this list or the list of finite intersections. -/
private def enumerate (t : Region n → Prop) [DecidablePred t] : Family n :=
  let all := Sets.Codec.vector Sets.Codec.bit (Sets.layout []) n
  (all.domain.values.map Prod.fst).filter fun u => decide (t u)

private theorem mem_enumerate (t : Region n → Prop) [DecidablePred t] (u : Region n) :
    u ∈ enumerate t ↔ t u := by
  let all := Sets.Codec.vector Sets.Codec.bit (Sets.layout []) n
  have h : u ∈ all.domain.values.map Prod.fst :=
    List.mem_map.mpr ⟨(u,()), (all.domain.mem _).mpr trivial, rfl⟩
  rw [enumerate,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right h

def opens (gs : Family n) := enumerate (IsOpen gs)

theorem mem_opens (gs : Family n) (u : Region n) : u ∈ opens gs ↔ IsOpen gs u :=
  mem_enumerate _ _

/-- The specialization preorder. The principal neighborhood of x is
    the intersection of just the subbasic opens that contain x. -/
def principal (gs : Family n) (x : Fin n) : Region n :=
  fun y => gs.all fun g => decide (g x = true → g y = true)

theorem principal_iff (gs : Family n) (x y : Fin n) :
    principal gs x y ↔ ∀ g ∈ gs, g x → g y := by
  simp only [principal,List.all_eq_true,decide_eq_true_eq]

theorem reflexive (gs : Family n) (x : Fin n) : principal gs x x :=
  (principal_iff _ _ _).mpr fun _ _ h => h

theorem transitive (gs : Family n) (x y z : Fin n)
    (h : principal gs x y) (k : principal gs y z) : principal gs x z :=
  (principal_iff _ _ _).mpr fun g hg a =>
    (principal_iff _ _ _).mp k g hg ((principal_iff _ _ _).mp h g hg a)

theorem principal_mem (gs : Family n) (x : Fin n) : principal gs x ∈ meets gs := by
  induction gs with
  | nil => exact List.mem_singleton.mpr rfl
  | cons g gs ih =>
    rw [meets,List.mem_append]
    by_cases h : g x
    · right
      refine List.mem_map.mpr ⟨_,ih,?_⟩
      funext y
      simp [principal,h]
    · left
      rw [show principal (g :: gs) x = principal gs x by funext y; simp [principal,h]]
      exact ih

def Upper (gs : Family n) (u : Region n) : Prop :=
  ∀ x, u x → ∀ y, principal gs x y → u y

theorem upper_iff (gs : Family n) (u : Region n) :
    IsOpen gs u ↔ Upper gs u := by
  constructor
  · intro h x hx y hxy
    obtain ⟨v,hv,vx,sub⟩ := h x hx
    apply sub
    clear h sub hx u
    induction gs generalizing v with
    | nil =>
      simp only [meets,List.mem_singleton] at hv
      subst v
      rfl
    | cons g gs ih =>
      have rel := (principal_iff _ _ _).mp hxy
      have tail := (principal_iff gs x y).mpr fun t ht => rel t (List.mem_cons_of_mem _ ht)
      rcases List.mem_append.mp hv with hv | hv
      · exact ih tail v hv vx
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
        have ⟨a,b⟩ := Bool.and_eq_true_iff.mp vx
        exact Bool.and_eq_true_iff.mpr ⟨rel g (by simp) a, ih tail w hw b⟩
  · intro h x hx
    exact ⟨_,principal_mem gs x,reflexive gs x,h x hx⟩

theorem principal_open (gs : Family n) (x : Fin n) : IsOpen gs (principal gs x) :=
  (upper_iff _ _).mpr fun y h z => transitive gs x y z h

/-- Neighborhood refinement is the arbitrary union axiom in local form. -/
structure IsTopology (t : Region n → Prop) : Prop where
  whole : t (fun _ => true)
  inter : ∀ u v, t u → t v → t (fun x => u x && v x)
  cover : ∀ u, (∀ x, u x → ∃ v, t v ∧ v x ∧ ∀ y, v y → u y) → t u

theorem generated (gs : Family n) : IsTopology (IsOpen gs) := by
  constructor
  · exact (upper_iff _ _).mpr fun _ _ _ _ => rfl
  · intro u v hu hv
    refine (upper_iff _ _).mpr fun x hx y h => ?_
    have ⟨a,b⟩ := Bool.and_eq_true_iff.mp hx
    exact Bool.and_eq_true_iff.mpr ⟨(upper_iff _ _).mp hu x a y h,(upper_iff _ _).mp hv x b y h⟩
  · intro u h
    refine (upper_iff _ _).mpr fun x hx y hy => ?_
    obtain ⟨v,hv,vx,sub⟩ := h x hx
    exact sub y ((upper_iff _ _).mp hv x vx y hy)

theorem generator_open (gs : Family n) (g : Region n) (hg : g ∈ gs) : IsOpen gs g :=
  (upper_iff _ _).mpr fun _ hx _ h => (principal_iff _ _ _).mp h g hg hx

theorem least (gs : Family n) (t : Region n → Prop) (ht : IsTopology t)
    (contains : ∀ g ∈ gs, t g) (u : Region n) (hu : IsOpen gs u) : t u := by
  apply ht.cover
  intro x hx
  obtain ⟨v,hv,vx,sub⟩ := hu x hx
  refine ⟨v,?_,vx,sub⟩
  clear hu vx sub
  induction gs generalizing v with
  | nil =>
    simp only [meets,List.mem_singleton] at hv
    exact hv.symm ▸ ht.whole
  | cons g gs ih =>
    have tail := ih fun w hw => contains w (List.mem_cons_of_mem _ hw)
    rcases List.mem_append.mp hv with hv | hv
    · exact tail _ hv
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact ht.inter _ _ (contains _ (by simp)) (tail w hw)

/-- Every topology on a finite point set has a finite presentation. -/
theorem represented (t : Region n → Prop) (ht : IsTopology t) :
    ∃ gs : Family n, ∀ u, IsOpen gs u ↔ t u := by
  classical
  refine ⟨enumerate t,fun u => ⟨least _ t ht ?_ u,?_⟩⟩
  · exact fun g => (mem_enumerate t g).mp
  · exact fun h => generator_open _ u ((mem_enumerate t u).mpr h)

def neighborhood (gs : Family n) (x : Fin n) : Region n :=
  fun y => decide (∀ u ∈ opens gs, u x → u y)

theorem neighborhood_eq (gs : Family n) (x : Fin n) :
    neighborhood gs x = principal gs x := by
  funext y
  rw [Bool.eq_iff_iff,neighborhood,decide_eq_true_eq]
  simp only [mem_opens]
  exact ⟨fun h => h _ (principal_open _ _) (reflexive gs x),
    fun h _ hu hx => (upper_iff _ _).mp hu x hx y h⟩

def interior (gs : Family n) (a : Region n) : Region n :=
  fun x => decide (∃ u ∈ opens gs, u x ∧ ∀ y, u y → a y)

def closure (gs : Family n) (a : Region n) : Region n :=
  fun x => decide (∀ u ∈ opens gs, u x → ∃ y, u y ∧ a y)

def inside (gs : Family n) (a : Region n) : Region n :=
  fun x => decide (∀ y, principal gs x y → a y)

def touches (gs : Family n) (a : Region n) : Region n :=
  fun x => decide (∃ y, principal gs x y ∧ a y)

theorem interior_eq (gs : Family n) (a : Region n) :
    interior gs a = inside gs a := by
  funext x
  rw [Bool.eq_iff_iff,interior,inside,decide_eq_true_eq,decide_eq_true_eq]
  simp only [mem_opens]
  constructor
  · rintro ⟨u,hu,hx,sub⟩ y hy
    exact sub y ((upper_iff _ _).mp hu x hx y hy)
  · exact fun h => ⟨_,principal_open gs x,reflexive gs x,h⟩

theorem closure_eq (gs : Family n) (a : Region n) :
    closure gs a = touches gs a := by
  funext x
  rw [Bool.eq_iff_iff,closure,touches,decide_eq_true_eq,decide_eq_true_eq]
  simp only [mem_opens]
  constructor
  · exact fun h => h _ (principal_open gs x) (reflexive gs x)
  · rintro ⟨y,hy,ay⟩ u hu hx
    exact ⟨y,(upper_iff _ _).mp hu x hx y hy,ay⟩

/-- A basis consists of opens refining every open neighborhood. -/
def IsBasis (gs b : Family n) : Prop :=
  (∀ v ∈ b, IsOpen gs v) ∧
  ∀ u ∈ opens gs, ∀ x, u x → ∃ v ∈ b, v x ∧ ∀ y, v y → u y

def Covers (gs b : Family n) : Prop :=
  (∀ v ∈ b, Upper gs v) ∧
  ∀ x, ∃ v ∈ b, v x ∧ ∀ y, v y → principal gs x y

theorem basis_iff (gs b : Family n) : IsBasis gs b ↔ Covers gs b := by
  unfold IsBasis Covers
  simp only [mem_opens,upper_iff]
  apply and_congr_right
  intro _
  constructor
  · exact fun h x => h _ ((upper_iff _ _).mp (principal_open gs x)) x (reflexive gs x)
  · intro h u hu x hx
    obtain ⟨v,hv,vx,sub⟩ := h x
    exact ⟨v,hv,vx,fun y hy => hu x hx y (sub y hy)⟩

theorem principal_basis (gs : Family n) :
    IsBasis gs ((List.finRange n).map (principal gs)) := by
  apply (basis_iff _ _).mpr
  constructor
  · intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact (upper_iff _ _).mp (principal_open _ _)
  · exact fun x => ⟨_,List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩,
      reflexive gs x,fun _ h => h⟩

def Continuous (gs : Family n) (hs : Family m) (f : Fin n → Fin m) :=
  ∀ u ∈ opens hs, IsOpen gs (fun x => u (f x))

def Monotone (gs : Family n) (hs : Family m) (f : Fin n → Fin m) :=
  ∀ x y, principal gs x y → principal hs (f x) (f y)

/-- Checking preimages of every open is equivalent to comparing
    specialization orders, including for indistinguishable points. -/
theorem continuous_iff (gs : Family n) (hs : Family m) (f : Fin n → Fin m) :
    Continuous gs hs f ↔ Monotone gs hs f := by
  unfold Continuous Monotone
  simp only [mem_opens]
  constructor
  · intro h x y xy
    exact (upper_iff _ _).mp (h _ (principal_open hs (f x))) x (reflexive _ _) y xy
  · intro h u hu
    exact (upper_iff _ _).mpr fun x hx y xy => (upper_iff _ _).mp hu (f x) hx (f y) (h x y xy)

def points (xs : List Nat) : Region n := fun i => decide (i.val ∈ xs)

/-- Sublevel sets require a threshold and a defined height at each point. -/
def below (t : Option Rat) (xs : List (Option Rat)) : Option (Region n) := do
  let c ← t
  let heights ← xs.mapM id
  if h : heights.length = n then
    some (fun i => decide (heights.get (i.cast h.symm) ≤ c))
  else none

inductive Selection (n : Nat) where
  | given (a : Option (Region n))
  | neighborhood (x : Fin n)
  | interior (a : Selection n)
  | closure (a : Selection n)
  | boundary (a : Selection n)

def Selection.read (gs : Family n) : Selection n → Option (Region n)
  | .given a => a
  | .neighborhood x => some (Topology.neighborhood gs x)
  | .interior a => (a.read gs).map (Topology.interior gs)
  | .closure a => (a.read gs).map (Topology.closure gs)
  | .boundary a => (a.read gs).map fun u x =>
    Topology.closure gs u x && !(Topology.interior gs u x)

def Selection.eval (gs : Family n) : Selection n → Option (Region n)
  | .given a => a
  | .neighborhood x => some (principal gs x)
  | .interior a => (a.eval gs).map (inside gs)
  | .closure a => (a.eval gs).map (touches gs)
  | .boundary a => (a.eval gs).map fun u x => touches gs u x && !(inside gs u x)

theorem Selection.exact (gs : Family n) (a : Selection n) : a.read gs = a.eval gs := by
  induction a with
  | given => rfl
  | neighborhood => simp only [read,eval,neighborhood_eq]
  | closure _ ih | interior _ ih | boundary _ ih =>
    simp only [read,eval,ih,funext (closure_eq gs),funext (interior_eq gs)]

inductive Query (n : Nat) where
  | members (a : Selection n)
  | size (a : Selection n)
  | isOpen (a : Selection n)
  | isClosed (a : Selection n)
  | basis (b : Family n)
  | continuous (m : Nat) (hs : Family m) (f : Fin n → Fin m)

instance (gs : Family n) (u : Region n) : Decidable (Upper gs u) := by
  unfold Upper
  infer_instance

instance (gs b : Family n) : Decidable (IsBasis gs b) := by
  unfold IsBasis
  infer_instance

instance (gs b : Family n) : Decidable (Covers gs b) := by
  unfold Covers
  infer_instance

instance (gs : Family n) (hs : Family m) (f : Fin n → Fin m) : Decidable (Continuous gs hs f) := by
  unfold Continuous
  infer_instance

instance (gs : Family n) (hs : Family m) (f : Fin n → Fin m) : Decidable (Monotone gs hs f) := by
  unfold Monotone
  infer_instance

def indicator (p : Prop) [Decidable p] : Rat := if p then 1 else 0

def members (a : Region n) : List (Option Rat) :=
  ((List.finRange n).filter a).map fun x => some x.val

def size (a : Region n) : Rat := ((List.finRange n).filter a).length

def Query.read (gs : Family n) : Query n → List (Option Rat)
  | .members a => (a.read gs).toList.flatMap Topology.members
  | .size a => [(a.read gs).map Topology.size]
  | .isOpen a => [(a.read gs).map fun u => indicator (IsOpen gs u)]
  | .isClosed a => [(a.read gs).map fun u => indicator (IsOpen gs (fun x => !(u x)))]
  | .basis b => [some (indicator (IsBasis gs b))]
  | .continuous _ hs f => [some (indicator (Continuous gs hs f))]

def Query.eval (gs : Family n) : Query n → List (Option Rat)
  | .members a => (a.eval gs).toList.flatMap Topology.members
  | .size a => [(a.eval gs).map Topology.size]
  | .isOpen a => [(a.eval gs).map fun u => indicator (Upper gs u)]
  | .isClosed a => [(a.eval gs).map fun u => indicator (Upper gs (fun x => !(u x)))]
  | .basis b => [some (indicator (Covers gs b))]
  | .continuous _ hs f => [some (indicator (Monotone gs hs f))]

theorem Query.exact (gs : Family n) (q : Query n) : q.read gs = q.eval gs := by
  cases q <;> simp only [read,eval,Selection.exact,indicator,continuous_iff,basis_iff,upper_iff]

def reading (n : Nat) (gs : Family n) (qs : List (Query n)) := qs.flatMap (Query.read gs)
def solve (n : Nat) (gs : Family n) (qs : List (Query n)) := qs.flatMap (Query.eval gs)

theorem exact (n : Nat) (gs : Family n) (qs : List (Query n)) :
    reading n gs qs = solve n gs qs := by
  rw [reading,solve,funext (Query.exact gs)]

end Problema.Topology

namespace Problema.Standard.Topologies

structure Input where
  n : Nat
  generators : Topology.Family n
  queries : List (Topology.Query n)
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (Topology.reading i.n i.generators i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Topology.solve i.n i.generators i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Topology.exact i.n i.generators i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Topologies
