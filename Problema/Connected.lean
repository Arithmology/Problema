import Problema.Standard
import Problema.Topology
import Problema.Counting

namespace Problema.Connected
open Topology

variable {n : Nat}

/-- A relative open is the trace of an ambient open on the selected points. -/
def Relative (gs : Family n) (a u : Topology.Region n) :=
  ∃ v ∈ opens gs, ∀ x, a x → v x = u x

def Clopen (gs : Family n) (a u : Topology.Region n) :=
  (∀ x, u x → a x) ∧ Relative gs a u ∧ Relative gs a (fun x => !u x)

instance (gs : Family n) (a u : Topology.Region n) : Decidable (Clopen gs a u) := by
  unfold Clopen Relative
  infer_instance

/-- The direct reading inspects all subsets and all opens. -/
def clopens (gs : Family n) (a : Topology.Region n) : Family n :=
  let all := Sets.Codec.vector Sets.Codec.bit (Sets.layout []) n
  (all.domain.values.map Prod.fst).filter fun u => decide (Clopen gs a u)

theorem mem_clopens (gs : Family n) (a u : Topology.Region n) :
    u ∈ clopens gs a ↔ Clopen gs a u := by
  let all := Sets.Codec.vector Sets.Codec.bit (Sets.layout []) n
  have h : u ∈ all.domain.values.map Prod.fst :=
    List.mem_map.mpr ⟨(u,()), (all.domain.mem _).mpr trivial, rfl⟩
  rw [clopens,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right h

/-- No clopen separates two points. This includes the empty space. -/
def IsConnected (gs : Family n) (a : Topology.Region n) :=
  ∀ x y, a x → a y → ∀ u ∈ clopens gs a, u x = u y

def same (gs : Family n) (a : Topology.Region n) (x y : Fin n) :=
  a x && a y && (clopens gs a).all fun u => u x == u y

/-- Comparability in the specialization preorder restricted to the subspace.
    Self-loops include singleton components in positive walk closure. -/
def edge (gs : Family n) (a : Topology.Region n) (x y : Fin n) :=
  a x && a y && (principal gs x y || principal gs y x)

/-- One bit per point. Rows remain packed throughout walk closure. -/
private def pack (u : Topology.Region n) (xs : List (Fin n)) :=
  xs.foldr (fun i r => if u i then r ||| 2 ^ i.val else r) (0 : Nat)

private theorem unpack (u : Topology.Region n) (xs : List (Fin n)) (j : Fin n) :
    (pack u xs).testBit j.val ↔ j ∈ xs ∧ u j := by
  induction xs with
  | nil => simp [pack]
  | cons i xs ih =>
    change (if u i then pack u xs ||| 2 ^ i.val else pack u xs).testBit j.val ↔ _
    by_cases h : u i
    · simp [h,Nat.testBit_two_pow,ih,Fin.val_inj]
      grind
    · simp [h,ih]
      grind

private def cone (gs : Family n) (a : Topology.Region n) (x : Fin n) :=
  gs.foldr (fun g r => if g x then r &&& pack g (List.finRange n) else r)
    (pack a (List.finRange n))

private theorem cone_iff (gs : Family n) (a : Topology.Region n) (x y : Fin n) :
    (cone gs a x).testBit y.val ↔ a y ∧ principal gs x y := by
  induction gs with
  | nil => simp [cone,unpack,principal]
  | cons g gs ih =>
    change (if g x then cone gs a x &&& pack g (List.finRange n) else cone gs a x).testBit y.val ↔ _
    have eq : principal (g :: gs) x y ↔ (g x → g y) ∧ principal gs x y := by
      simp [principal_iff]
    by_cases h : g x <;> simp [h,ih,unpack,eq] <;> grind

private def neighbors (gs : Family n) (a : Topology.Region n) (x : Fin n) :=
  if a x then cone gs a x ||| cone (gs.map fun g y => !g y) a x else 0

private theorem neighbors_eq (gs : Family n) (a : Topology.Region n) (x y : Fin n) :
    (neighbors gs a x).testBit y.val = edge gs a x y := by
  rw [Bool.eq_iff_iff]
  by_cases h : a x
  · simp [neighbors,h,cone_iff,edge,principal_iff]
    grind
  · simp [neighbors,h,edge]

private def through (k : Fin n) (r : Fin n → Nat) (i : Fin n) :=
  if (r i).testBit k.val then r i ||| r k else r i

private theorem rows_eq (gs : Family n) (a : Topology.Region n) (ks : List (Fin n)) (i j : Fin n) :
    (ks.foldr through (neighbors gs a) i).testBit j.val = ks.foldr Graph.pivot (edge gs a) i j := by
  induction ks generalizing i j with
  | nil => exact neighbors_eq _ _ _ _
  | cons k ks ih =>
    rw [List.foldr_cons,List.foldr_cons,Bool.eq_iff_iff,Graph.pivot_iff]
    rw [← ih i j, ← ih i k, ← ih k j]
    unfold through
    split <;> grind

def component (gs : Family n) (a : Topology.Region n) (i j : Fin n) :=
  ((List.finRange n).foldr through (neighbors gs a) i).testBit j.val

variable (gs : Family n) (a : Topology.Region n)

theorem relative_iff (u : Topology.Region n) :
    Relative gs a u ↔ ∀ x y, a x → a y → principal gs x y → u x → u y := by
  constructor
  · rintro ⟨v,hv,eq⟩ x y hx hy xy
    rw [← eq x hx, ← eq y hy]
    exact fun h => (upper_iff _ _).mp ((mem_opens _ _).mp hv) x h y xy
  · intro h
    let v : Topology.Region n := fun y => decide (∃ x, a x ∧ u x ∧ principal gs x y)
    refine ⟨v,(mem_opens _ _).mpr ((upper_iff _ _).mpr ?_),?_⟩
    · intro y hy z yz
      obtain ⟨x,hx,ux,xy⟩ := of_decide_eq_true hy
      exact decide_eq_true ⟨x,hx,ux,transitive gs x y z xy yz⟩
    · intro y hy
      rw [Bool.eq_iff_iff]
      unfold v
      rw [decide_eq_true_eq]
      exact ⟨fun ⟨x,hx,ux,xy⟩ => h x y hx hy xy ux, fun uy => ⟨y,hy,uy,reflexive gs y⟩⟩

theorem clopen_iff (u : Topology.Region n) :
    Clopen gs a u ↔ (∀ x, u x → a x) ∧ ∀ x y, edge gs a x y → u x = u y := by
  rw [Clopen,relative_iff,relative_iff]
  apply and_congr_right
  intro _
  simp only [edge,Bool.and_eq_true,Bool.or_eq_true]
  constructor
  · rintro ⟨op,co⟩
    have eq (x y : Fin n) (hx : a x) (hy : a y) (xy : principal gs x y) : u x = u y := by
      have f := op x y hx hy xy
      have g := co x y hx hy xy
      cases ux : u x <;> cases uy : u y <;> simp_all
    rintro x y ⟨⟨hx,hy⟩,xy | yx⟩
    · exact eq x y hx hy xy
    · exact (eq y x hy hx yx).symm
  · intro h
    constructor <;> intro x y hx hy xy <;> rw [h x y ⟨⟨hx,hy⟩,.inl xy⟩] <;> exact id

theorem component_iff (x y : Fin n) :
    component gs a x y ↔ Graph.Walk (edge gs a) x y := by
  rw [component,rows_eq]
  exact Graph.paths_iff _ _ _

theorem member (x : Fin n) (hx : a x) : component gs a x x :=
  (component_iff _ _ _ _).mpr (.edge (by simp [edge,hx,reflexive]))

theorem endpoints {x y : Fin n} (h : component gs a x y) : a x ∧ a y := by
  have w := (component_iff _ _ _ _).mp h
  clear h
  induction w with
  | edge e => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1)
  | join _ _ l r => exact ⟨l.1,r.2⟩

theorem reverse {x y : Fin n} (h : component gs a x y) : component gs a y x := by
  rw [component_iff] at h ⊢
  induction h with
  | edge e =>
    apply Graph.Walk.edge
    simp only [edge,Bool.and_eq_true,Bool.or_eq_true] at *
    exact ⟨e.1.symm,e.2.symm⟩
  | join _ _ l r => exact .join r l

theorem join {x y z : Fin n} (p : component gs a x y) (q : component gs a y z) :
    component gs a x z :=
  (component_iff _ _ _ _).mpr (.join ((component_iff _ _ _ _).mp p)
    ((component_iff _ _ _ _).mp q))

theorem component_clopen (x : Fin n) : Clopen gs a (component gs a x) := by
  refine (clopen_iff _ _ _).mpr ⟨fun _ h => (endpoints _ _ h).2,?_⟩
  intro y z yz
  have h := (component_iff _ _ _ _).mpr (.edge yz)
  exact Bool.eq_iff_iff.mpr ⟨fun p => join _ _ p h,fun p => join _ _ p (reverse _ _ h)⟩

theorem clopen_constant {u : Topology.Region n} (hu : Clopen gs a u)
    {x y : Fin n} (p : component gs a x y) : u x = u y := by
  rw [component_iff] at p
  induction p with
  | edge e => exact ((clopen_iff _ _ _).mp hu).2 _ _ e
  | join _ _ l r => exact l.trans r

/-- In a finite space the intersection of all clopens through a point is
    exactly its component in the undirected comparability graph. -/
theorem same_eq : same gs a = component gs a := by
  funext x y
  rw [Bool.eq_iff_iff]
  simp only [same,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,mem_clopens]
  constructor
  · rintro ⟨⟨hx,_⟩,h⟩
    rw [← h _ (component_clopen gs a x)]
    exact member _ _ x hx
  · exact fun p => ⟨endpoints _ _ p,fun _ hu => clopen_constant _ _ hu p⟩

theorem connected_iff :
    IsConnected gs a ↔ ∀ x y, a x → a y → Graph.Walk (edge gs a) x y := by
  simp only [IsConnected,← component_iff,← same_eq,same,Bool.and_eq_true,
    List.all_eq_true,beq_iff_eq]
  exact ⟨fun h x y hx hy => ⟨⟨hx,hy⟩,h x y hx hy⟩, fun h x y hx hy => (h x y hx hy).2⟩

theorem component_connected (x : Fin n) : IsConnected gs (component gs a x) := by
  intro y z hy hz u hu
  have c := (clopen_iff _ _ _).mp ((mem_clopens _ _ _).mp hu)
  have hc := (clopen_iff _ _ _).mp (component_clopen gs a x)
  have cu : Clopen gs a u := by
    refine (clopen_iff _ _ _).mpr ⟨fun i hi => hc.1 i (c.1 i hi),?_⟩
    intro i j ij
    have eq := hc.2 i j ij
    by_cases h : component gs a x i
    · exact c.2 i j (Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨h,eq ▸ h⟩,(Bool.and_eq_true_iff.mp ij).2⟩)
    · apply Bool.eq_iff_iff.mpr
      exact ⟨fun t => False.elim (h (c.1 i t)),fun t => False.elim (h (eq.symm ▸ c.1 j t))⟩
  exact clopen_constant _ _ cu (join _ _ (reverse _ _ hy) hz)

theorem component_maximal (s : Topology.Region n) (sub : ∀ i, s i → a i)
    (connected : IsConnected gs s) (x : Fin n) (hx : s x) :
    ∀ y, s y → component gs a x y := by
  intro y hy
  rw [component_iff]
  have p := (connected_iff _ _).mp connected x y hx hy
  clear hx hy
  induction p with
  | edge e =>
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
    exact .edge (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨sub _ i,sub _ j⟩,k⟩)
  | join _ _ l r => exact .join l r

/-- List one point per component, always the least index. -/
def representatives (s : Topology.Region n) (r : Sets.Grid n n) :=
  (List.finRange n).filter fun x => s x &&
    (List.finRange n).all fun y => decide (x ≤ y) || !(r x y)

theorem representative_iff (r : Sets.Grid n n) (x : Fin n) :
    x ∈ representatives a r ↔ a x ∧ ∀ y, r x y → x ≤ y := by
  simp [representatives]
  grind

theorem representative_exists (x : Fin n) (hx : a x) :
    ∃ i ∈ representatives a (component gs a), component gs a x i := by
  let xs := (List.finRange n).filter (component gs a x)
  have mem (y : Fin n) : y ∈ xs ↔ component gs a x y := by simp [xs]
  have ne := List.ne_nil_of_mem ((mem x).mpr (member _ _ _ hx))
  have p := (mem _).mp (List.min_mem ne)
  refine ⟨_,(representative_iff _ _ _).mpr ⟨(endpoints _ _ p).2,?_⟩,p⟩
  exact fun y q => List.min_le_of_mem ((mem y).mpr (join _ _ p q))

theorem representative_unique {i j : Fin n}
    (hi : i ∈ representatives a (component gs a))
    (hj : j ∈ representatives a (component gs a)) (p : component gs a i j) : i = j :=
  Fin.le_antisymm ((representative_iff _ _ _).mp hi |>.2 j p)
    ((representative_iff _ _ _).mp hj |>.2 i (reverse _ _ p))

private def Subsets (xs : List (Fin n)) (u : Topology.Region n) := ∀ i, u i → i ∈ xs

private theorem powerset (xs : List (Fin n)) (d : xs.Nodup) :
    Counting.Size (Subsets xs) (2 ^ xs.length) := by
  induction xs with
  | nil =>
    apply Counting.single (fun _ => false)
    intro u
    simp [Subsets,funext_iff]
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp d
    have bits : Counting.Size (fun _ : Bool => True) 2 :=
      ⟨[false,true],by simp,by intro b; cases b <;> simp,rfl⟩
    rw [List.length_cons,Nat.pow_succ]
    apply ((ih nd).product bits).via
      (fun p i => if i = x then p.2 else p.1 i)
      (fun u => (fun i => if i = x then false else u i, u x))
    · rintro ⟨u,b⟩ ⟨h,_⟩
      have off : u x = false := Bool.eq_false_iff.mpr fun t => fresh (h x t)
      apply Prod.ext
      · funext i
        by_cases e : i = x <;> simp [e,off]
      · simp
    · rintro ⟨u,b⟩ ⟨h,_⟩ i
      by_cases e : i = x
      · simp [e]
      · simpa [e] using h i
    · intro u hu
      refine ⟨⟨?_,trivial⟩,?_⟩
      · intro i
        by_cases e : i = x
        · simp [e]
        · simpa [e] using hu i
      · funext i
        by_cases e : i = x <;> simp [e]

/-- Every clopen is a union of components, with one independent Boolean
    choice for each representative. -/
theorem clopen_size :
    Counting.Size (Clopen gs a) (2 ^ (representatives a (component gs a)).length) := by
  let rs := representatives a (component gs a)
  have nd : rs.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  let unionOf : Topology.Region n → Topology.Region n :=
    fun u x => decide (∃ i, u i ∧ component gs a x i)
  let restrict : Topology.Region n → Topology.Region n :=
    fun u x => u x && decide (x ∈ rs)
  apply (powerset rs nd).via unionOf restrict
  · intro u h
    funext x
    rw [Bool.eq_iff_iff]
    simp only [restrict,unionOf,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨i,hi,p⟩,hx⟩
      rw [representative_unique _ _ hx (h _ hi) p]
      exact hi
    · intro t
      have hx := h x t
      exact ⟨⟨x,t,member _ _ x ((representative_iff _ _ _).mp hx).1⟩,hx⟩
  · intro u _
    apply (clopen_iff _ _ _).mpr
    simp only [unionOf,decide_eq_true_eq]
    constructor
    · exact fun _ ⟨_,_,p⟩ => (endpoints _ _ p).1
    · intro x y xy
      have p := (component_iff _ _ _ _).mpr (.edge xy)
      rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
      exact ⟨fun ⟨i,t,q⟩ => ⟨i,t,join _ _ (reverse _ _ p) q⟩,
        fun ⟨i,t,q⟩ => ⟨i,t,join _ _ p q⟩⟩
  · intro u hu
    refine ⟨fun x hx => of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2,?_⟩
    funext x
    rw [Bool.eq_iff_iff]
    simp only [unionOf,restrict,decide_eq_true_eq,Bool.and_eq_true]
    constructor
    · rintro ⟨i,⟨hi,_⟩,p⟩
      exact (clopen_constant _ _ hu p).trans hi
    · intro t
      obtain ⟨i,hi,p⟩ := representative_exists gs a x (hu.1 x t)
      exact ⟨i,⟨(clopen_constant _ _ hu p).symm.trans t,hi⟩,p⟩

theorem clopen_count :
    (clopens gs a).length = 2 ^ (representatives a (component gs a)).length := by
  obtain ⟨xs,d,mem,len⟩ := clopen_size gs a
  let all := Sets.Codec.vector Sets.Codec.bit (Sets.layout []) n
  have nd : (all.domain.values.map Prod.fst).Nodup :=
    List.Pairwise.map _ (fun _ _ h e => h (Prod.ext e (Subsingleton.elim (α := Unit) _ _))) all.domain.distinct
  rw [← len]
  exact ((List.perm_ext_iff_of_nodup (nd.sublist List.filter_sublist) d).mpr
    (fun u => (mem_clopens gs a u).trans (mem u).symm)).length_eq

inductive Query (n : Nat) where
  | connected
  | clopen (u : Topology.Region n)
  | same (x y : Fin n)
  | component (x : Fin n)
  | representatives
  | sizes
  | count
  | clopencount

instance : Decidable (IsConnected gs a) := by
  unfold IsConnected
  infer_instance

def Query.read : Query n → List (Option Rat)
  | .connected => [some (indicator (IsConnected gs a))]
  | .clopen u => [some (indicator (Clopen gs a u))]
  | .same x y => [some (indicator (Connected.same gs a x y))]
  | .component x => members (Connected.same gs a x)
  | .representatives =>
    (Connected.representatives a (Connected.same gs a)).map fun i => some i.val
  | .sizes =>
    (Connected.representatives a (Connected.same gs a)).map fun i => some (size (Connected.same gs a i))
  | .count => [some (Connected.representatives a (Connected.same gs a)).length]
  | .clopencount => [some (clopens gs a).length]

private def allPairs (r : Sets.Grid n n) :=
  (List.finRange n).all fun x => (List.finRange n).all (r x)

private theorem allPairs_iff (r : Sets.Grid n n) :
    allPairs r ↔ ∀ x y, r x y := by simp [allPairs]

def Query.eval : Query n → List (Option Rat)
  | .connected => [some (indicator (allPairs fun x y =>
      decide (a x → a y → Connected.component gs a x y)))]
  | .clopen u => [some (indicator ((∀ x, u x → a x) ∧ allPairs fun x y =>
      decide ((neighbors gs a x).testBit y.val → u x = u y)))]
  | .same x y => [some (indicator (Connected.component gs a x y))]
  | .component x => members (Connected.component gs a x)
  | .representatives =>
    (Connected.representatives a (Connected.component gs a)).map fun i => some i.val
  | .sizes =>
    (Connected.representatives a (Connected.component gs a)).map fun i =>
      some (size (Connected.component gs a i))
  | .count => [some (Connected.representatives a (Connected.component gs a)).length]
  | .clopencount => [some ((2 ^ (Connected.representatives a (Connected.component gs a)).length : Nat) : Rat)]

theorem Query.exact (q : Query n) : q.read gs a = q.eval gs a := by
  cases q <;> simp only [read,eval,indicator,same_eq,clopen_count,clopen_iff,connected_iff,
    ← component_iff,allPairs_iff,decide_eq_true_eq,neighbors_eq]

def reading (n : Nat) (gs : Family n) (s : Option (Topology.Region n)) (qs : List (Query n)) :=
  s.toList.flatMap fun a => qs.flatMap (Query.read gs a)

def solve (n : Nat) (gs : Family n) (s : Option (Topology.Region n)) (qs : List (Query n)) :=
  s.toList.flatMap fun a => qs.flatMap (Query.eval gs a)

theorem exact (n : Nat) (gs : Family n) (s : Option (Topology.Region n)) (qs : List (Query n)) :
    reading n gs s qs = solve n gs s qs := by
  simp only [reading,solve,show Query.read gs = Query.eval gs from
    funext fun a => funext (Query.exact gs a)]

end Problema.Connected

namespace Problema.Standard.Connectivity

structure Input where
  n : Nat
  generators : Topology.Family n
  subspace : Option (Topology.Region n)
  queries : List (Connected.Query n)
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (Connected.reading i.n i.generators i.subspace i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Connected.solve i.n i.generators i.subspace i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound
    (Connected.exact i.n i.generators i.subspace i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Connectivity
