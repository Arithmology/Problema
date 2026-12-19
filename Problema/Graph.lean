import Problema.Coloring

namespace Problema.Graph
open Sets Coloring

variable {n t : Nat}

/-- A nonempty directed walk, with no bound on length. -/
inductive Walk (g : Grid n n) : Fin n → Fin n → Prop
  | edge {i j} : g i j = true → Walk g i j
  | join {i k j} : Walk g i k → Walk g k j → Walk g i j

/-- One Warshall step uses only the preceding relation. -/
def pivot (k : Fin n) (r : Grid n n) : Grid n n :=
  fun i j => bif r i j then true else (bif r i k then r k j else false)

def paths (g : Grid n n) := (List.finRange n).foldr pivot g

theorem pivot_iff (k : Fin n) (r : Grid n n) (i j : Fin n) :
    pivot k r i j = true ↔ r i j = true ∨ r i k = true ∧ r k j = true := by
  cases h : r i j <;> cases a : r i k <;> simp [pivot, h, a]

/-- Every processed vertex can already join two walks. Subsequent pivots
    preserve that property, even if the two walks intersect. -/
theorem invariant (g : Grid n n) (ks : List (Fin n)) :
    let r := ks.foldr pivot g
    (∀ i j, g i j = true → r i j = true) ∧
    (∀ i j, r i j = true → Walk g i j) ∧
    ∀ x ∈ ks, ∀ i j, r i x = true → r x j = true → r i j = true := by
  induction ks with
  | nil => exact ⟨fun _ _ h => h, fun _ _ h => .edge h, by simp⟩
  | cons k ks ih =>
    obtain ⟨edges,sound,closed⟩ := ih
    simp only [List.foldr_cons, pivot_iff]
    refine ⟨fun i j h => .inl (edges i j h), ?_, ?_⟩
    · rintro i j (e | ⟨a,b⟩)
      · exact sound _ _ e
      · exact .join (sound _ _ a) (sound _ _ b)
    · intro x hx i j a b
      rcases List.mem_cons.mp hx with rfl | old
      · exact .inr ⟨a.elim id And.left, b.elim id And.right⟩
      · have step := closed x old
        rcases a with a | ⟨a,p⟩ <;> rcases b with b | ⟨q,b⟩
        · exact .inl (step _ _ a b)
        · exact .inr ⟨step _ _ a q,b⟩
        · exact .inr ⟨a,step _ _ p b⟩
        · exact .inr ⟨a,b⟩

theorem paths_iff (g : Grid n n) (i j : Fin n) :
    paths g i j = true ↔ Walk g i j := by
  obtain ⟨edges,sound,closed⟩ := invariant g (List.finRange n)
  refine ⟨sound _ _, fun h => ?_⟩
  induction h with
  | edge e => exact edges _ _ e
  | join _ _ a b => exact closed _ (List.mem_finRange _) _ _ a b

def Connected (g : Grid n n) := ∀ i j, i ≠ j → Walk g i j
def Acyclic (g : Grid n n) := ∀ i, ¬Walk g i i

def connected (g : Grid n n) :=
  every fun i => every fun j => if i = j then true else paths g i j

def acyclic (g : Grid n n) := clear fun i => paths g i i

theorem connected_iff (g : Grid n n) : connected g = true ↔ Connected g := by
  simp only [Connected, connected, every_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases e : i = j <;> simp [e, paths_iff]

theorem acyclic_iff (g : Grid n n) : acyclic g = true ↔ Acyclic g := by
  simp [acyclic, clear_iff, Acyclic, ← paths_iff]

/-- The finite edge-count characterization of an undirected tree.
    Each undirected edge occupies two cells in a symmetric relation. -/
def Tree (g : Grid n n) :=
  0 < n ∧ (∀ i, g i i = false) ∧ (∀ i j, g i j = g j i) ∧
  Connected g ∧ size g = 2 * (n - 1)

def tree (g : Grid n n) :=
  bif decide (0 < n) then
    bif clear (fun i => g i i) then
      bif equal g (inverse g) then
        bif connected g then
          checkSize (fun m => decide (Int.ofNat m = Int.ofNat (2 * (n - 1)))) (entries g) 0
        else false
      else false
    else false
  else false

theorem tree_iff (g : Grid n n) : tree g = true ↔ Tree g := by
  simp [tree, Tree, clear_iff, equal_iff, funext_iff, inverse, connected_iff, cardinality]
  omega

/-- A simple path lists at least one vertex and never revisits one. -/
def Simple (g : Grid n n) (f : Fin t → Fin n) :=
  0 < t ∧ Function.Injective f ∧
    ∀ i : Fin t, ∀ h : i.val + 1 < t, g (f i) (f ⟨i.val + 1,h⟩) = true

def adjacent (a : Grid t n) (g : Grid n n) (i j : Fin t) :=
  every fun x => bif a i x then every (fun y => bif a j y then g x y else true) else true

def path (a : Grid t n) (g : Grid n n) :=
  bif decide (0 < t) then
    bif Coloring.check a (fun i j => decide (i < j)) then
      every fun i => if h : i.val + 1 < t then adjacent a g i ⟨i.val + 1,h⟩ else true
    else false
  else false

theorem adjacent_iff (g : Grid n n) (f : Fin t → Fin n) (i j : Fin t) :
    adjacent (paint f) g i j = true ↔ g (f i) (f j) = true := by
  simp [adjacent, every_iff, paint]
  constructor
  · intro h
    simpa using (by simpa using h (f i) : ∀ y, ¬f j = y ∨ g (f i) y = true) (f j)
  · intro h x
    by_cases e : f i = x
    · subst x
      exact .inr fun y => if hy : f j = y then .inr (hy ▸ h) else .inl hy
    · exact .inl e

theorem distinct_iff (f : Fin t → Fin n) :
    Proper (fun i j => decide (i < j)) f ↔ Function.Injective f := by
  simp only [Proper, decide_eq_true_eq]
  constructor
  · intro h i j e
    by_cases ij : i < j
    · exact False.elim (h i j ij e)
    by_cases ji : j < i
    · exact False.elim (h j i ji e.symm)
    omega
  · intro h i j lt e
    have := h e
    omega

theorem path_iff (a : Grid t n) (g : Grid n n) :
    path a g = true ↔ ∃ f, Simple g f ∧ paint f = a := by
  simp [path, Coloring.check_iff, distinct_iff, every_iff, Simple]
  constructor
  · rintro ⟨ht,⟨f,inj,rfl⟩,ok⟩
    exact ⟨f,⟨ht,inj,by simpa only [adjacent_iff] using ok⟩,rfl⟩
  · rintro ⟨f,⟨ht,inj,ok⟩,rfl⟩
    exact ⟨ht,⟨f,inj,rfl⟩,by simpa only [adjacent_iff] using ok⟩

theorem Simple.walk {g : Grid n n} {f : Fin t → Fin n} (s : Simple g f)
    (i j : Fin t) (lt : i < j) : Walk g (f i) (f j) := by
  cases t with
  | zero => exact Fin.elim0 i
  | succ t =>
    induction j using Fin.induction with
    | zero => exact False.elim (Nat.not_lt_zero i.val lt)
    | succ k ih =>
      have e : Walk g (f k.castSucc) (f k.succ) := .edge (s.2.2 k.castSucc k.succ.isLt)
      by_cases h : i = k.castSucc
      · exact h ▸ e
      · have hk : i.val ≠ k.val := fun eq => h (Fin.ext eq)
        change i.val < k.val + 1 at lt
        exact .join (ih (show i.val < k.val by omega)) e

theorem path_paint (f : Fin t → Fin n) (g : Grid n n) :
    path (paint f) g = true ↔ Simple g f := by
  rw [path_iff]
  exact ⟨fun ⟨_,h,e⟩ => paint_injective e ▸ h, fun h => ⟨f,h,rfl⟩⟩

theorem count_iff (g : Grid n n) (p : Grid t n → Prop) (m : Nat) :
    (Ask.count (fun f => Simple g f ∧ p (paint f))).valid (some m) ↔
    (Ask.count (fun a => path a g = true ∧ p a)).valid (some m) := by
  have eq (a : Grid t n) :
      (Coloring.check a (fun i j => decide (i < j)) = true ∧ path a g = true ∧ p a) ↔
      (path a g = true ∧ p a) := by
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    obtain ⟨f,hf,rfl⟩ := (path_iff _ _).mp h.1
    exact (check_paint _ _).mpr ((distinct_iff f).mpr hf.2.1)
  have redundant (f : Fin t → Fin n) :
      (Function.Injective f ∧ Simple g f ∧ p (paint f)) ↔ (Simple g f ∧ p (paint f)) :=
    ⟨And.right, fun h => ⟨h.1.2.1,h⟩⟩
  simpa only [eq, distinct_iff, path_paint, redundant] using
    Coloring.count_iff (fun i j => decide (i < j)) (fun a => path a g = true ∧ p a) m

/-- Graphs may be constants or functions of the same assignment. -/
inductive Test (X : Type) where
  | reaches {n : Nat} (g : X → Grid n n) (i j : Fin n)
  | connected {n : Nat} (g : X → Grid n n)
  | acyclic {n : Nat} (g : X → Grid n n)
  | tree {n : Nat} (g : X → Grid n n)
  | path {t n : Nat} (a : X → Grid t n) (g : X → Grid n n)
  | atom (p : X → Bool)
  | both (a b : Test X)
  | neg (a : Test X)

variable {X : Type}

def Test.holds : Test X → X → Prop
  | .reaches g i j, x => Walk (g x) i j
  | .connected g, x => Connected (g x)
  | .acyclic g, x => Acyclic (g x)
  | .tree g, x => Tree (g x)
  | .path a g, x => ∃ f, Simple (g x) f ∧ paint f = a x
  | .atom p, x => p x = true
  | .both a b, x => a.holds x ∧ b.holds x
  | .neg a, x => ¬a.holds x

def Test.eval : Test X → X → Bool
  | .reaches g i j, x => paths (g x) i j
  | .connected g, x => Graph.connected (g x)
  | .acyclic g, x => Graph.acyclic (g x)
  | .tree g, x => Graph.tree (g x)
  | .path a g, x => Graph.path (a x) (g x)
  | .atom p, x => p x
  | .both a b, x => a.eval x && b.eval x
  | .neg a, x => !a.eval x

theorem Test.correct (q : Test X) (x : X) : q.eval x = true ↔ q.holds x := by
  induction q with
  | reaches => exact paths_iff _ _ _
  | connected => exact connected_iff _
  | acyclic => exact acyclic_iff _
  | tree => exact tree_iff _
  | path => exact path_iff _ _
  | atom => exact Iff.rfl
  | both _ _ a b => simp [eval, holds, a, b]
  | neg _ a => simp [eval, holds, ← a]

end Problema.Graph
