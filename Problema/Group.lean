import Problema.Standard

namespace Problema.Group

abbrev Op (n : Nat) := Fin n → Fin n → Fin n
variable {n m : Nat} {g : Op n} {e : Fin n} {t : Op m} {u : Fin m}

/-- A multiplication table with a two-sided identity and two-sided inverses. -/
structure Laws (g : Op n) (e : Fin n) : Prop where
  assoc : ∀ a b c, g (g a b) c = g a (g b c)
  left : ∀ x, g e x = x
  right : ∀ x, g x e = x
  inverse : ∀ x, ∃ y, g y x = e ∧ g x y = e

def LeftLaws (g : Op n) (e : Fin n) :=
  (∀ x, g e x = x) ∧ (∀ x, ∃ y, g y x = e) ∧ ∀ x y z, g (g x y) z = g x (g y z)

theorem cancel (h : LeftLaws g e) {x y z : Fin n} (p : g x y = g x z) : y = z := by
  obtain ⟨a,ha⟩ := h.2.1 x
  have eq := congrArg (g a) p
  rwa [← h.2.2,← h.2.2,ha,h.1,h.1] at eq

theorem left_iff : LeftLaws g e ↔ Laws g e := by
  constructor
  · intro h
    have right (x : Fin n) : g x e = x := by
      obtain ⟨a,ha⟩ := h.2.1 x
      exact cancel h (x := a) (by rw [← h.2.2,ha,h.1])
    refine ⟨h.2.2,h.1,right,fun x => ?_⟩
    obtain ⟨a,ha⟩ := h.2.1 x
    exact ⟨a,ha,cancel h (x := a) (by rw [← h.2.2,ha,h.1,right])⟩
  · intro h
    refine ⟨h.left,fun x => ?_,h.assoc⟩
    obtain ⟨y,hy,_⟩ := h.inverse x
    exact ⟨y,hy⟩

theorem identity_unique {d : Fin n} (h : Laws g e) (k : Laws g d) : e = d :=
  (k.right e).symm.trans (h.left d)

instance (g : Op n) (e : Fin n) : Decidable (LeftLaws g e) := by
  unfold LeftLaws
  infer_instance

def check (g : Op n) := (List.finRange n).find? fun e => decide (LeftLaws g e)

theorem check_iff : check g = some e ↔ Laws g e := by
  have sound (x : Fin n) (p : check g = some x) : Laws g x := by
    unfold check at p
    have q := List.find?_some p
    exact left_iff.mp (of_decide_eq_true q)
  constructor
  · exact sound e
  · intro h
    cases p : check g with
    | none =>
      exact False.elim (List.find?_eq_none.mp p e (List.mem_finRange e)
        (decide_eq_true (left_iff.mpr h)))
    | some d =>
      exact congrArg some (identity_unique (sound d p) h)

open Classical in
noncomputable def identity (g : Op n) : Option (Fin n) :=
  if h : ∃ e, Laws g e then some (Classical.choose h) else none

theorem identity_eq (g : Op n) : identity g = check g := by
  unfold identity
  split
  · rename_i h
    exact (check_iff.mpr (Classical.choose_spec h)).symm
  · rename_i h
    cases p : check g with
    | none => rfl
    | some x => exact False.elim (h ⟨x,check_iff.mp p⟩)

structure Subgroup (g : Op n) (e : Fin n) (S : Fin n → Prop) : Prop where
  unit : S e
  product : ∀ x y, S x → S y → S (g x y)
  inverse : ∀ x, S x → ∃ y, S y ∧ g y x = e ∧ g x y = e

/-- Intersection of all subgroups containing the specified elements. -/
def Generated (g : Op n) (e : Fin n) (a : List (Fin n)) (x : Fin n) :=
  ∀ S, Subgroup g e S → (∀ y ∈ a, S y) → S x

/-- Undirected Cayley edges. The loops include the empty word. -/
def edge (g : Op n) (a : List (Fin n)) (x y : Fin n) : Bool :=
  decide (x = y ∨ ∃ b ∈ a, g x b = y ∨ g y b = x)

variable {a : List (Fin n)} {x y : Fin n}

theorem reverse (w : Graph.Walk (edge g a) x y) : Graph.Walk (edge g a) y x := by
  induction w with
  | edge h =>
    apply Graph.Walk.edge
    rw [edge,decide_eq_true_eq] at *
    rcases h with p | ⟨b,hb,h⟩
    · exact .inl p.symm
    · exact .inr ⟨b,hb,h.symm⟩
  | join _ _ l r => exact .join r l

theorem translate (h : Laws g e) (z : Fin n) (w : Graph.Walk (edge g a) x y) :
    Graph.Walk (edge g a) (g z x) (g z y) := by
  induction w with
  | edge p =>
    apply Graph.Walk.edge
    rw [edge,decide_eq_true_eq] at p ⊢
    rcases p with eq | ⟨b,hb,p⟩
    · exact .inl (congrArg (g z) eq)
    · refine .inr ⟨b,hb,?_⟩
      rw [h.assoc,h.assoc]
      exact p.imp (congrArg (g z)) (congrArg (g z))
  | join _ _ l r => exact .join l r

theorem component_subgroup (h : Laws g e) (a : List (Fin n)) :
    Subgroup g e (Graph.Walk (edge g a) e) := by
  constructor
  · exact .edge (by simp [edge])
  · intro x y hx hy
    have w := translate h x hy
    rw [h.right] at w
    exact .join hx w
  · intro x hx
    obtain ⟨y,l,r⟩ := h.inverse x
    have w := translate h y (reverse hx)
    rw [l,h.right] at w
    exact ⟨y,w,l,r⟩

theorem walk_closed (h : Laws g e) {S : Fin n → Prop} (s : Subgroup g e S)
    (inc : ∀ b ∈ a, S b) (w : Graph.Walk (edge g a) x y) : S x → S y := by
  induction w with
  | @edge x y p =>
    intro hx
    rw [edge,decide_eq_true_eq] at p
    rcases p with rfl | ⟨b,hb,p|p⟩
    · exact hx
    · exact p ▸ s.product _ _ hx (inc _ hb)
    · obtain ⟨c,hc,_,right⟩ := s.inverse b (inc _ hb)
      have eq : g x c = y := by rw [← p,h.assoc,right,h.right]
      exact eq ▸ s.product _ _ hx hc
  | join _ _ l r => exact fun hx => r (l hx)

theorem generated_iff (h : Laws g e) (a : List (Fin n)) (x : Fin n) :
    Generated g e a x ↔ Graph.paths (edge g a) e x := by
  rw [Graph.paths_iff]
  constructor
  · intro p
    apply p _ (component_subgroup h a)
    intro b hb
    exact .edge (decide_eq_true (.inr ⟨b,hb,.inl (h.left b)⟩))
  · exact fun w _ s inc => walk_closed h s inc w s.unit

theorem subgroup_iff (h : Laws g e) (a : List (Fin n)) :
    Subgroup g e (· ∈ a) ↔ ∀ x, Graph.paths (edge g a) e x → x ∈ a := by
  constructor
  · intro s x p
    exact (generated_iff h a x).mpr p _ s (fun _ hx => hx)
  · intro p
    have eq : (fun x => x ∈ a) = Graph.Walk (edge g a) e := by
      funext x
      rw [← Graph.paths_iff,← generated_iff h]
      exact propext ⟨fun hx _ _ inc => inc x hx,fun hx => p x ((generated_iff h a x).mp hx)⟩
    rw [eq]
    exact component_subgroup h a

structure Hom (g : Op n) (e : Fin n) (t : Op m) (u : Fin m) (f : Fin n → Fin m) : Prop where
  product : ∀ x y, f (g x y) = t (f x) (f y)
  unit : f e = u
  inverse : ∀ x y, g x y = e → t (f x) (f y) = u

theorem hom_iff (h : Laws g e) (k : Laws t u) (f : Fin n → Fin m) :
    Hom g e t u f ↔ ∀ x y, f (g x y) = t (f x) (f y) := by
  refine ⟨fun a => a.product,fun p => ?_⟩
  have unit : f e = u := by
    apply cancel (left_iff.mpr k) (x := f e)
    rw [← p,h.left,k.right]
  exact ⟨p,unit,fun x y eq => by rw [← p,eq,unit]⟩

theorem kernel_subgroup (h : Laws g e) (k : Laws t u) {f : Fin n → Fin m} (p : Hom g e t u f) :
    Subgroup g e (fun x => f x = u) := by
  refine ⟨p.unit,fun x y hx hy => ?_,fun x hx => ?_⟩
  · rw [p.product,hx,hy,k.left]
  · obtain ⟨y,l,r⟩ := h.inverse x
    have eq := p.inverse x y r
    rw [hx,k.left] at eq
    exact ⟨y,eq,l,r⟩

theorem image_subgroup (h : Laws g e) {f : Fin n → Fin m} (p : Hom g e t u f) :
    Subgroup t u (fun y => ∃ x, f x = y) := by
  constructor
  · exact ⟨e,p.unit⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨g x y,p.product x y⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,l,r⟩ := h.inverse x
    exact ⟨f y,⟨y,rfl⟩,p.inverse y x l,p.inverse x y r⟩

/-- A rational label denotes exactly one element or is undefined. -/
def label (q : Rat) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide ((i.val : Rat) = q)

theorem label_iff (q : Rat) (i : Fin n) : label q = some i ↔ (i.val : Rat) = q := by
  unfold label
  constructor
  · intro h
    have p := List.find?_some h
    exact of_decide_eq_true p
  · intro h
    cases p : (List.finRange n).find? (fun j => decide ((j.val : Rat) = q)) with
    | none => exact False.elim (List.find?_eq_none.mp p i (List.mem_finRange i) (decide_eq_true h))
    | some j =>
      have k := List.find?_some p
      have eq : (j.val : Rat) = (i.val : Rat) := (of_decide_eq_true k).trans h.symm
      exact congrArg some (Fin.ext (by simpa using eq))

def elements (qs : List (Option Rat)) : Option (List (Fin n)) :=
  qs.mapM fun q => q.bind label

def mapping (qs : List (Option Rat)) : Option (Fin n → Fin m) := do
  let ys : List (Fin m) ← elements qs
  if h : ys.length = n then some (fun i => ys.get (i.cast h.symm)) else none

inductive Request where
  | homomorphism
  | kernel
  | image

inductive Query (n : Nat) where
  | isgroup
  | unit
  | abelian
  | center
  | subgroup (a : Option (List (Fin n)))
  | generated (a : Option (List (Fin n)))
  | generatedsize (a : Option (List (Fin n)))
  | morphism (r : Request) (m : Nat) (t : Op m) (f : Option (Fin n → Fin m))

def flag (b : Bool) : Rat := if b then 1 else 0
def labels (xs : List (Fin n)) : List (Option Rat) := xs.map fun i => some i.val

def Request.emit (u : Fin m) (f : Fin n → Fin m) (ok : Bool) : Request → List (Option Rat)
  | .homomorphism => [some (flag ok)]
  | .kernel => if ok then labels ((List.finRange n).filter fun x => f x == u) else []
  | .image => if ok then labels ((List.finRange m).filter fun y => decide (∃ x, f x = y)) else []

open Classical in
noncomputable def Request.read (g : Op n) (e : Fin n) (t : Op m) (f : Fin n → Fin m)
    (r : Request) : List (Option Rat) :=
  (identity t).toList.flatMap fun u => r.emit u f (decide (Hom g e t u f))

def Request.eval (g : Op n) (t : Op m) (f : Fin n → Fin m) (r : Request) : List (Option Rat) :=
  (check t).toList.flatMap fun u => r.emit u f (decide (∀ x y, f (g x y) = t (f x) (f y)))

theorem Request.exact (h : Laws g e) (t : Op m) (f : Fin n → Fin m) (r : Request) :
    r.read g e t f = r.eval g t f := by
  rw [read,eval,identity_eq]
  cases p : check t with
  | none => rfl
  | some u => simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,hom_iff h (check_iff.mp p)]

open Classical in
noncomputable def intersection (g : Op n) (e : Fin n) (a : List (Fin n)) :=
  (List.finRange n).filter fun x => decide (Generated g e a x)

def closure (g : Op n) (e : Fin n) (a : List (Fin n)) :=
  (List.finRange n).filter (Graph.paths (edge g a) e)

theorem closure_eq (h : Laws g e) (a : List (Fin n)) : intersection g e a = closure g e a := by
  simp [intersection,closure,generated_iff h]

def center (g : Op n) := (List.finRange n).filter fun x => decide (∀ y, g x y = g y x)

open Classical in
noncomputable def Query.read (g : Op n) (e : Fin n) : Query n → List (Option Rat)
  | .isgroup => [some 1]
  | .unit => [some e.val]
  | .abelian => [some (flag (decide (∀ x y, g x y = g y x)))]
  | .center => labels (Group.center g)
  | .subgroup a => [a.map fun xs => flag (decide (Subgroup g e (· ∈ xs)))]
  | .generated a => a.toList.flatMap fun xs => labels (intersection g e xs)
  | .generatedsize a => [a.map fun xs => (intersection g e xs).length]
  | .morphism r _ t f => f.toList.flatMap fun p => r.read g e t p

def Query.eval (g : Op n) (e : Fin n) : Query n → List (Option Rat)
  | .isgroup => [some 1]
  | .unit => [some e.val]
  | .abelian => [some (flag (decide (∀ x y, g x y = g y x)))]
  | .center => labels (Group.center g)
  | .subgroup a => [a.map fun xs => flag (decide (∀ x, Graph.paths (edge g xs) e x → x ∈ xs))]
  | .generated a => a.toList.flatMap fun xs => labels (closure g e xs)
  | .generatedsize a => [a.map fun xs => (closure g e xs).length]
  | .morphism r _ t f => f.toList.flatMap fun p => r.eval g t p

theorem Query.exact (h : Laws g e) (q : Query n) : q.read g e = q.eval g e := by
  cases q <;> simp only [read,eval,subgroup_iff h,closure_eq h,Request.exact h]

def Query.invalid : Query n → List (Option Rat)
  | .isgroup => [some 0]
  | _ => []

noncomputable def reading (n : Nat) (g : Op n) (qs : List (Query n)) :=
  match identity g with
  | none => qs.flatMap Query.invalid
  | some e => qs.flatMap (Query.read g e)

def solve (n : Nat) (g : Op n) (qs : List (Query n)) :=
  match check g with
  | none => qs.flatMap Query.invalid
  | some e => qs.flatMap (Query.eval g e)

theorem exact (n : Nat) (g : Op n) (qs : List (Query n)) :
    reading n g qs = solve n g qs := by
  rw [reading,solve,identity_eq]
  cases h : check g with
  | none => rfl
  | some e => simp only [funext (Query.exact (check_iff.mp h))]

end Problema.Group

namespace Problema.Standard.Groups

structure Input where
  n : Nat
  table : Group.Op n
  queries : List (Group.Query n)
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Group.reading i.n i.table i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Group.solve i.n i.table i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Group.exact i.n i.table i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Groups
