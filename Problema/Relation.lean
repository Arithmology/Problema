import Problema.Family

namespace Problema.Relation

-- An observation has its own contract. This avoids treating the choice of
-- a particular witness as an invariant of the mathematical problem.
abbrev Signal := Option Nat
structure Observation where
  holds : Signal → Prop
  value : Signal
  exact : ∀ a, holds a ↔ a = value

def bit (p : Prop) (b : Bool) (h : p ↔ b = true) : Observation :=
  ⟨fun a => (p ∧ a=some 1) ∨ (¬p ∧ a=some 0), some b.toNat, by
    intro a; rw [h]; cases b <;> simp⟩

def inhabited {X : Type} {p : X → Prop} {x : Option X} (h : Coverage p x) : Observation :=
  bit (∃ z, p z) x.isSome (by
    cases x with
    | none => exact iff_of_false h (by simp)
    | some z => exact iff_of_true ⟨z,h⟩ rfl)

private theorem size {X : Type} {p : X → Prop} {n k : Nat} (h : (Ask.count p).valid (some n))
    (g : Fin k → X) (inj : Function.Injective g) (sub : ∀ i, p (g i)) : k ≤ n := by
  obtain ⟨f,_,cover⟩ := h
  have nd : ((List.finRange k).map g).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange k).imp (fun ne eq => ne (inj eq))
  have small : (List.finRange k).map g ⊆ (List.finRange n).map f := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,e⟩ := (cover _).mp (sub i)
    exact List.mem_map.mpr ⟨j,List.mem_finRange j,e⟩
  simpa using nd.length_le_of_subset small

private theorem finite {X : Type} {p : X → Prop} {n : Nat}
    (h : (Ask.count p).valid (some n)) : ¬ (Ask.count p).valid none := by
  rintro ⟨g,i,t⟩
  exact Nat.not_succ_le_self n (size h (fun j : Fin (n+1) => g j.val)
    (fun _ _ e => Fin.ext (i e)) (fun _ => t _))

theorem count_unique {X : Type} {p : X → Prop} {a b : Signal}
    (u : (Ask.count p).valid a) (v : (Ask.count p).valid b) : a=b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (finite v u)
  · exact False.elim (finite u v)
  have fwd {m n : Nat} (x : (Ask.count p).valid (some m))
      (y : (Ask.count p).valid (some n)) : m ≤ n := by
    obtain ⟨f,i,c⟩ := x
    exact size y f i (fun t => (c _).mpr ⟨t,rfl⟩)
  exact congrArg some (Nat.le_antisymm (fwd u v) (fwd v u))

def cardinal {X : Type} (p : X → Prop) (a : Signal) (h : (Ask.count p).valid a) : Observation :=
  ⟨(Ask.count p).valid,a,fun _ => ⟨fun e => count_unique e h,fun e => e.symm ▸ h⟩⟩

/-- All solutions of the observed contract transfer, in both directions. -/
theorem transfer (x y : Observation) :
    (∀ a, x.holds a ↔ y.holds a) ↔ x.value = y.value := by
  simp only [x.exact,y.exact]
  exact ⟨fun h => (h _).mp rfl,fun e a => by rw [e]⟩

inductive Outcome where
  | any | same | different | increase | decrease
  deriving DecidableEq

def below : Signal → Signal → Bool
  | some a, some b => decide (a < b)
  | some _, none => true
  | _, _ => false

def matchesOutcome (q : Outcome) (a b : Signal) : Bool :=
  match q with
  | .any => true
  | .same => decide (a=b)
  | .different => decide (a≠b)
  | .increase => below a b
  | .decrease => below b a

-- Grid positions, including a final axis for question number.
def grid : List Nat → List (List Nat)
  | [] => [[]]
  | d::ds => (List.range d).flatMap fun i => (grid ds).map (i :: ·)

structure Row where
  id : Nat
  fixed : List Nat
  pos : Nat
  obs : Observation

def table (dims : List Nat) (axis : Nat) (obs : List Observation) : List Row :=
  ((grid dims).zip obs).zipIdx.map fun ((point,o),i) =>
    ⟨i,point.eraseIdx axis,point[axis]?.getD 0,o⟩

def controls (adj : Bool) (x y : Row) : Prop :=
  x.fixed=y.fixed ∧ x.pos < y.pos ∧ (adj = true → y.pos=x.pos+1)

instance (adj : Bool) (x y : Row) : Decidable (controls adj x y) := by
  unfold controls; infer_instance

abbrev Edge := Nat × Nat

def edges (xs : List Row) (adj : Bool) (q : Outcome) : List Edge :=
  xs.flatMap fun x => xs.filterMap fun y =>
    if controls adj x y ∧ matchesOutcome q x.obs.value y.obs.value then some (x.id,y.id) else none

def reference (xs : List Row) (adj : Bool) (q : Outcome) : Meaning Edge (Edge → Prop) :=
  ⟨none, fun e => ∃ x ∈ xs, ∃ y ∈ xs, controls adj x y ∧ (x.id,y.id)=e ∧
    ∃ a b, x.obs.holds a ∧ y.obs.holds b ∧ matchesOutcome q a b, .all⟩

def compiled (xs : List Row) (adj : Bool) (q : Outcome) : Meaning Edge (Edge → Prop) :=
  ⟨none, fun e => e ∈ edges xs adj q,.all⟩

theorem faithful (xs : List Row) (adj : Bool) (q : Outcome) :
    Faithful (reference xs adj q) (compiled xs adj q) (compiled xs adj q).problem := by
  refine ⟨rfl,?_,rfl,rfl⟩
  funext e
  apply propext
  constructor
  · rintro ⟨x,hx,y,hy,c,rfl,a,b,ha,hb,h⟩
    rw [(x.obs.exact a).mp ha,(y.obs.exact b).mp hb] at h
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_filterMap.mpr ⟨y,hy,ite_eq_left ⟨c,h⟩⟩⟩
  intro h
  obtain ⟨x,hx,r⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,l⟩ := List.mem_filterMap.mp r
  split at l
  · rename_i ok
    exact ⟨x,hx,y,hy,ok.1,Option.some.inj l,_,_,(x.obs.exact _).mpr rfl,
      (y.obs.exact _).mpr rfl,ok.2⟩
  contradiction

theorem release (xs : List Row) (adj : Bool) (q : Outcome) (out : List Edge)
    (ok : edges xs adj q = out) :
    Released (reference xs adj q) (compiled xs adj q) (compiled xs adj q).problem (· ∈ out) :=
  ⟨faithful ..,trivial,by subst out;exact fun _ => Iff.rfl⟩

theorem transferable {xs : List Row} {adj : Bool} (id : Edge) :
    id ∈ edges xs adj .same ↔ ∃ x ∈ xs, ∃ y ∈ xs, controls adj x y ∧ (x.id,y.id)=id ∧
      ∀ a, x.obs.holds a ↔ y.obs.holds a := by
  change (compiled xs adj .same).rule id ↔ _
  rw [← (faithful ..).rule]
  simp only [reference, matchesOutcome,decide_eq_true_eq,transfer]
  constructor
  · rintro ⟨x,hx,y,hy,c,e,a,b,u,v,h⟩
    exact ⟨x,hx,y,hy,c,e,((x.obs.exact _).mp u).symm.trans (h.trans ((y.obs.exact _).mp v))⟩
  rintro ⟨x,hx,y,hy,c,e,h⟩
  exact ⟨x,hx,y,hy,c,e,_,_,(x.obs.exact _).mpr rfl,(y.obs.exact _).mpr rfl,h⟩

end Problema.Relation
