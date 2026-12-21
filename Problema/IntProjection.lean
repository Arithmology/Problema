import Problema.Standard

namespace Problema.IntProjection

/- A term adds an integral multiple of the projected coordinate and a
   rational offset to at most one quantified variable (de Bruijn index). -/
abbrev Env := Nat → Int

def push (z : Int) (ρ : Env) : Env
  | 0 => z
  | n+1 => ρ n

def get (ρ : Env) : Option Nat → Int
  | none => 0
  | some i => ρ i

structure Term where
  index : Option Nat
  slope : Int
  offset : Rat

def Term.value (t : Term) (x : Int) (ρ : Env) : Rat :=
  ((get ρ t.index + t.slope * x : Int) : Rat) + t.offset

def term (i : Option Nat) (a b : Option Rat) : Option Term := do
  let m ← a
  guard (m = (m.floor : Rat))
  return ⟨i,m.floor,← b⟩

inductive Formula where
  | cmp (op : Fraction.Test) (u v : Term)
  | conj (p q : Formula)
  | disj (p q : Formula)
  | neg (p : Formula)
  | ex (p : Formula)
  | univ (p : Formula)

def Formula.Holds : Formula → Int → Env → Prop
  | .cmp op u v, x, ρ => op.holds (u.value x ρ) (v.value x ρ)
  | .conj p q, x, ρ => p.Holds x ρ ∧ q.Holds x ρ
  | .disj p q, x, ρ => p.Holds x ρ ∨ q.Holds x ρ
  | .neg p, x, ρ => ¬ p.Holds x ρ
  | .ex p, x, ρ => ∃ z : Int, p.Holds x (push z ρ)
  | .univ p, x, ρ => ∀ z : Int, p.Holds x (push z ρ)

/-- The projected predicate, with every internal variable quantified over ℤ. -/
def Formula.feasible (p : Formula) (x : Int) := p.Holds x (fun _ => 0)

structure Edge where
  i : Option Nat
  j : Option Nat
  a : Int
  b : Int

def Edge.Holds (e : Edge) (x : Int) (ρ : Env) :=
  get ρ e.i - get ρ e.j ≤ e.a*x + e.b

def compareTerms (u v : Term) : Edge :=
  ⟨u.index,v.index,v.slope - u.slope,(v.offset - u.offset).floor⟩

theorem comparison (u v : Term) (x : Int) (ρ : Env) :
    (compareTerms u v).Holds x ρ ↔ u.value x ρ ≤ v.value x ρ := by
  simp only [compareTerms,Edge.Holds,Int.sub_mul,Term.value]
  rw [show (get ρ u.index - get ρ v.index ≤ v.slope*x - u.slope*x + (v.offset-u.offset).floor) ↔
      (get ρ u.index + u.slope*x) - (get ρ v.index + v.slope*x) ≤ (v.offset-u.offset).floor by
        omega, Rat.le_floor_iff, Rat.intCast_sub, Rat.sub_right_le_iff_le_add,
        Rat.add_comm (v.offset-u.offset), Rat.sub_eq_add_neg, ← Rat.add_assoc,
        ← Rat.sub_eq_add_neg, Rat.le_sub_iff]


def Edge.flip (e : Edge) : Edge := ⟨e.j,e.i,-e.a,-e.b-1⟩

theorem Edge.flip_exact (e : Edge) (x : Int) (ρ : Env) :
    e.flip.Holds x ρ ↔ ¬ e.Holds x ρ := by
  simp only [Holds,flip,Int.neg_mul]
  omega

abbrev Clause := List Edge
abbrev DNF := List Clause

def meets (c : Clause) (x : Int) (ρ : Env) := ∀ e ∈ c, e.Holds x ρ
def satisfies (cs : DNF) (x : Int) (ρ : Env) := ∃ c ∈ cs, meets c x ρ

structure Cut where
  index : Option Nat
  a : Int
  b : Int

def Cut.value (t : Cut) (x : Int) (ρ : Env) := get ρ t.index + (t.a*x+t.b)

def Cut.pair (l u : Cut) : Edge := ⟨l.index,u.index,u.a-l.a,u.b-l.b⟩

theorem Cut.pair_exact (l u : Cut) (x : Int) (ρ : Env) :
    (l.pair u).Holds x ρ ↔ l.value x ρ ≤ u.value x ρ := by
  simp only [pair,value,Edge.Holds,Int.sub_mul]
  omega

structure Bounds where
  rest : Clause
  lower : List Cut
  upper : List Cut

def Bounds.admit (w : Bounds) (x : Int) (ρ : Env) (z : Int) :=
  meets w.rest x ρ ∧ (∀ t ∈ w.lower, t.value x ρ ≤ z) ∧ (∀ t ∈ w.upper, z ≤ t.value x ρ)

def outer : Option Nat → Option Nat
  | some (n+1) => some n
  | _ => none

def Bounds.insert (w : Bounds) (e : Edge) : Bounds :=
  if e.i = some 0 ∧ e.j ≠ some 0 then
    { w with upper := ⟨outer e.j,e.a,e.b⟩ :: w.upper }
  else if e.i ≠ some 0 ∧ e.j = some 0 then
    { w with lower := ⟨outer e.i,-e.a,-e.b⟩ :: w.lower }
  else
    { w with rest := ⟨outer e.i,outer e.j,e.a,e.b⟩ :: w.rest }

def splitBounds : Clause → Bounds
  | [] => ⟨[],[],[]⟩
  | e::es => (splitBounds es).insert e

private theorem get_outer (i : Option Nat) (ρ : Env) (z : Int) :
    get (push z ρ) i = if i = some 0 then z else get ρ (outer i) := by
  rcases i with _|(_|i) <;> simp [get,push,outer]

theorem split_exact (c : Clause) (x : Int) (ρ : Env) (z : Int) :
    (splitBounds c).admit x ρ z ↔ meets c x (push z ρ) := by
  induction c with
  | nil => simp [splitBounds,Bounds.admit,meets]
  | cons e c ih =>
    rw [show meets (e::c) x (push z ρ) ↔ e.Holds x (push z ρ) ∧ meets c x (push z ρ) by
      simp [meets], ← ih, splitBounds]
    by_cases h : e.i = some 0 <;> by_cases k : e.j = some 0 <;>
      simp [Bounds.insert,Bounds.admit,meets,Edge.Holds,Cut.value,get_outer,h,k,Int.neg_mul] <;>
      grind

/-- Starting below all upper bounds, raise the trial witness only as
    required by lower bounds. No artificial bound on the integer is needed. -/
def witness (ls us : List Int) := ls.foldr max (us.foldr min 0)

theorem witness_exact (ls us : List Int) (h : ∀ l ∈ ls, ∀ u ∈ us, l ≤ u) :
    (∀ l ∈ ls, l ≤ witness ls us) ∧ (∀ u ∈ us, witness ls us ≤ u) := by
  induction ls with
  | nil =>
    simp only [witness,List.foldr_nil,List.not_mem_nil,false_implies,implies_true,true_and]
    clear h
    induction us with
    | nil => simp
    | cons a us ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | m
      · rw [List.foldr_cons]; omega
      · have := ih u m
        rw [List.foldr_cons]
        omega
  | cons a ls ih =>
    obtain ⟨lo,hi⟩ := ih (fun l m => h _ (List.mem_cons_of_mem _ m))
    rw [show witness (a::ls) us = max a (witness ls us) from rfl]
    constructor
    · intro l m
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := lo l m
        omega
    · intro u m
      have := hi u m
      have := h a (by simp) u m
      omega

def Bounds.project (w : Bounds) : Clause :=
  w.rest ++ w.lower.flatMap fun l => w.upper.map (l.pair ·)

def Bounds.recover (w : Bounds) (x : Int) (ρ : Env) : Int :=
  witness (w.lower.map (fun t => t.value x ρ)) (w.upper.map (fun t => t.value x ρ))

theorem Bounds.recover_exact (w : Bounds) (x : Int) (ρ : Env)
    (h : meets w.project x ρ) : w.admit x ρ (w.recover x ρ) := by
  simp only [project,meets,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map,Cut.pair_exact] at h
  let vals := fun ts : List Cut => ts.map (fun t => t.value x ρ)
  have hw := witness_exact (vals w.lower) (vals w.upper) (by simpa [vals] using h.2)
  exact ⟨h.1,by simpa [vals,recover] using hw⟩

theorem Bounds.project_exact (w : Bounds) (x : Int) (ρ : Env) :
    meets w.project x ρ ↔ ∃ z, w.admit x ρ z := by
  refine ⟨fun h => ⟨_,w.recover_exact x ρ h⟩,?_⟩
  rintro ⟨z,r,lo,hi⟩
  simp only [project,meets,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map,Cut.pair_exact]
  exact ⟨r,fun l hl u hu => Int.le_trans (lo l hl) (hi u hu)⟩

def eliminate (cs : DNF) : DNF := cs.map fun c => (splitBounds c).project

private theorem mapped {α : Type} (xs : List α) (f : α → Clause) (x : Int) (ρ : Env) :
    satisfies (xs.map f) x ρ ↔ ∃ a ∈ xs, meets (f a) x ρ := by
  constructor
  · rintro ⟨c,m,h⟩
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    exact ⟨a,ma,h⟩
  · rintro ⟨a,ma,h⟩
    exact ⟨_,List.mem_map.mpr ⟨a,ma,rfl⟩,h⟩

theorem existential (cs : DNF) (x : Int) (ρ : Env) :
    satisfies (eliminate cs) x ρ ↔ ∃ z, satisfies cs x (push z ρ) := by
  simp only [eliminate,mapped,Bounds.project_exact,split_exact]
  unfold satisfies
  grind

def product (cs ds : DNF) : DNF := cs.flatMap fun a => ds.map (a ++ ·)

theorem product_exact (cs ds : DNF) (x : Int) (ρ : Env) :
    satisfies (product cs ds) x ρ ↔ satisfies cs x ρ ∧ satisfies ds x ρ := by
  simp [satisfies,product,meets]
  grind

def complement : DNF → DNF
  | [] => [[]]
  | c::cs => product (c.map fun e => [e.flip]) (complement cs)

theorem complement_exact (cs : DNF) (x : Int) (ρ : Env) :
    satisfies (complement cs) x ρ ↔ ¬ satisfies cs x ρ := by
  induction cs with
  | nil => simp [satisfies,complement,meets]
  | cons c cs ih =>
    rw [complement,product_exact,ih,mapped]
    simp [satisfies,meets,Edge.flip_exact]

theorem universal (cs : DNF) (x : Int) (ρ : Env) :
    satisfies (complement (eliminate (complement cs))) x ρ ↔
    ∀ z, satisfies cs x (push z ρ) := by
  simp [complement_exact,existential]

def atom (op : Fraction.Test) (u v : Term) : DNF :=
  let a := compareTerms u v
  let b := compareTerms v u
  match op with
  | .eq => [[a,b]]
  | .ne => [[a.flip],[b.flip]]
  | .le => [[a]]
  | .ge => [[b]]
  | .lt => [[b.flip]]
  | .gt => [[a.flip]]

theorem atom_exact (op : Fraction.Test) (u v : Term) (x : Int) (ρ : Env) :
    satisfies (atom op u v) x ρ ↔ op.holds (u.value x ρ) (v.value x ρ) := by
  cases op <;> simp [atom,satisfies,meets,Edge.flip_exact,comparison,Fraction.Test.holds] <;> grind

def Formula.reduce : Formula → DNF
  | .cmp op u v => atom op u v
  | .conj p q => product p.reduce q.reduce
  | .disj p q => p.reduce ++ q.reduce
  | .neg p => complement p.reduce
  | .ex p => eliminate p.reduce
  | .univ p => complement (eliminate (complement p.reduce))

theorem elimination (p : Formula) (x : Int) (ρ : Env) :
    satisfies p.reduce x ρ ↔ p.Holds x ρ := by
  induction p generalizing ρ with
  | cmp => exact atom_exact _ _ _ _ _
  | disj p q hp hq =>
    have h : satisfies (p.reduce ++ q.reduce) x ρ ↔ satisfies p.reduce x ρ ∨
        satisfies q.reduce x ρ := by simp [satisfies,List.mem_append,or_and_right,exists_or]
    exact h.trans (or_congr (hp _) (hq _))
  | conj p q hp hq => exact (product_exact _ _ _ _).trans (and_congr (hp _) (hq _))
  | neg p hp => exact (complement_exact _ _ _).trans (not_congr (hp _))
  | ex p hp => exact (existential _ _ _).trans (exists_congr fun _ => hp _)
  | univ p hp => exact (universal _ _ _).trans (forall_congr' fun _ => hp _)

private def accepts (x : Int) (ρ : Env) (c : Clause) :=
  (splitBounds c).project.all (fun e => decide (get ρ e.i - get ρ e.j ≤ e.a*x + e.b))

/-- Recover a bound variable for the original formula whenever the
    existential projection accepts. This also supplies counterexamples
    for universally quantified formulas by applying it to the negation. -/
def Formula.findWitness (p : Formula) (x : Int) (ρ : Env) : Option Int :=
  (p.reduce.find? (accepts x ρ)).map
    (fun c => (splitBounds c).recover x ρ)

theorem extraction (p : Formula) (x : Int) (ρ : Env) :
    Coverage (fun z => p.Holds x (push z ρ)) (p.findWitness x ρ) := by
  have ok (c) : accepts x ρ c ↔ meets (splitBounds c).project x ρ := by
    simp [accepts,meets,Edge.Holds]
  unfold Formula.findWitness
  cases h : p.reduce.find? (accepts x ρ) with
  | none =>
    rintro ⟨z,hz⟩
    obtain ⟨c,m,hc⟩ := (elimination _ _ _).mpr hz
    exact List.find?_eq_none.mp h c m ((ok c).mpr
      ((Bounds.project_exact _ _ _).mpr ⟨z,(split_exact _ _ _ _).mpr hc⟩))
  | some c =>
    have hit := (ok c).mp (List.find?_some h)
    exact (elimination p x _).mp ⟨c,List.mem_of_find?_eq_some h,
      (split_exact c x ρ _).mp ((splitBounds c).recover_exact x ρ hit)⟩

def branch : Clause → Region
  | [] => .free
  | e::es => .meet (.le (-e.a) e.b) (branch es)

def union : DNF → Region
  | [] => .exclude .free
  | c::cs => .join (branch c) (union cs)

private theorem zero (i : Option Nat) : get (fun _ => 0) i = 0 := by cases i <;> rfl

theorem branch_exact (c : Clause) (x : Int) :
    (branch c).holds x ↔ meets c x (fun _ => 0) := by
  induction c with
  | nil => simp [branch,Region.holds,meets]
  | cons e es ih =>
    simp [branch,Region.holds,ih,meets,Edge.Holds,zero,Int.neg_mul]
    omega

def Formula.project (p : Formula) := union p.reduce

theorem projection (p : Formula) : p.project.holds = p.feasible := by
  funext x
  apply propext
  refine Iff.trans ?_ (elimination p x (fun _ => 0))
  unfold Formula.project
  generalize p.reduce = cs
  induction cs with
  | nil => simp [union,Region.holds,satisfies]
  | cons c cs ih => simp [union,Region.holds,branch_exact,ih,satisfies]

/- The mathematical specification of the statistics uses witnesses,
   order and bijections. None of these definitions refers to the DNF. -/
open scoped Classical in
noncomputable def pick {α : Type} (p : α → Prop) : Option α :=
  if h : ∃ x, p x then some h.choose else none

private theorem picked {α : Type} {p : α → Prop} {x : α}
    (h : p x) (only : ∀ y, p y → y = x) : pick p = some x := by
  unfold pick
  split
  · rename_i he
    exact congrArg some (only _ he.choose_spec)
  · rename_i hn
    exact False.elim (hn ⟨x,h⟩)

private theorem limit_size {p : Int → Prop} {n m : Nat}
    (h : (Ask.count p).valid (some n)) (f : Fin m → Int) (inj : Function.Injective f)
    (mem : ∀ i, p (f i)) : m ≤ n := by
  obtain ⟨g,_,hg⟩ := h
  have nd : ((List.finRange m).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange m).imp fun ne h => ne (inj h))
  suffices ((List.finRange m).map f) ⊆ ((List.finRange n).map g) by
    simpa using nd.length_le_of_subset this
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj⟩ := (hg _).mp (mem i)
  exact List.mem_map.mpr ⟨j,by simp,hj⟩

theorem finite_size (p : Int → Prop) (n : Option Nat) (h : (Ask.count p).valid n) :
    pick (fun k => (Ask.count p).valid (some k)) = n := by
  cases n with
  | none =>
    obtain ⟨f,inj,hf⟩ := h
    unfold pick
    split
    · rename_i he
      obtain ⟨k,hk⟩ := he
      have := limit_size hk (fun i : Fin (k+1) => f i.val)
        (fun _ _ h => Fin.ext (inj h)) (fun _ => hf _)
      omega
    · rfl
  | some n =>
    refine picked h ?_
    intro k hk
    have ⟨f,fi,fe⟩ := h
    have ⟨g,gi,ge⟩ := hk
    exact Nat.le_antisymm
      (limit_size h g gi fun i => (ge _).mpr ⟨i,rfl⟩)
      (limit_size hk f fi fun i => (fe _).mpr ⟨i,rfl⟩)

/-- The first run supplies the least feasible value when its left
    endpoint exists. Reflection gives the dual operation. -/
def least (e : Region) := e.runs.head?.bind Band.lo

def greatest (e : Region) := (least e.reflect).map Neg.neg

theorem least_iff (e : Region) (x : Int) :
    least e = some x ↔ e.holds x ∧ ∀ y, e.holds y → x ≤ y := by
  have ord := e.normalized.1
  unfold least
  rw [e.normalized.2]
  generalize e.runs = bs at *
  cases bs with
  | nil => simp [Region.inside]
  | cons b bs =>
    obtain ⟨⟨w,hw⟩,sep,_⟩ := ord
    change b.lo = some x ↔ _
    constructor
    · intro lo
      have hit : b.has x := by
        cases b with
        | mk l u =>
          change l = some x at lo
          subst l
          cases u <;> simp [Band.has] at * <;> omega
      refine ⟨Or.inl hit,fun y hy => ?_⟩
      rcases hy with m|m
      · simpa [Band.has,lo] using m.1
      · exact Int.le_of_lt (sep x y hit m)
    · rintro ⟨hx,minimal⟩
      have before := minimal w (Or.inl hw)
      have next : ¬ b.has (x-1) := fun h =>
        Int.not_le.mpr (by omega) (minimal _ (.inl h))
      rcases hx with h|h
      · obtain ⟨_|l,_|u⟩ := b <;> simp [Band.has] at * <;> omega
      · have := sep w x hw h
        omega

theorem greatest_iff (e : Region) (x : Int) :
    greatest e = some x ↔ e.holds x ∧ ∀ y, e.holds y → -x ≤ -y := by
  simp only [greatest,Option.map_eq_some_iff,least_iff,Region.holds]
  constructor
  · rintro ⟨a,⟨ha,minimal⟩,rfl⟩
    refine ⟨ha,fun y hy => ?_⟩
    simpa using minimal (-y) (by simpa using hy)
  · rintro ⟨hx,maximal⟩
    refine ⟨-x,⟨by simpa using hx,fun y hy => ?_⟩,by simp⟩
    simpa using maximal (-y) hy

theorem possible_iff (e : Region) : e.runs.isEmpty = true ↔ ¬ ∃ x, e.holds x := by
  have ord := e.normalized.1
  rw [e.normalized.2]
  generalize e.runs = bs at *
  cases bs with
  | nil => simp [Region.inside]
  | cons b bs =>
    obtain ⟨w,hw⟩ := ord.1
    exact iff_of_false (by simp) (fun h => h ⟨w,.inl hw⟩)

private theorem identify (p : Int → Prop) (v : Option Int) (h : ∀ x, v = some x ↔ p x) :
    pick p = v := by
  unfold pick
  split
  · rename_i he
    exact ((h _).mpr he.choose_spec).symm
  · rename_i he
    cases v with
    | none => rfl
    | some x => exact False.elim (he ⟨x,(h x).mp rfl⟩)

inductive Query where
  | least
  | greatest
  | size
  | possible
  | necessary
  | above (q : Option Rat)
  | below (q : Option Rat)
  | among (qs : List (Option Rat))

def integer (r : Option Rat) : Option Int := do
  let q ← r
  guard (q = (q.floor : Rat))
  return q.floor

def answer (v : Option Int) := [v.map (fun x => (x : Rat))]

open scoped Classical in
noncomputable def Query.read (p : Int → Prop) : Query → List (Option Rat)
  | .least => answer (pick fun x => p x ∧ ∀ y, p y → x ≤ y)
  | .greatest => answer (pick fun x => p x ∧ ∀ y, p y → -x ≤ -y)
  | .size => [(pick fun n => (Ask.count p).valid (some n)).map fun n => (n : Rat)]
  | .possible => [some (if ∃ x, p x then 1 else 0)]
  | .necessary => [some (if ∀ x, p x then 1 else 0)]
  | .above q => answer (q.bind fun r => pick fun x =>
      (p x ∧ r ≤ (x : Rat)) ∧ ∀ y, p y ∧ r ≤ (y : Rat) → x ≤ y)
  | .below q => answer (q.bind fun r => pick fun x =>
      (p x ∧ (x : Rat) ≤ r) ∧ ∀ y, p y ∧ (y : Rat) ≤ r → -x ≤ -y)
  | .among qs => qs.map fun q => (integer q).bind fun x =>
      if p x then some (x : Rat) else none

def Query.eval (e : Region) : Query → List (Option Rat)
  | .least => answer (IntProjection.least e)
  | .greatest => answer (IntProjection.greatest e)
  | .size => [(Region.amount e.runs).map fun n => (n : Rat)]
  | .possible => [some (if e.runs.isEmpty then 0 else 1)]
  | .necessary => [some (if e.exclude.runs.isEmpty then 1 else 0)]
  | .above q => answer (q.bind fun r => IntProjection.least (e.meet (.le (-1) (-r.ceil))))
  | .below q => answer (q.bind fun r => IntProjection.greatest (e.meet (.le 1 r.floor)))
  | .among qs => qs.map fun q => (integer q).bind fun x =>
      if e.test x then some (x : Rat) else none

private theorem test_exact (e : Region) (x : Int) : e.test x = true ↔ e.holds x := by
  induction e generalizing x <;> simp_all [Region.test,Region.holds,← Bool.not_eq_true]

theorem Query.exact (e : Region) (q : Query) : q.read e.holds = q.eval e := by
  classical
  cases q with
  | least => exact congrArg answer (identify _ _ (least_iff e))
  | greatest => exact congrArg answer (identify _ _ (greatest_iff e))
  | size =>
    have h := finite_size _ _ (Region.counted e.runs e.normalized.1 _ rfl)
    simp only [read,eval,e.normalized.2,h]
  | possible => simp only [read,eval,possible_iff,ite_not]
  | necessary =>
    simp only [read,eval,possible_iff,Region.holds]
    by_cases h : ∀ x, e.holds x
    · simp [h]
    · simp [h]
  | above q =>
    cases q with
    | none => rfl
    | some r =>
      have h := identify _ _ (least_iff (e.meet (.le (-1) (-r.ceil))))
      simp only [Region.holds,Int.neg_mul,Int.one_mul,Int.neg_le_neg_iff,Rat.ceil_le_iff] at h
      exact congrArg answer h
  | below q =>
    cases q with
    | none => rfl
    | some r =>
      have h := identify _ _ (greatest_iff (e.meet (.le 1 r.floor)))
      simp only [Region.holds,Int.one_mul,Rat.le_floor_iff] at h
      exact congrArg answer h
  | among qs => simp only [read,eval,test_exact]

noncomputable def reading (p : Option Formula) (qs : List Query) : List (Option Rat) :=
  p.toList.flatMap fun f => qs.flatMap (Query.read f.feasible)

def solve (p : Option Formula) (qs : List Query) : List (Option Rat) :=
  p.toList.flatMap fun f => qs.flatMap (Query.eval f.project)

theorem exact (p : Option Formula) (qs : List Query) : reading p qs = solve p qs := by
  have h (f : Formula) : Query.read f.feasible = Query.eval f.project := by
    rw [← projection]
    exact funext (Query.exact _)
  simp only [reading,solve,h]

end Problema.IntProjection

namespace Problema.Standard.Projections

structure Input where
  formula : Option IntProjection.Formula
  queries : List IntProjection.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (IntProjection.reading i.formula i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (IntProjection.solve i.formula i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (IntProjection.exact i.formula i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Projections
