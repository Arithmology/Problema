import Problema.Standard

namespace Problema.Nonlinear

abbrev Point := Int × Int

/-- On the line m u + v = t there is exactly one second coordinate for each u. -/
def point (m t u : Int) : Point := (u, t-m*u)

structure Conic where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

def Conic.holds (q : Conic) (p : Point) :=
  q.a*p.1*p.1 + q.b*p.1*p.2 + q.c*p.2*p.2 + q.d*p.1 + q.e*p.2 = q.f

structure Poly where
  a : Int
  b : Int
  c : Int

def Poly.holds (p : Poly) := quadratic p.a p.b p.c

def Conic.restrict (q : Conic) (m t : Int) : Poly :=
  ⟨q.a - m*q.b + m*m*q.c, t*q.b - 2*m*t*q.c + q.d - m*q.e, t*t*q.c + t*q.e - q.f⟩

theorem substitution (q : Conic) (m t u : Int) :
    (q.restrict m t).holds u ↔ q.holds (point m t u) := by
  simp only [Poly.holds,quadratic,Conic.restrict,Conic.holds,point]
  grind

def Poly.roots (p : Poly) := (Quadratic.finite p.a p.b p.c).values

private theorem roots_iff (p : Poly) (h : ¬ (p.a = 0 ∧ p.b = 0 ∧ p.c = 0)) (u : Int) :
    u ∈ p.roots ↔ p.holds u := by
  rw [Poly.roots,Domain.mem,Poly.holds,Quadratic.exact,Quadratic.space,ite_eq_right h]
  rfl

/-- Skip identities. A single nonidentity equation bounds the search by two
    integers, including in the linear and inconsistent constant cases. -/
def intersect : List Poly → Option (List Int)
  | [] => none
  | p :: ps =>
    if p.a = 0 ∧ p.b = 0 ∧ p.c = 0 then intersect ps
    else some (p.roots.filter fun u => ps.all fun q => decide (q.a*u*u + q.b*u + q.c = 0))

theorem intersect_exact (ps : List Poly) (u : Int) :
    (match intersect ps with | none => True | some xs => u ∈ xs) ↔
      ∀ p ∈ ps, p.holds u := by
  induction ps with
  | nil => simp [intersect]
  | cons p ps ih =>
    rw [intersect,List.forall_mem_cons]
    by_cases h : p.a = 0 ∧ p.b = 0 ∧ p.c = 0
    · rw [ite_eq_left h, ih]
      simp only [Poly.holds,quadratic,h.1,h.2.1,h.2.2,Int.zero_mul,Int.zero_add,true_and]
    · rw [ite_eq_right h]
      simp only [List.mem_filter,roots_iff p h,List.all_eq_true,decide_eq_true_eq]
      rfl

def gather (m : Int) (qs : List Conic) : List Int → Option (List Point)
  | [] => some []
  | t :: ts => do
    let us ← intersect (qs.map fun q => q.restrict m t)
    let rest ← gather m qs ts
    return us.map (point m t) ++ rest

def covered (m : Int) (qs : List Conic) (ts : List Int) (p : Point) :=
  m*p.1 + p.2 ∈ ts ∧ ∀ q ∈ qs, q.holds p

/-- Failure to enumerate means that a whole line survives. In particular
    there is a solution for every integer first coordinate. -/
theorem gather_exact (m : Int) (qs : List Conic) (ts : List Int) :
    match gather m qs ts with
    | none => ∀ u, ∃ v, covered m qs ts (u,v)
    | some xs => ∀ p, p ∈ xs ↔ covered m qs ts p := by
  induction ts with
  | nil => simp [gather,covered]
  | cons t ts ih =>
    have step := intersect_exact (qs.map fun q => q.restrict m t)
    simp only [List.forall_mem_map,substitution] at step
    rw [gather]
    cases h : intersect (qs.map fun q => q.restrict m t) with
    | none =>
      rw [h] at step
      intro u
      exact ⟨t-m*u, List.mem_cons.mpr (.inl (by dsimp; omega)), (step u).mp trivial⟩
    | some us =>
      rw [h] at step
      cases g : gather m qs ts with
      | none =>
        rw [g] at ih
        intro u
        obtain ⟨v,hv,hq⟩ := ih u
        exact ⟨v,List.mem_cons.mpr (.inr hv),hq⟩
      | some rest =>
        rw [g] at ih
        rintro ⟨u,v⟩
        change (u,v) ∈ us.map (point m t) ++ rest ↔ _
        simp only [List.mem_append,List.mem_map,ih,covered,List.mem_cons]
        constructor
        · rintro (⟨x,hx,he⟩ | ⟨ht,hq⟩)
          · simp only [point,Prod.mk.injEq] at he
            obtain ⟨rfl,rfl⟩ := he
            exact ⟨.inl (by omega),(step x).mp hx⟩
          · exact ⟨.inr ht,hq⟩
        · rintro ⟨ht | ht,hq⟩
          · have eq : point m t u = (u,v) := by exact Prod.ext rfl (show t-m*u = v by omega)
            exact .inl ⟨u,(step u).mpr (eq ▸ hq),eq⟩
          · exact .inr ⟨ht,hq⟩

inductive Level where
  | line (t : Int)
  | split (b c : Int)

def Level.holds : Level → Int → Prop
  | .line t, z => z = t
  | .split b c, z => z*z + b*z = c

def Level.values : Level → List Int
  | .line t => [t]
  | .split b c => Poly.roots ⟨1,b,-c⟩

theorem levels_iff (l : Level) (z : Int) : z ∈ l.values ↔ l.holds z := by
  cases l with
  | line => simp [Level.values,Level.holds]
  | split b c =>
    rw [Level.values,roots_iff _ (by simp),Level.holds]
    simp only [Poly.holds,quadratic,Int.one_mul]
    omega

structure System where
  m : Int
  level : Level
  rows : List Conic

/-- The source predicate quantifies over unrestricted integer pairs. -/
def System.holds (s : System) (p : Point) :=
  s.level.holds (s.m*p.1 + p.2) ∧ ∀ q ∈ s.rows, q.holds p

def before (p q : Point) : Bool := decide (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2)

/-- A finite answer is the increasing list of all distinct pairs. -/
def Represents (s : System) (xs : List Point) :=
  xs.Nodup ∧ xs.Pairwise (fun p q => before p q = true) ∧ ∀ p, p ∈ xs ↔ s.holds p

theorem unique (s : System) {xs ys : List Point} (x : Represents s xs) (y : Represents s ys) :
    xs = ys := by
  apply List.Perm.eq_of_pairwise _ x.2.1 y.2.1
  · exact (List.perm_ext_iff_of_nodup x.1 y.1).mpr fun p => (x.2.2 p).trans (y.2.2 p).symm
  · intro p q _ _
    simp only [before,decide_eq_true_eq]
    intro h k
    exact Prod.ext (by omega) (by omega)

private def insert (p : Point) : List Point → List Point
  | [] => [p]
  | q :: qs =>
    if p = q then q :: qs
    else if before p q then p :: q :: qs
    else q :: insert p qs

private theorem mem_insert (p r : Point) (xs : List Point) :
    r ∈ insert p xs ↔ r = p ∨ r ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons q qs ih =>
    rw [insert]
    split
    · rename_i h; simp [h]
    · split <;> simp only [List.mem_cons,ih] <;> grind

private theorem ordered (xs : List Point) :
    (xs.foldr insert []).Pairwise (fun p q => before p q = true) := by
  suffices ∀ p ys, ys.Pairwise (fun p q => before p q = true) →
      (insert p ys).Pairwise (fun p q => before p q = true) by
    induction xs with
    | nil => simp
    | cons x xs ih => exact this x _ ih
  intro p ys h
  induction ys with
  | nil => simp [insert]
  | cons q qs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp h
    rw [insert]
    split
    · exact h
    · rename_i ne
      split
      · rename_i lt
        refine List.pairwise_cons.mpr ⟨?_,h⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact lt
        · have := le r hr
          simp only [before,decide_eq_true_eq] at lt this ⊢
          omega
      · rename_i ge
        refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
        intro r hr
        rcases (mem_insert p r qs).mp hr with rfl | hr
        · simp only [before,decide_eq_true_eq] at ge ⊢
          have : r.1 ≠ q.1 ∨ r.2 ≠ q.2 := by grind
          omega
        · exact le r hr

private theorem mem_ordered (p : Point) (xs : List Point) :
    p ∈ xs.foldr insert [] ↔ p ∈ xs := by
  induction xs <;> simp_all [mem_insert]

def System.enumerate (s : System) :=
  (gather s.m s.rows s.level.values).map fun xs => xs.foldr insert []

theorem enumeration (s : System) :
    match s.enumerate with
    | some xs => Represents s xs
    | none => ∀ u, ∃ v, s.holds (u,v) := by
  have g := gather_exact s.m s.rows s.level.values
  simp only [covered,levels_iff] at g
  unfold System.enumerate
  cases h : gather s.m s.rows s.level.values with
  | none => rw [h] at g; exact g
  | some xs =>
    rw [h] at g
    refine ⟨(ordered xs).imp ?_,ordered xs,?_⟩
    · intro p q hpq h
      simp [before,h] at hpq
    · intro p
      rw [mem_ordered]
      exact g p

theorem infinite_iff (s : System) :
    s.enumerate = none ↔ ∀ xs : List Point, ∃ p ∉ xs, s.holds p := by
  have h := enumeration s
  cases e : s.enumerate with
  | none =>
    rw [e] at h
    refine ⟨fun _ xs => ?_,fun _ => rfl⟩
    let us := 0 :: xs.map Prod.fst
    let m := us.max (by simp [us])
    obtain ⟨v,hv⟩ := h (m+1)
    refine ⟨(m+1,v),fun hv' => ?_,hv⟩
    have mem : m+1 ∈ us := List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,hv',rfl⟩))
    have le : m+1 ≤ m := List.le_max_of_mem mem
    omega
  | some xs =>
    rw [e] at h
    refine ⟨by simp,fun k => ?_⟩
    obtain ⟨p,hp,hs⟩ := k xs
    exact absurd ((h.2.2 p).mpr hs) hp

open Classical in
noncomputable def System.points (s : System) :=
  if h : ∃ xs, Represents s xs then some (Classical.choose h) else none

theorem points_exact (s : System) : s.points = s.enumerate := by
  have h := enumeration s
  unfold System.points
  split
  · rename_i hx
    have spec := Classical.choose_spec hx
    cases e : s.enumerate with
    | none =>
      obtain ⟨p,hp,hs⟩ := (infinite_iff s).mp e (Classical.choose hx)
      exact absurd ((spec.2.2 p).mpr hs) hp
    | some xs => rw [e] at h; exact congrArg some (unique s spec h)
  · rename_i hn
    cases e : s.enumerate with
    | none => rfl
    | some xs => rw [e] at h; exact absurd ⟨xs,h⟩ hn

abbrev Column := List (Option Rat)

def integral (x : Option Rat) : Option Int := do
  let r ← x
  if r.den = 1 then some r.num else none

def row (xs : Column) : Option Conic := do
  let [a,b,c,d,e,f] ← xs.mapM integral | none
  return ⟨a,b,c,d,e,f⟩

def system (level : Column) (rows : List Column) : Option System := do
  let qs ← rows.mapM row
  match ← level.mapM integral with
  | [m,t] => some ⟨m,.line t,qs⟩
  | [m,b,c] => some ⟨m,.split b c,qs⟩
  | _ => none

inductive Query where
  | project (a b c : Option Rat)
  | pairs
  | infinite
  | contains (u v : Option Rat)

instance (s : System) (p : Point) : Decidable (s.holds p) := by
  unfold System.holds Conic.holds
  cases s.level <;> unfold Level.holds <;> infer_instance

/-- Projections and pair counts require a finite system. Membership and
    infinitude are meaningful even if one of the conics contains a line. -/
def answers (s : System) (points : Option (List Point)) : Query → List (Option Rat)
  | .project a b c => (points.getD []).map fun p => do
      return (← a)*p.1 + (← b)*p.2 + (← c)
  | .pairs => [points.map fun ps => (ps.length : Rat)]
  | .infinite => [some (if points.isNone then 1 else 0)]
  | .contains u v => [do
      let p := (← integral u, ← integral v)
      return if s.holds p then 1 else 0]

theorem projection_iff (s : System) (a b c z : Rat) (h : s.enumerate ≠ none) :
    some z ∈ answers s s.enumerate (.project (some a) (some b) (some c)) ↔
      ∃ p : Point, s.holds p ∧ a*p.1 + b*p.2 + c = z := by
  have spec := enumeration s
  cases e : s.enumerate with
  | none => contradiction
  | some xs =>
    rw [e] at spec
    simp [answers,spec.2.2]

noncomputable def reading (level : Column) (rows : List Column) (qs : List Query) :=
  (system level rows).toList.flatMap fun s => qs.flatMap (answers s s.points)

def solve (level : Column) (rows : List Column) (qs : List Query) :=
  (system level rows).toList.flatMap fun s => qs.flatMap (answers s s.enumerate)

theorem exact (level : Column) (rows : List Column) (qs : List Query) :
    reading level rows qs = solve level rows qs := by
  simp only [reading,solve,points_exact]

end Problema.Nonlinear

namespace Problema.Standard.NonlinearSystems

structure Input where
  level : Nonlinear.Column
  rows : List Nonlinear.Column
  queries : List Nonlinear.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Nonlinear.reading i.level i.rows i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Nonlinear.solve i.level i.rows i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Nonlinear.exact i.level i.rows i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.NonlinearSystems
