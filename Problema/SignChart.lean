import Problema.Standard

namespace Problema.SignChart

open Lean.Grind Std

/-- Rational coordinates on any ordered field. Only their order and zero
    matter, so the usual embedding can also be replaced by a rescaling. -/
structure Axis (R : Type) [Field R] [LT R] where
  put : Rat → R
  zero : put 0 = 0
  lt : ∀ a b, put a < put b ↔ a < b

abbrev Factors := List (Rat × Nat)

inductive Formula where
  | line
  | cut (op : Fraction.Test) (r : Rat)
  | ratio (op : Fraction.Test) (c : Rat) (num den : Factors)
  | both (p q : Formula)
  | either (p q : Formula)
  | complement (p : Formula)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def product (a : Axis R) (x : R) : Factors → R
  | [] => 1
  | (r,n)::rs => (x - a.put r) ^ n * product a x rs

def relation (x : R) : Fraction.Test → Prop
  | .lt => x < 0
  | .le => x ≤ 0
  | .eq => x = 0
  | .ne => x ≠ 0
  | .ge => 0 ≤ x
  | .gt => 0 < x

/-- Direct interpretation by field arithmetic. A pole makes the atomic
    comparison false even at a common root of both products. -/
def holds (a : Axis R) (x : R) : Formula → Prop
  | .line => True
  | .cut op r => relation (x - a.put r) op
  | .ratio op c u v => product a x v ≠ 0 ∧
      relation (a.put c * product a x u / product a x v) op
  | .both p q => holds a x p ∧ holds a x q
  | .either p q => holds a x p ∨ holds a x q
  | .complement p => ¬ holds a x p

def cuts : Formula → List Rat
  | .line => []
  | .cut _ r => [r]
  | .ratio _ _ u v => u.map Prod.fst ++ v.map Prod.fst
  | .both p q | .either p q => cuts p ++ cuts q
  | .complement p => cuts p

abbrev Site := Rat → Ordering

def point (x : Rat) : Site := fun r =>
  if x < r then .lt else if r < x then .gt else .eq

private def times : Ordering → Ordering → Ordering
  | .eq, _ | _, .eq => .eq
  | .gt, s => s
  | .lt, .gt => .lt
  | .lt, .lt => .gt

private def raise (s : Ordering) (n : Nat) : Ordering :=
  if n = 0 then .gt else if s == .eq then .eq else if n % 2 = 0 then .gt else s

private def sign (s : Site) : Factors → Ordering
  | [] => .gt
  | (r,n)::rs => times (raise (s r) n) (sign s rs)

private def accepts (s : Ordering) : Fraction.Test → Bool
  | .lt => s == .lt
  | .le => s != .gt
  | .eq => s == .eq
  | .ne => s != .eq
  | .ge => s != .lt
  | .gt => s == .gt

def check (s : Site) : Formula → Bool
  | .line => true
  | .cut op r => accepts (s r) op
  | .ratio op c u v =>
    let d := sign s v
    d != .eq && accepts (times (times (point c 0) (sign s u)) d) op
  | .both p q => check s p && check s q
  | .either p q => check s p || check s q
  | .complement p => !check s p

def describes (x : R) : Ordering → Prop
  | .lt => x < 0
  | .eq => x = 0
  | .gt => 0 < x

private theorem multiply {x y : R} {s t : Ordering}
    (h : describes x s) (k : describes y t) : describes (x*y) (times s t) := by
  cases s <;> cases t <;> simp only [times,describes] at *
  · exact OrderedRing.mul_pos_of_neg_of_neg h k
  · rw [k,Semiring.mul_zero]
  · exact OrderedRing.mul_neg_of_neg_of_pos h k
  · rw [h,Semiring.zero_mul]
  · rw [h,Semiring.zero_mul]
  · rw [h,Semiring.zero_mul]
  · exact OrderedRing.mul_neg_of_pos_of_neg h k
  · rw [k,Semiring.mul_zero]
  · exact OrderedRing.mul_pos h k

private theorem power {x : R} {s : Ordering} (h : describes x s) (n : Nat) :
    describes (x ^ n) (raise s n) := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih =>
    have step : raise s (n+1) = times (raise s n) s := by
      cases s <;> by_cases hz : n = 0 <;> by_cases he : n%2 = 0 <;>
        simp [raise,times,hz,he,show (n+1)%2 = 0 ↔ ¬n%2 = 0 by omega]
    rw [step,Semiring.pow_succ]
    exact multiply ih h

private theorem divide {x y : R} {s t : Ordering}
    (h : describes x s) (k : describes y t) : describes (x/y) (times s t) := by
  rw [Field.div_eq_mul_inv]
  apply multiply h
  cases t <;> simp only [describes,Field.IsOrdered.inv_pos_iff,
    Field.inv_eq_zero_iff,Field.IsOrdered.inv_neg_iff] <;> exact k

private theorem accepts_iff {x : R} {s : Ordering} (h : describes x s) (op : Fraction.Test) :
    accepts s op = true ↔ relation x op := by
  cases s <;> cases op <;> simp [accepts,describes,relation] at * <;> grind

private theorem point_exact (a : Axis R) (x r : Rat) :
    describes (a.put x - a.put r) (point x r) := by
  have := a.lt x r
  have := a.lt r x
  unfold point
  split
  · change _ < 0
    grind
  · split
    · exact OrderedAdd.sub_pos_iff.mpr (by grind)
    · change _ = 0
      grind

private theorem sign_exact (a : Axis R) (x : R) (s : Site) (rs : Factors)
    (h : ∀ r ∈ rs.map Prod.fst, describes (x - a.put r) (s r)) :
    describes (product a x rs) (sign s rs) := by
  induction rs with
  | nil => exact OrderedRing.zero_lt_one
  | cons p rs ih =>
    simp only [List.map_cons,List.forall_mem_cons] at h
    exact multiply (power h.1 p.2) (ih h.2)

/-- The site can represent a point or an entire open interval. -/
theorem check_exact (a : Axis R) (x : R) (s : Site) (f : Formula)
    (h : ∀ r ∈ cuts f, describes (x - a.put r) (s r)) :
    check s f = true ↔ holds a x f := by
  induction f with
  | line => simp [check,holds]
  | cut op r => exact accepts_iff (h r (by simp [cuts])) op
  | ratio op c u v =>
    simp only [cuts,List.forall_mem_append] at h
    have hc := point_exact a c 0
    rw [a.zero,show a.put c - 0 = a.put c by grind] at hc
    have hd := sign_exact a x s v h.2
    rw [check,Bool.and_eq_true,holds]
    exact and_congr (accepts_iff hd .ne)
      (accepts_iff (divide (multiply hc (sign_exact a x s u h.1)) hd) op)
  | both p q hp hq | either p q hp hq =>
    simp only [cuts,List.forall_mem_append] at h
    simp [check,holds,hp h.1,hq h.2]
  | complement p ih => simp [check,holds,← ih h]

/-- Search from the left for an infimum, from the right for a supremum. -/
def before {α : Type} [LT α] (rev : Bool) (x y : α) : Prop :=
  if rev then y < x else x < y

def tail (rev : Bool) : Site := fun _ => if rev then .gt else .lt

/-- Sign of z-r just beyond t, up to the next distinct cut. -/
def beyond (rev : Bool) (t : Rat) : Site := fun r =>
  if rev then (if r < t then .gt else .lt) else (if t < r then .lt else .gt)

def active (rev : Bool) (f : Formula) (t : Rat) :=
  check (point t) f || check (beyond rev t) f

private theorem trans {d : Bool} {x y z : R} (h : before d x y) (k : before d y z) :
    before d x z := by
  cases d <;> simp only [before,Bool.false_eq_true,↓reduceIte] at * <;> grind

private theorem extend (d : Bool) (x : R) : ∃ y, before d x y := by
  cases d
  · exact ⟨x+1,show x < x+1 by grind⟩
  · exact ⟨x-1,show x-1 < x by grind⟩

private theorem between {d : Bool} {x y : R} (h : before d x y) :
    ∃ z, before d x z ∧ before d z y := by
  have t : (2:R) ≠ 0 := by grind
  have := Field.div_mul_cancel (x:=x+y) t
  refine ⟨(x+y)/2,?_⟩
  cases d <;> simp [before] at * <;> grind

-- There is a representative before any given bound, still on the same
-- open interval. No Archimedean or rational-density assumption is needed.
private theorem near (a : Axis R) (d : Bool) (rs : List Rat) (lo : Option R)
    (b : R) (hb : ∀ l ∈ lo, before d l b) :
    ∃ x, before d x b ∧ (∀ l ∈ lo, before d l x) ∧
      ∀ r ∈ rs, (∀ l ∈ lo, before d l (a.put r)) → before d x (a.put r) := by
  classical
  induction rs generalizing b with
  | nil =>
    cases lo with
    | none =>
      obtain ⟨x,hx⟩ := extend (!d) b
      exact ⟨x,by cases d <;> exact hx,by simp,by simp⟩
    | some l =>
      obtain ⟨x,hx,hy⟩ := between (hb l rfl)
      exact ⟨x,hy,by simpa using hx,by simp⟩
  | cons r rs ih =>
    by_cases h : (∀ l ∈ lo, before d l (a.put r)) ∧ before d (a.put r) b
    · obtain ⟨x,hx,hl,hr⟩ := ih _ h.1
      exact ⟨x,trans hx h.2,hl,List.forall_mem_cons.mpr ⟨fun _ => hx,hr⟩⟩
    · obtain ⟨x,hx,hl,hr⟩ := ih _ hb
      refine ⟨x,hx,hl,List.forall_mem_cons.mpr ⟨fun hs => ?_,hr⟩⟩
      have hn : ¬before d (a.put r) b := fun he => h ⟨hs,he⟩
      cases d <;> simp [before] at hn hx ⊢ <;> grind

private theorem locate (a : Axis R) (d : Bool) (rs : List Rat) (x : R)
    (h : ∀ r ∈ rs, x ≠ a.put r) :
    (∀ r ∈ rs, before d x (a.put r)) ∨
    ∃ t ∈ rs, before d (a.put t) x ∧
      ∀ r ∈ rs, before d (a.put t) (a.put r) → before d x (a.put r) := by
  classical
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨ne,hn⟩ := List.forall_mem_cons.mp h
    by_cases lt : before d x (a.put r)
    · rcases ih hn with prev | ⟨t,mt,ht,hs⟩
      · exact .inl (List.forall_mem_cons.mpr ⟨lt,prev⟩)
      · exact .inr ⟨t,.tail _ mt,ht,List.forall_mem_cons.mpr ⟨fun _ => lt,hs⟩⟩
    · have hr : before d (a.put r) x := by cases d <;> simp [before] at lt ⊢ <;> grind
      right
      rcases ih hn with prev | ⟨t,mt,ht,hs⟩
      · exact ⟨r,.head _,hr,List.forall_mem_cons.mpr
          ⟨by cases d <;> simp [before] <;> grind,fun u hu _ => prev u hu⟩⟩
      · by_cases e : before d (a.put t) (a.put r)
        · exact ⟨r,.head _,hr,List.forall_mem_cons.mpr
            ⟨by cases d <;> simp [before] <;> grind,fun u hu hu' => hs u hu (trans e hu')⟩⟩
        · exact ⟨t,.tail _ mt,ht,List.forall_mem_cons.mpr ⟨fun h' => absurd h' e,hs⟩⟩

theorem at_point (a : Axis R) (f : Formula) (t : Rat) :
    check (point t) f = true ↔ holds a (a.put t) f :=
  check_exact a _ _ f (fun r _ => point_exact a t r)

theorem at_tail (a : Axis R) (d : Bool) (f : Formula) (x : R)
    (h : ∀ r ∈ cuts f, before d x (a.put r)) :
    check (tail d) f = true ↔ holds a x f := by
  apply check_exact
  intro r hr
  specialize h r hr
  cases d <;> simp [tail,before,describes] at * <;> grind

theorem on_interval (a : Axis R) (d : Bool) (f : Formula) (t : Rat) (x : R)
    (ht : before d (a.put t) x)
    (h : ∀ r ∈ cuts f, before d (a.put t) (a.put r) → before d x (a.put r)) :
    check (beyond d t) f = true ↔ holds a x f := by
  apply check_exact
  intro r hr
  specialize h r hr
  have := a.lt t r
  have := a.lt r t
  cases d <;> simp [before,beyond] at ht h ⊢ <;> split <;> simp [describes] <;> grind

/-- Exact elimination of a real variable under a strict bound. A cut
    contributes when the point or the adjacent open interval is feasible. -/
theorem below_bound (a : Axis R) (d : Bool) (f : Formula) (b : R) :
    (∃ x, holds a x f ∧ before d x b) ↔
    check (tail d) f = true ∨
      ∃ t ∈ (cuts f).filter (active d f), before d (a.put t) b := by
  classical
  constructor
  · rintro ⟨x,hx,hb⟩
    by_cases e : ∃ t ∈ cuts f, x = a.put t
    · obtain ⟨t,mt,rfl⟩ := e
      exact .inr ⟨t,List.mem_filter.mpr ⟨mt,(Bool.or_eq_true _ _).mpr
        (.inl ((at_point a f t).mpr hx))⟩,hb⟩
    · rcases locate a d (cuts f) x (by simpa using e) with h | ⟨t,mt,lt,h⟩
      · exact .inl ((at_tail a d f x h).mpr hx)
      · exact .inr ⟨t,List.mem_filter.mpr ⟨mt,(Bool.or_eq_true _ _).mpr
          (.inr ((on_interval a d f t x lt h).mpr hx))⟩,trans lt hb⟩
  · rintro (h | ⟨t,mt,hb⟩)
    · obtain ⟨x,hx,_,hr⟩ := near a d (cuts f) none b (by simp)
      exact ⟨x,(at_tail a d f x (fun r m => hr r m (by simp))).mp h,hx⟩
    · rcases (Bool.or_eq_true _ _).mp (List.mem_filter.mp mt).2 with e | e
      · exact ⟨a.put t,(at_point a f t).mp e,hb⟩
      · obtain ⟨x,hx,ht,hr⟩ := near a d (cuts f) (some (a.put t)) b (by simpa using hb)
        exact ⟨x,(on_interval a d f t x (ht _ rfl)
          (fun r m h => hr r m (by simpa using h))).mp e,hx⟩

def possible (f : Formula) : Bool :=
  check (tail false) f || (cuts f).any (active false f)

theorem possible_exact (a : Axis R) (f : Formula) :
    possible f = true ↔ ∃ x, holds a x f := by
  rw [possible,Bool.or_eq_true,List.any_eq_true]
  constructor
  · intro h
    suffices ∃ b, ∃ x, holds a x f ∧ before false x b by
      obtain ⟨_,x,hx,_⟩ := this
      exact ⟨x,hx⟩
    rcases h with h | ⟨t,mt,ht⟩
    · exact ⟨0,(below_bound a false f _).mpr (.inl h)⟩
    · obtain ⟨b,hb⟩ := extend false (a.put t)
      exact ⟨b,(below_bound a false f _).mpr (.inr ⟨t,List.mem_filter.mpr ⟨mt,ht⟩,hb⟩)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨b,hb⟩ := extend false x
    rcases (below_bound a false f b).mp ⟨x,hx,hb⟩ with h | ⟨t,mt,_⟩
    · exact .inl h
    · exact .inr ⟨t,List.mem_filter.mp mt⟩

private def first (d : Bool) : List Rat → Option Rat
  | [] => none
  | t::ts => match first d ts with
    | none => some t
    | some u => some (if (if d then u < t else t < u) then t else u)

private theorem first_exact (a : Axis R) (d : Bool) (ts : List Rat) (b : R) :
    (∃ t ∈ ts, before d (a.put t) b) ↔ ∃ t, first d ts = some t ∧ before d (a.put t) b := by
  induction ts with
  | nil => simp [first]
  | cons t ts ih =>
    simp only [List.mem_cons,or_and_right, _root_.exists_or,exists_eq_left,ih,first]
    cases first d ts with
    | none => simp
    | some u =>
      have := a.lt t u
      have := a.lt u t
      cases d <;> simp [before] <;> split <;> grind

def endpoint (d : Bool) (f : Formula) : Option Rat :=
  if check (tail d) f then none else first d ((cuts f).filter (active d f))

/-- The strict upper cut of an infimum (dually the strict lower cut
    of a supremum). This excludes empty and unbounded results. -/
def Boundary (a : Axis R) (d : Bool) (f : Formula) (z : R) : Prop :=
  ∀ b, before d z b ↔ ∃ x, holds a x f ∧ before d x b

theorem endpoint_exact (a : Axis R) (d : Bool) (f : Formula) (z : R) :
    (endpoint d f).map a.put = some z ↔ Boundary a d f z := by
  simp only [Boundary,below_bound,first_exact,endpoint]
  split
  · rename_i h
    simp only [h,true_or,iff_true,Option.map_none,reduceCtorEq]
    exact ⟨False.elim,fun k => by specialize k z; cases d <;> exact Preorder.lt_irrefl z k⟩
  · rename_i h
    simp only [h,Bool.false_eq_true,false_or]
    cases first d ((cuts f).filter (active d f)) with
    | none =>
      simp only [Option.map_none,reduceCtorEq,false_and,exists_false,iff_false]
      obtain ⟨b,hb⟩ := extend d z
      exact ⟨False.elim,fun k => k b hb⟩
    | some t =>
      simp only [Option.map_some,Option.some.injEq,exists_eq_left']
      constructor
      · rintro rfl b
        rfl
      · intro k
        have := k z
        have := k (a.put t)
        cases d <;> simp only [before,Bool.false_eq_true,↓reduceIte] at * <;> grind

inductive Request where
  | possible
  | every
  | edge (rev attained : Bool)

private def flag (v : Bool) : Rat := if v then 1 else 0

def answer (p q : Formula) : Request → Option Rat
  | .possible => some (flag (possible (.both q p)))
  | .every => some (flag (!possible (.both q (.complement p))))
  | .edge d closed =>
    let f := Formula.both q p
    (endpoint d f).filter fun t => !closed || check (point t) f

private noncomputable def selectRat (p : Rat → Prop) : Option Rat := by
  classical
  exact if h : ∃ t, p t then some h.choose else none

private theorem select_exact {p : Rat → Prop} {v : Option Rat}
    (h : ∀ t, v = some t ↔ p t) : selectRat p = v := by
  classical
  unfold selectRat
  split
  · rename_i he
    exact ((h _).mpr he.choose_spec).symm
  · rename_i he
    cases v with
    | none => rfl
    | some t => exact absurd ⟨t,(h t).mp rfl⟩ he

/-- All quantifiers range over the whole field, including the universal
    query on an empty region. Extrema additionally require membership. -/
noncomputable def interpret (a : Axis R) (p q : Formula) (k : Request) : Option Rat := by
  classical
  exact match k with
  | .possible => some (if ∃ x, holds a x q ∧ holds a x p then 1 else 0)
  | .every => some (if ∀ x, holds a x q → holds a x p then 1 else 0)
  | .edge d closed => selectRat fun t =>
    Boundary a d (.both q p) (a.put t) ∧ (closed = true → holds a (a.put t) (.both q p))

theorem interpret_exact (a : Axis R) (p q : Formula) (k : Request) :
    interpret a p q k = answer p q k := by
  classical
  cases k with
  | possible =>
    simp only [interpret,answer,flag,possible_exact a,holds]
  | every =>
    have h : (!possible (.both q (.complement p))) = true ↔ ∀ x, holds a x q → holds a x p := by
      rw [Bool.not_eq_true',← Bool.not_eq_true,possible_exact a]
      simp [holds]
    simp only [interpret,answer,flag,h]
  | edge d closed =>
    apply select_exact
    intro t
    have inj : Function.Injective a.put := by
      intro r s e
      have := a.lt r s
      have := a.lt s r
      grind
    simp only [answer,Option.filter_eq_some_iff,← endpoint_exact,Option.map_eq_some_iff,
      inj.eq_iff,exists_eq_right,Bool.or_eq_true,at_point a]
    cases closed <;> simp

/-- Partial coefficients are strict throughout the predicate or region. -/
def cut (op : Fraction.Test) (r : Option Rat) := r.map (Formula.cut op)

abbrev Roots := List (Option Rat × Nat)

def roots (rs : Roots) : Option Factors := rs.mapM fun (r,n) => r.map (·,n)

def ratio (op : Fraction.Test) (c : Option Rat) (num den : Roots) : Option Formula := do
  return .ratio op (← c) (← roots num) (← roots den)

def both (p q : Option Formula) : Option Formula := do return .both (← p) (← q)
def either (p q : Option Formula) : Option Formula := do return .either (← p) (← q)
def complement (p : Option Formula) := p.map Formula.complement

abbrev Query := Request × Option Formula

def solve (p : Option Formula) (qs : List Query) :=
  qs.map fun (k,q) => do answer (← p) (← q) k

noncomputable def semantics (a : Axis R) (p : Option Formula) (qs : List Query) :=
  qs.map fun (k,q) => do interpret a (← p) (← q) k

theorem field_exact (a : Axis R) (p : Option Formula) (qs : List Query) :
    semantics a p qs = solve p qs := by
  simp only [semantics,solve,interpret_exact]

noncomputable def reading := semantics (R := Rat) ⟨id,rfl,fun _ _ => Iff.rfl⟩

theorem exact (p : Option Formula) (qs : List Query) : reading p qs = solve p qs :=
  field_exact _ p qs

end Problema.SignChart

namespace Problema.Standard.SignCharts

structure Input where
  predicate : Option SignChart.Formula
  queries : List SignChart.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (SignChart.reading i.predicate i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (SignChart.solve i.predicate i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (SignChart.exact i.predicate i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.SignCharts
