import Problema.Standard

namespace Problema.Piecewise

open Lean.Grind Std

/-- An ordered copy of the rationals. The solution theorem works over any
    ordered field with this embedding, without assuming the input is rational. -/
structure Embedding (F : Type) [Field F] [LE F] where
  q : Rat → F
  zero : q 0 = 0
  add : ∀ a b, q (a+b) = q a + q b
  mul : ∀ a b, q (a*b) = q a * q b
  le : ∀ a b, q a ≤ q b ↔ a ≤ b

def rational : Embedding Rat := ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

variable {F : Type} [Field F] [LE F] [IsLinearOrder F] [DecidableLE F]

omit [DecidableLE F] in
private theorem Embedding.inj (e : Embedding F) {a b : Rat} (h : e.q a = e.q b) : a = b :=
  Rat.le_antisymm ((e.le a b).mp (Std.le_of_eq h)) ((e.le b a).mp (Std.le_of_eq h.symm))

omit [IsLinearOrder F] [DecidableLE F] in
private theorem Embedding.neg (e : Embedding F) (a : Rat) : e.q (-a) = -e.q a := by
  have t := e.add a (-a)
  rw [Rat.add_neg_cancel, e.zero] at t
  grind

/-- Continuous broken line through (center, 0), with arbitrary slopes. -/
structure Knot where
  center : Rat
  left : Rat
  right : Rat

def Knot.absolute (w c : Rat) : Knot := ⟨c,-w,w⟩

def Knot.atPoint (k : Knot) (e : Embedding F) (x : F) :=
  (if x ≤ e.q k.center then e.q k.left else e.q k.right) * (x - e.q k.center)

theorem absolute_value (w c : Rat) (e : Embedding F) (x : F) [LT F] [LawfulOrderLT F]
    [OrderedRing F] :
    (Knot.absolute w c).atPoint e x =
      e.q w * (if 0 ≤ x - e.q c then x - e.q c else -(x - e.q c)) := by
  simp only [Knot.absolute,Knot.atPoint,e.neg,OrderedAdd.sub_nonneg_iff]
  split <;> split <;> grind

structure Line where
  slope : Rat
  offset : Rat

def Line.eval (l : Line) (e : Embedding F) (x : F) := e.q l.slope * x + e.q l.offset

def value (l : Line) (ks : List Knot) (e : Embedding F) (x : F) :=
  l.eval e x + (ks.map fun k => k.atPoint e x).sum

/-- Closed intervals. Missing bounds are infinite. A knot belongs to both
    adjacent intervals, since its two branches agree there. -/
structure Cell where
  lo : Option Rat
  hi : Option Rat

def Cell.has (c : Cell) (e : Embedding F) (x : F) : Prop :=
  (∀ a, c.lo = some a → e.q a ≤ x) ∧ (∀ b, c.hi = some b → x ≤ e.q b)

def Cell.wide (c : Cell) : Prop := ∀ a b, c.lo = some a → c.hi = some b → a < b

def Cell.rightOf (c : Cell) (t : Rat) := c.lo.any fun a => decide (t ≤ a)
def Cell.leftOf (c : Cell) (t : Rat) := c.hi.any fun b => decide (b ≤ t)
def Cell.separated (c : Cell) (t : Rat) : Prop := c.rightOf t ∨ c.leftOf t

def Cell.cut (c : Cell) (t : Rat) : List Cell :=
  if c.rightOf t || c.leftOf t then [c] else [⟨c.lo,some t⟩,⟨some t,c.hi⟩]

def partition : List Knot → List Cell
  | [] => [⟨none,none⟩]
  | k::ks => (partition ks).flatMap (·.cut k.center)

omit [DecidableLE F] in
theorem covers (ks : List Knot) (e : Embedding F) (x : F) :
    ∃ c ∈ partition ks, c.has e x := by
  induction ks with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp [Cell.has]⟩
  | cons k ks ih =>
    obtain ⟨c,h,hx⟩ := ih
    rw [partition]
    suffices ∃ d ∈ c.cut k.center, d.has e x by
      obtain ⟨d,hd,dx⟩ := this
      exact ⟨d,List.mem_flatMap.mpr ⟨c,h,hd⟩,dx⟩
    rw [Cell.cut]
    split
    · exact ⟨_,List.mem_singleton_self _,hx⟩
    · rcases Std.le_total (a := x) (b := e.q k.center) with hl | hr
      · exact ⟨_,List.mem_cons_self, hx.1,by simpa using hl⟩
      · exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),by simpa using hr,hx.2⟩

theorem partition_valid (ks : List Knot) (c : Cell) (h : c ∈ partition ks) :
    c.wide ∧ ∀ k ∈ ks, c.separated k.center := by
  induction ks generalizing c with
  | nil => simp only [partition,List.mem_singleton] at h; simp [h,Cell.wide]
  | cons k ks ih =>
    obtain ⟨d,hd,hc⟩ := List.mem_flatMap.mp h
    obtain ⟨wide,sep⟩ := ih d hd
    rw [Cell.cut] at hc
    split at hc
    · rename_i hsep
      rw [List.mem_singleton] at hc
      subst c
      simpa only [List.forall_mem_cons,Cell.separated,Bool.or_eq_true] using
        And.intro wide (And.intro (Bool.or_eq_true _ _ |>.mp hsep) sep)
    · rename_i inside
      simp only [Cell.separated,Cell.rightOf,Cell.leftOf,Option.any_eq_true,
        Bool.or_eq_true,decide_eq_true_eq] at sep inside ⊢
      simp at hc
      rcases hc with rfl | rfl <;>
        simp only [Cell.wide,Option.some.injEq,List.forall_mem_cons] <;> grind

/-- Every finite cell endpoint was present in the input, even when
    redundant knots or repeated centers have zero net slope change. -/
theorem partition_bounds (ks : List Knot) (c : Cell) (h : c ∈ partition ks)
    (b : Rat) (hb : c.lo = some b ∨ c.hi = some b) : b ∈ ks.map Knot.center := by
  induction ks generalizing c with
  | nil => simp [partition] at h; simp [h] at hb
  | cons k ks ih =>
    obtain ⟨d,hd,hc⟩ := List.mem_flatMap.mp h
    rw [List.map_cons,List.mem_cons]
    by_cases same : b = k.center
    · exact .inl same
    · apply Or.inr
      apply ih d hd
      rw [Cell.cut] at hc
      split at hc <;> simp at hc <;> grind

private theorem Cell.pair (c : Cell) (h : c.wide) :
    ∃ a b : Rat, c.has rational a ∧ c.has rational b ∧ a < b := by
  obtain ⟨_ | a, _ | b⟩ := c
  · exact ⟨0,1,by simp [has],by simp [has],by decide⟩
  · exact ⟨b-1,b,by simp [has,rational]; grind,by simp [has,rational],by grind⟩
  · exact ⟨a,a+1,by simp [has,rational],by simp [has,rational]; grind,by grind⟩
  · have := h a b rfl rfl
    exact ⟨a,b,by simp [has,rational]; grind,by simp [has,rational]; grind,this⟩

def affine (c : Cell) (l : Line) : List Knot → Line
  | [] => l
  | k::ks =>
    let p := affine c l ks
    let m := if c.rightOf k.center then k.right else k.left
    ⟨p.slope + m, p.offset + m * -k.center⟩

private theorem branch (c : Cell) (k : Knot) (sep : c.separated k.center)
    (e : Embedding F) (x : F) (hx : c.has e x) :
    k.atPoint e x =
      e.q (if c.rightOf k.center then k.right else k.left) * (x - e.q k.center) := by
  unfold Knot.atPoint
  split
  · rename_i h
    split
    · rename_i hr
      obtain ⟨a,ha,ge⟩ := Option.any_eq_true _ _ |>.mp hr
      have := Std.le_trans ((e.le _ _).mpr (of_decide_eq_true ge)) (hx.1 a ha)
      rw [Std.le_antisymm h this]
      grind
    · rfl
  · rename_i h
    rw [ite_eq_left]
    refine sep.resolve_right fun hl => ?_
    obtain ⟨b,hb,le⟩ := Option.any_eq_true _ _ |>.mp hl
    exact h (Std.le_trans (hx.2 b hb) ((e.le _ _).mpr (of_decide_eq_true le)))

theorem linear_on_cell (l : Line) (ks : List Knot) (c : Cell)
    (sep : ∀ k ∈ ks, c.separated k.center) (e : Embedding F) (x : F) (hx : c.has e x) :
    (affine c l ks).eval e x = value l ks e x := by
  induction ks with
  | nil => simp only [affine,value,List.map_nil,List.sum_nil]; grind
  | cons k ks ih =>
    obtain ⟨h,hs⟩ := List.forall_mem_cons.mp sep
    have t := ih hs
    simp only [affine,Line.eval,value,List.map_cons,List.sum_cons,branch c k h e x hx,
      e.add,e.mul,e.neg] at t ⊢
    grind

inductive Section where
  | point (p : Rat)
  | flat (c : Cell)

def Section.has (e : Embedding F) (x : F) : Section → Prop
  | .point p => x = e.q p
  | .flat c => c.has e x

def Cell.test (c : Cell) (x : Rat) : Bool :=
  c.lo.all (· ≤ x) && c.hi.all (x ≤ ·)

omit [IsLinearOrder F] [DecidableLE F] in
private theorem Cell.test_iff (c : Cell) (e : Embedding F) (x : Rat) :
    c.test x ↔ c.has e (e.q x) := by
  simp [Cell.test,Cell.has,Option.all_eq_true,e.le]

def restrict (c : Cell) (l : Line) (t : Rat) : Option Section :=
  if l.slope = 0 then
    if l.offset = t then some (.flat c) else none
  else
    let p := (t - l.offset) / l.slope
    if c.test p then some (.point p) else none

omit [DecidableLE F] in
private theorem nonconstant (l : Line) (t : Rat) (h : l.slope ≠ 0) (e : Embedding F) (x : F) :
    l.eval e x = e.q t ↔ x = e.q ((t-l.offset)/l.slope) := by
  have nz : e.q l.slope ≠ 0 := fun he => h (e.inj (he.trans e.zero.symm))
  have sol := congrArg e.q (Rat.div_mul_cancel (a := t-l.offset) h)
  rw [e.mul,Rat.sub_eq_add_neg,e.add,e.neg] at sol
  unfold Line.eval
  constructor
  · intro hx
    have m : e.q l.slope * (x - e.q ((t-l.offset)/l.slope)) = 0 := by
      rw [Rat.sub_eq_add_neg t]
      grind
    have := (Field.of_mul_eq_zero m).resolve_left nz
    grind
  · rw [Rat.sub_eq_add_neg t]
    grind

omit [DecidableLE F] in
theorem restrict_exact (c : Cell) (l : Line) (t : Rat) (e : Embedding F) (x : F) :
    (∃ s, restrict c l t = some s ∧ s.has e x) ↔ c.has e x ∧ l.eval e x = e.q t := by
  rw [restrict]
  split
  · rename_i h
    have k : l.eval e x = e.q l.offset := by rw [Line.eval,h,e.zero]; grind
    rw [k]
    split
    · rename_i ho
      simp [Section.has,ho]
    · rename_i ho
      simp [show e.q l.offset ≠ e.q t from fun he => ho (e.inj he)]
  · rename_i h
    rw [nonconstant l t h]
    dsimp only
    split
    · rename_i inside
      have := (Cell.test_iff _ e _).mp inside
      simp [Section.has]
      grind
    · rename_i outside
      simp only [Cell.test_iff _ e] at outside
      simp
      grind

def decompose (l : Line) (ks : List Knot) (t : Rat) :=
  (partition ks).filterMap fun c => restrict c (affine c l ks) t

/-- Full solution set, including irrational points on flat segments. -/
theorem level_set (l : Line) (ks : List Knot) (t : Rat) (e : Embedding F) (x : F) :
    (∃ s ∈ decompose l ks t, s.has e x) ↔ value l ks e x = e.q t := by
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨c,hc,hr⟩ := List.mem_filterMap.mp hs
    obtain ⟨inside,eq⟩ := (restrict_exact c _ _ e x).mp ⟨s,hr,hx⟩
    rwa [linear_on_cell l ks c (partition_valid ks c hc).2 e x inside] at eq
  · intro eq
    obtain ⟨c,hc,inside⟩ := covers ks e x
    rw [← linear_on_cell l ks c (partition_valid ks c hc).2 e x inside] at eq
    obtain ⟨s,hr,hx⟩ := (restrict_exact c _ _ e x).mpr ⟨inside,eq⟩
    exact ⟨s,List.mem_filterMap.mpr ⟨c,hc,hr⟩,hx⟩

/-- The direct reading quantifies over the original function, without
    computing local slopes, intercepts or candidate quotients. -/
noncomputable def describe (c : Cell) (f : Rat → Rat) (t : Rat) : Option Section := by
  classical
  exact if ∀ x, c.has rational x → f x = t then some (.flat c)
    else if h : ∃ x, c.has rational x ∧ f x = t then some (.point h.choose)
    else none

private theorem describe_exact (c : Cell) (wide : c.wide) (f : Rat → Rat) (t : Rat)
    (l : Line) (agree : ∀ x, c.has rational x → l.eval rational x = f x) :
    describe c f t = restrict c l t := by
  have eq (x : Rat) : (∃ s, restrict c l t = some s ∧ s.has rational x) ↔
      c.has rational x ∧ f x = t := by
    rw [restrict_exact]
    change _ ∧ _ = t ↔ _
    exact and_congr_right (fun h => by rw [agree x h])
  obtain ⟨a,b,ha,hb,lt⟩ := c.pair wide
  cases h : restrict c l t with
  | none =>
    have empty : ¬ ∃ x, c.has rational x ∧ f x = t := by simp [← eq,h]
    have n : ¬ ∀ x, c.has rational x → f x = t := fun k => empty ⟨a,ha,k a ha⟩
    simp [describe,n,empty]
  | some s =>
    cases s with
    | flat d =>
      have hd : d = c := by unfold restrict at h; split at h <;> grind
      subst d
      have all : ∀ x, c.has rational x → f x = t :=
        fun x hx => ((eq x).mp ⟨_,h,hx⟩).2
      rw [describe,ite_eq_left all]
    | point p =>
      have only (x : Rat) : c.has rational x ∧ f x = t ↔ x = p := by
        rw [← eq,h]
        simp [Section.has,rational]
      have n : ¬ ∀ x, c.has rational x → f x = t := by
        intro both
        exact Rat.ne_of_lt lt (((only a).mp ⟨ha,both a ha⟩).trans
          ((only b).mp ⟨hb,both b hb⟩).symm)
      have found : ∃ x, c.has rational x ∧ f x = t := ⟨p,(only p).mpr rfl⟩
      rw [describe,ite_eq_right n,dite_eq_left found,(only _).mp found.choose_spec]

noncomputable def description (l : Line) (ks : List Knot) (t : Rat) :=
  (partition ks).filterMap fun c => describe c (value l ks rational) t

theorem description_exact (l : Line) (ks : List Knot) (t : Rat) :
    description l ks t = decompose l ks t := by
  have eq (cs : List Cell) (h : ∀ c ∈ cs, c ∈ partition ks) :
      cs.filterMap (fun c => describe c (value l ks rational) t) =
      cs.filterMap (fun c => restrict c (affine c l ks) t) := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      obtain ⟨hc,hs⟩ := List.forall_mem_cons.mp h
      obtain ⟨wide,sep⟩ := partition_valid _ c hc
      rw [List.filterMap_cons,List.filterMap_cons,ih hs,
        describe_exact c wide _ t _ (linear_on_cell l ks c sep rational)]
  exact eq _ fun _ h => h

def Section.isFlat : Section → Bool
  | .point _ => false
  | .flat _ => true

private theorem flat_wide (l : Line) (ks : List Knot) (t : Rat) (c : Cell)
    (h : Section.flat c ∈ decompose l ks t) : c.wide := by
  obtain ⟨d,hd,hr⟩ := List.mem_filterMap.mp h
  have eq : d = c := by unfold restrict at hr; split at hr <;> grind
  exact eq ▸ (partition_valid ks d hd).1

omit [DecidableLE F] in
private theorem fresh (e : Embedding F) (xs : List F) (a b : Rat) (lt : a < b) :
    ∃ r : Rat, a ≤ r ∧ r ≤ b ∧ e.q r ∉ xs := by
  induction xs generalizing a b with
  | nil => exact ⟨a,Rat.le_refl,Rat.le_of_lt lt,by simp⟩
  | cons x xs ih =>
    let m := (a+b)/2
    let u := (a+m)/2
    have hu : a < u := by unfold u m; grind
    have hm : m < b := by unfold m; grind
    have gap : u < m := by unfold u m; grind
    obtain ⟨r,ar,ru,hr⟩ := ih a u hu
    by_cases h : e.q r = x
    · obtain ⟨s,ms,sb,hs⟩ := ih m b hm
      have ne : e.q s ≠ x := fun he => (Rat.ne_of_lt (by grind : r < s)) (e.inj (h.trans he.symm))
      exact ⟨s,by grind,sb,by simp [hs,ne]⟩
    · exact ⟨r,ar,by grind,by simp [h,hr]⟩

/-- Finiteness is decided for the entire field. In the infinite case every
    finite list misses a rational solution. -/
theorem finite_iff (l : Line) (ks : List Knot) (t : Rat) (e : Embedding F) :
    (∃ xs : List F, ∀ x, value l ks e x = e.q t → x ∈ xs) ↔
      (decompose l ks t).any Section.isFlat = false := by
  constructor
  · rintro ⟨xs,cover⟩
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨s,hs,flat⟩ := List.any_eq_true.mp h
    cases s with
    | point => contradiction
    | flat c =>
      obtain ⟨a,b,ha,hb,lt⟩ := c.pair (flat_wide _ _ _ c hs)
      obtain ⟨r,ar,rb,hr⟩ := fresh e xs a b lt
      apply hr
      apply cover
      apply (level_set l ks t e _).mp
      refine ⟨_,hs,fun z hz => (e.le _ _).mpr (Rat.le_trans (ha.1 z hz) ar),
        fun z hz => (e.le _ _).mpr (Rat.le_trans rb (hb.2 z hz))⟩
  · intro h
    refine ⟨(decompose l ks t).map (fun s => match s with
      | .point p => e.q p
      | .flat _ => 0), fun x hx => ?_⟩
    obtain ⟨s,hs,eq⟩ := (level_set l ks t e _).mpr hx
    cases s with
    | point p => exact List.mem_map.mpr ⟨_,hs,Eq.symm eq⟩
    | flat c =>
      have h' := List.any_eq_true.mpr (show ∃ s ∈ decompose l ks t, s.isFlat = true from ⟨_,hs,rfl⟩)
      simp [h] at h'

def Section.point? : Section → Option Rat
  | .point x => some x
  | .flat _ => none

def Section.endpoint (f : Cell → Option Rat) : Section → Option Rat
  | .point _ => none
  | .flat c => f c

def Section.tail (f : Cell → Option Rat) : Section → Bool
  | .point _ => false
  | .flat c => (f c).isNone

private theorem beyond (xs : List Section) (a b : Rat) :
    ∃ r s : Rat, r ≤ a ∧ b ≤ s ∧ ∀ p ∈ xs,
      (p.has rational r → p.tail Cell.lo) ∧ (p.has rational s → p.tail Cell.hi) := by
  induction xs generalizing a b with
  | nil => exact ⟨a,b,Rat.le_refl,Rat.le_refl,by simp⟩
  | cons p xs ih =>
    let u := match p with | .point x => x | .flat c => c.lo.getD 0
    let v := match p with | .point x => x | .flat c => c.hi.getD 0
    obtain ⟨r,s,hr,hs,rest⟩ := ih (min a (u-1)) (max b (v+1))
    have ra : r ≤ a := by grind
    have bs : b ≤ s := by grind
    have ru : r < u := by grind
    have vs : v < s := by grind
    refine ⟨r,s,ra,bs,List.forall_mem_cons.mpr ⟨?_,rest⟩⟩
    cases p with
    | point x => simp [Section.has,Section.tail,rational]; simp [u,v] at ru vs; grind
    | flat c =>
      obtain ⟨_ | x, _ | y⟩ := c <;>
        simp [Section.has,Section.tail,Cell.has,rational,u,v] at ru vs ⊢ <;> grind

/-- A tail flag means that every field element past a rational cutoff
    is a solution. The two cutoffs need not be equal. -/
theorem tails_exact (l : Line) (ks : List Knot) (t : Rat) (e : Embedding F) :
    ((decompose l ks t).any (Section.tail Cell.lo) ↔
      ∃ a : Rat, ∀ x ≤ e.q a, value l ks e x = e.q t) ∧
    ((decompose l ks t).any (Section.tail Cell.hi) ↔
      ∃ b : Rat, ∀ x ≥ e.q b, value l ks e x = e.q t) := by
  have transfer (x : Rat) (hx : value l ks e (e.q x) = e.q t) :
      ∃ p ∈ decompose l ks t, p.has rational x := by
    obtain ⟨p,hp,h⟩ := (level_set l ks t e _).mpr hx
    refine ⟨p,hp,?_⟩
    cases p with
    | point => exact e.inj h
    | flat c => rwa [Section.has,← Cell.test_iff c e,Cell.test_iff c rational] at h
  constructor <;> constructor
  · intro h
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
    cases p with
    | point => contradiction
    | flat c =>
      have lo : c.lo = none := by simpa [Section.tail] using h
      refine ⟨c.hi.getD 0, fun x hx => (level_set l ks t e x).mp ⟨_,hp,?_,?_⟩⟩
      · simp [lo]
      · intro y hy
        simpa [hy] using hx
  · rintro ⟨a,ha⟩
    obtain ⟨r,_,hr,_,h⟩ := beyond (decompose l ks t) a 0
    obtain ⟨p,hp,hx⟩ := transfer r (ha _ ((e.le _ _).mpr hr))
    exact List.any_eq_true.mpr ⟨p,hp,(h p hp).1 hx⟩
  · intro h
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
    cases p with
    | point => contradiction
    | flat c =>
      have hi : c.hi = none := by simpa [Section.tail] using h
      refine ⟨c.lo.getD 0, fun x hx => (level_set l ks t e x).mp ⟨_,hp,?_,?_⟩⟩
      · intro y hy
        simpa [hy] using hx
      · simp [hi]
  · rintro ⟨b,hb⟩
    obtain ⟨_,s,_,hs,h⟩ := beyond (decompose l ks t) 0 b
    obtain ⟨p,hp,hx⟩ := transfer s (hb _ ((e.le _ _).mpr hs))
    exact List.any_eq_true.mpr ⟨p,hp,(h p hp).2 hx⟩

inductive Query where
  | roots
  | points
  | starts
  | ends
  | flat
  | lefttail
  | righttail

def observe (xs : List Section) : Query → List Rat
  | .roots => if xs.any Section.isFlat then [] else xs.filterMap Section.point?
  | .points => xs.filterMap Section.point?
  | .starts => xs.filterMap (Section.endpoint Cell.lo)
  | .ends => xs.filterMap (Section.endpoint Cell.hi)
  | .flat => [if xs.any Section.isFlat then 1 else 0]
  | .lefttail => [if xs.any (Section.tail Cell.lo) then 1 else 0]
  | .righttail => [if xs.any (Section.tail Cell.hi) then 1 else 0]

/-- Every solution of a finite level is listed, including roots exactly
    at breakpoints. No roots are reported by this query for infinite levels. -/
theorem roots_exact (l : Line) (ks : List Knot) (t : Rat) (e : Embedding F) (x : F) :
    x ∈ (observe (decompose l ks t) .roots).map e.q ↔
      value l ks e x = e.q t ∧ (∃ xs : List F, ∀ z, value l ks e z = e.q t → z ∈ xs) := by
  rw [observe,finite_iff,← level_set]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [and_iff_left (Bool.eq_false_iff.mpr h)]
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨s,hs,eq⟩ := List.mem_filterMap.mp hp
      cases s with
      | point r =>
        have : r = p := Option.some.inj eq
        exact ⟨_,hs,congrArg e.q this.symm⟩
      | flat => contradiction
    · rintro ⟨s,hs,hx⟩
      cases s with
      | point r => exact List.mem_map.mpr ⟨r,List.mem_filterMap.mpr ⟨_,hs,rfl⟩,Eq.symm hx⟩
      | flat => exact (h (List.any_eq_true.mpr ⟨_,hs,rfl⟩)).elim

def bend (l c r : Option Rat) : Option Knot := do
  return ⟨← c,← l,← r⟩

def absolute (w c : Option Rat) : Option Knot := do
  return Knot.absolute (← w) (← c)

abbrev Queries := List (Query × Option Rat)

def answers (levels : Line → List Knot → Rat → List Section)
    (a b : Option Rat) (knots : List (Option Knot)) (qs : Queries) : List (Option Rat) :=
  match a, b, knots.mapM id with
  | some m, some d, some ks =>
    qs.flatMap fun (q,t) => match t with
      | none => []
      | some y => (observe (levels ⟨m,d⟩ ks y) q).map some
  | _,_,_ => []

noncomputable def reading (a b : Option Rat) (ks : List (Option Knot)) (qs : Queries) :=
  answers description a b ks qs

def solve (a b : Option Rat) (ks : List (Option Knot)) (qs : Queries) :=
  answers decompose a b ks qs

theorem exact (a b : Option Rat) (ks : List (Option Knot)) (qs : Queries) :
    reading a b ks qs = solve a b ks qs := by
  have eq : description = decompose := funext fun l => funext fun xs =>
    funext (description_exact l xs)
  rw [reading,eq,solve]

end Problema.Piecewise

namespace Problema.Standard.PiecewiseFunctions

structure Input where
  slope : Option Rat
  offset : Option Rat
  knots : List (Option Piecewise.Knot)
  queries : Piecewise.Queries
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Piecewise.reading i.slope i.offset i.knots i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Piecewise.solve i.slope i.offset i.knots i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Piecewise.exact i.slope i.offset i.knots i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.PiecewiseFunctions
