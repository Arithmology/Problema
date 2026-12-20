import Problema.IntegerFamily
import Problema.Counting

namespace Problema

/-- Boolean combinations of one-variable affine tests. Translation acts
    on the entire set and reflection reverses the order of its points. -/
inductive Region where
  | free
  | le (a b : Int)
  | meet (p q : Region)
  | join (p q : Region)
  | exclude (p : Region)
  | move (k : Int) (p : Region)
  | reflect (p : Region)

namespace Region

def holds : Region → Int → Prop
  | .free, _ => True
  | .le a b, x => a*x ≤ b
  | .meet p q, x => p.holds x ∧ q.holds x
  | .join p q, x => p.holds x ∨ q.holds x
  | .exclude p, x => ¬ p.holds x
  | .move k p, x => p.holds (x-k)
  | .reflect p, x => p.holds (-x)

def test : Region → Int → Bool
  | .free, _ => true
  | .le a b, x => decide (a*x ≤ b)
  | .meet p q, x => p.test x && q.test x
  | .join p q, x => p.test x || q.test x
  | .exclude p, x => !p.test x
  | .move k p, x => p.test (x-k)
  | .reflect p, x => p.test (-x)

private theorem test_spec (e : Region) (x : Int) : e.test x = true ↔ e.holds x := by
  induction e generalizing x <;> simp_all [test,holds,← Bool.not_eq_true]

-- Boundary t separates t-1 from t. Reflection takes it to 1-t, not -t.
private def edges (b : Band) := b.lo.toList ++ b.hi.toList.map (· + 1)

private def points : Region → List Int
  | .free => []
  | .le a b => edges (Band.cut a b)
  | .meet p q | .join p q => points p ++ points q
  | .exclude p => points p
  | .move k p => (points p).map (· + k)
  | .reflect p => (points p).map (1 - ·)

private theorem away (b : Band) (x : Int) (h : x ∉ edges b) :
    b.has x ↔ b.has (x-1) := by
  obtain ⟨l,r⟩ := b
  cases l <;> cases r <;> simp [edges,Band.has] at * <;> omega

private theorem stable (e : Region) (x : Int) (h : x ∉ e.points) :
    e.test x = e.test (x-1) := by
  induction e generalizing x with
  | free => rfl
  | le a b =>
    apply Bool.eq_iff_iff.mpr
    simp only [test_spec,holds,← Band.cut_has]
    exact away _ _ h
  | meet p q hp hq | join p q hp hq =>
    simp only [points,List.mem_append,not_or] at h
    simp only [test,hp x h.1,hq x h.2]
  | exclude p hp => simp only [test,hp x h]
  | move k p hp =>
    have hn : x-k ∉ p.points := fun hx => h (List.mem_map.mpr ⟨_,hx,by omega⟩)
    simp only [test, hp _ hn, show x-1-k = x-k-1 by omega]
  | reflect p hp =>
    have hn : 1-x ∉ p.points := fun hx => h (List.mem_map.mpr ⟨_,hx,by omega⟩)
    have he := hp _ hn
    simp only [test,show -(x-1) = 1-x by omega,he,show 1-x-1 = -x by omega]

-- Insertion into a short sorted list keeps replay kernel-reducible.
private def put (x : Int) : List Int → List Int
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y :: put x ys

private theorem mem_put (x t : Int) (xs : List Int) : t ∈ put x xs ↔ t = x ∨ t ∈ xs := by
  induction xs with
  | nil => simp [put]
  | cons y ys ih => rw [put]; split <;> simp [ih,or_left_comm]

private theorem put_sorted (x : Int) (xs : List Int) (h : xs.Pairwise (· ≤ ·)) :
    (put x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [put]
  | cons y ys ih =>
    obtain ⟨below,ord⟩ := List.pairwise_cons.mp h
    rw [put]
    split
    · refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | m
      · assumption
      · exact Int.le_trans (by assumption) (below t m)
    · refine List.pairwise_cons.mpr ⟨?_,ih ord⟩
      intro t ht
      rcases (mem_put _ _ _).mp ht with rfl | m
      · omega
      · exact below t m

private def sort : List Int → List Int
  | [] => []
  | t::ts => put t (sort ts)

private theorem mem_sort (x : Int) (ts : List Int) : x ∈ sort ts ↔ x ∈ ts := by
  induction ts <;> simp_all [sort,mem_put]

-- Sorting only the changes coalesces touching and overlapping intervals.
private def cuts (e : Region) :=
  sort (e.points.filter (fun t => e.test t != e.test (t-1)))

private theorem ordered (e : Region) : e.cuts.Pairwise (· ≤ ·) := by
  suffices ∀ ts, (sort ts).Pairwise (· ≤ ·) from this _
  intro ts
  induction ts with
  | nil => simp [sort]
  | cons t ts ih => exact put_sorted t _ ih

private theorem unchanged (e : Region) (x : Int) (h : x ∉ e.cuts) :
    e.test x = e.test (x-1) := by
  by_cases a : x ∈ e.points
  · simpa [cuts,mem_sort,a] using h
  · exact e.stable x a

private theorem uniform (e : Region) (a b : Int) (ab : a ≤ b)
    (h : ∀ t, a < t → t ≤ b → e.test t = e.test (t-1)) :
    e.test a = e.test b := by
  by_cases eq : a = b
  · rw [eq]
  rw [h b (by omega) (by omega)]
  exact uniform e a (b-1) (by omega) (fun t l r => h t l (by omega))
termination_by (b-a).toNat
decreasing_by omega

def inside : List Band → Int → Prop
  | [], _ => False
  | b::bs, x => b.has x ∨ inside bs x

def Ordered : List Band → Prop
  | [] => True
  | b::bs => (∃ x, b.has x) ∧ (∀ x y, b.has x → inside bs y → x < y) ∧ Ordered bs

private def lower : Option Int → Int → Prop
  | none, _ => True
  | some l, x => l ≤ x

private def scan (e : Region) (lo : Option Int) : List Int → List Band
  | [] => if e.test (lo.getD 0) then [⟨lo,none⟩] else []
  | t::ts =>
    let rest := scan e (some t) ts
    if lo != some t && e.test (t-1) then ⟨lo,some (t-1)⟩ :: rest else rest

-- Only nonempty cells are recorded, even with repeated cuts.
private theorem scan_spec (e : Region) (lo : Option Int) (ts : List Int)
    (ord : ts.Pairwise (· ≤ ·)) (low : ∀ t ∈ ts, lower lo t)
    (step : ∀ t, lower lo (t-1) → t ∉ ts → e.test t = e.test (t-1)) :
    Ordered (scan e lo ts) ∧
    ∀ x, inside (scan e lo ts) x ↔ lower lo x ∧ e.test x = true := by
  induction ts generalizing lo with
  | nil =>
    have agree (x : Int) (hx : lower lo x) : e.test x = e.test (lo.getD 0) := by
      by_cases h : x ≤ lo.getD 0
      · exact uniform e _ _ h fun t l _ => step t (by cases lo <;> simp [lower] at * <;> omega) (by simp)
      · exact (uniform e _ _ (by omega : lo.getD 0 ≤ x)
          fun t l _ => step t (by cases lo <;> simp [lower] at * <;> omega) (by simp)).symm
    rw [scan]
    split <;> rename_i hh
    · constructor
      · refine ⟨⟨lo.getD 0,?_⟩,?_,trivial⟩
        · cases lo <;> simp [Band.has]
        · simp [inside]
      · intro x
        simp only [inside,or_false]
        have hb : (Band.mk lo none).has x ↔ lower lo x := by cases lo <;> simp [Band.has,lower]
        rw [hb]
        exact ⟨fun hx => ⟨hx,(agree x hx).trans hh⟩,And.left⟩
    · exact ⟨trivial,fun x => iff_of_false id fun h => hh ((agree x h.1).symm.trans h.2)⟩
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    have le := low t (by simp)
    have next (u : Int) (h : t ≤ u-1) (hu : u ∉ ts) : e.test u = e.test (u-1) :=
      step u (by cases lo <;> simp [lower] at * <;> omega) (by simp [hu]; omega)
    obtain ⟨sorted,spec⟩ := ih (some t) tail first next
    have cell (x : Int) (hx : lower lo x) (lt : x < t) : e.test x = e.test (t-1) := by
      refine uniform e x _ (by omega) fun u l r => step u ?_ ?_
      · cases lo <;> simp [lower] at * <;> omega
      · intro hu
        rcases List.mem_cons.mp hu with rfl | hu
        · omega
        · have := first u hu
          omega
    rw [scan]
    dsimp only
    split <;> rename_i hh
    · simp only [Bool.and_eq_true,bne_iff_ne] at hh
      constructor
      · refine ⟨⟨t-1,?_⟩,?_,sorted⟩
        · cases lo <;> simp [Band.has,lower] at * <;> omega
        · intro x y hx hy
          have := (spec y).mp hy
          simp [Band.has] at hx
          simp [lower] at this
          omega
      · intro x
        simp only [inside,spec]
        by_cases hx : x < t
        · have ha (a : lower lo x) : e.test x = true := (cell x a hx).trans hh.2
          cases lo <;> simp [Band.has,lower] at * <;> grind
        · cases lo <;> simp [Band.has,lower] at * <;> grind
    · refine ⟨sorted,fun x => ?_⟩
      rw [spec]
      by_cases hx : x < t
      · have hn (a : lower lo x) : e.test x ≠ true := by
          intro h
          apply hh
          have b : lo ≠ some t := by cases lo <;> simp [lower] at * <;> omega
          simp [b,← cell x a hx,h]
        exact iff_of_false (fun h => by have : t ≤ x := h.1; omega) (fun h => hn h.1 h.2)
      · cases lo <;> simp [lower] at * <;> omega

def runs (e : Region) := e.scan none e.cuts

theorem normalized (e : Region) :
    Ordered e.runs ∧ e.holds = inside e.runs := by
  obtain ⟨ord,h⟩ := e.scan_spec none e.cuts e.ordered (by simp [lower]) (fun x _ => e.unchanged x)
  exact ⟨ord,by funext x; simp [runs,h,lower,test_spec]⟩

theorem replay (e : Region) (bs : List Band) (h : e.runs = bs) :
    e.holds = inside bs := h ▸ e.normalized.2

theorem ordered_replay (e : Region) (bs : List Band) (h : e.runs = bs) :
    Ordered bs := h ▸ e.normalized.1

open Counting

private def width (b : Band) : Option Nat := do
  let l ← b.lo
  let h ← b.hi
  return (h-l+1).toNat

private def plus : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a+b)
  | _, _ => none

def amount : List Band → Option Nat
  | [] => some 0
  | b::bs => plus (width b) (amount bs)

private def Total (p : Int → Prop) : Option Nat → Prop
  | none => (Ask.count p).valid none
  | some n => Size p n

private theorem width_spec (b : Band) : Total b.has (width b) := by
  obtain ⟨_ | l,_ | h⟩ := b
  · exact Evidence.ray 0 (fun _ _ => ⟨trivial,trivial⟩)
  · exact Evidence.reverseRay h (fun _ hx => ⟨trivial,hx⟩)
  · exact Evidence.ray l (fun _ hx => ⟨hx,trivial⟩)
  · let d := Domain.interval l h
    exact (show Size d.holds (h-l+1).toNat from
      ⟨d.values,d.distinct,d.mem,by simp [d,Domain.interval]⟩)

private theorem add {p q : Int → Prop} {a b : Option Nat}
    (l : Total p a) (r : Total q b) (sep : ∀ x y, p x → q y → x < y) :
    Total (fun x => p x ∨ q x) (plus a b) := by
  cases a with
  | none =>
    obtain ⟨f,i,h⟩ := l
    exact ⟨f,i,fun k => Or.inl (h k)⟩
  | some n =>
    cases b with
    | none =>
      obtain ⟨f,i,h⟩ := r
      exact ⟨f,i,fun k => Or.inr (h k)⟩
    | some m =>
      exact Size.add l r fun x hx hy => Int.lt_irrefl _ (sep x x hx hy)

private theorem amount_spec (bs : List Band) (ord : Ordered bs) :
    Total (inside bs) (amount bs) := by
  induction bs with
  | nil => exact Counting.empty (fun _ h => h)
  | cons b bs ih =>
    exact add (width_spec b) (ih ord.2.2) ord.2.1

theorem counted (bs : List Band) (ord : Ordered bs) (n : Option Nat) (h : amount bs = n) :
    (Ask.count (inside bs)).valid n := by
  have t := amount_spec bs ord
  rw [h] at t
  cases n
  · exact t
  · exact Size.valid t

-- A finite endpoint must be attainable. An open end must escape every bound.
private def Lowest (p : Int → Prop) : Option Int → Prop
  | some x => p x ∧ ∀ y, p y → x ≤ y
  | none => ∀ y, ∃ x, p x ∧ x < y

private def Highest (p : Int → Prop) : Option Int → Prop
  | some x => p x ∧ ∀ y, p y → y ≤ x
  | none => ∀ y, ∃ x, p x ∧ y < x

private inductive Ends (p : Int → Prop) where
  | empty (h : ¬ ∃ x, p x)
  | live (w : Int) (lo hi : Option Int) (hit : p w) (l : Lowest p lo) (r : Highest p hi)

private def endpoints (b : Band) (h : ∃ x, b.has x) : Ends b.has := by
  obtain ⟨_ | l,_ | r⟩ := b
  · exact .live 0 none none ⟨trivial,trivial⟩ (fun x => ⟨x-1,⟨trivial,trivial⟩,by omega⟩)
      (fun x => ⟨x+1,⟨trivial,trivial⟩,by omega⟩)
  · exact .live r none (some r) ⟨trivial,by omega⟩
      (fun x => ⟨min r (x-1),⟨trivial,by omega⟩,by omega⟩) ⟨⟨trivial,by omega⟩,fun _ hy => hy.2⟩
  · exact .live l (some l) none ⟨by omega,trivial⟩ ⟨⟨by omega,trivial⟩,fun _ hy => hy.1⟩
      (fun x => ⟨max l (x+1),⟨by omega,trivial⟩,by omega⟩)
  · have le : l ≤ r := by obtain ⟨x,hx⟩ := h; exact Int.le_trans hx.1 hx.2
    exact .live l (some l) (some r) ⟨by omega,le⟩ ⟨⟨by omega,le⟩,fun _ hy => hy.1⟩
      ⟨⟨le,by omega⟩,fun _ hy => hy.2⟩

private def combine {p q : Int → Prop} (a : Ends p) (b : Ends q)
    (sep : ∀ x y, p x → q y → x < y) : Ends (fun x => p x ∨ q x) := by
  cases a with
  | empty h =>
    rw [show (fun x => p x ∨ q x) = q from funext fun x => propext
      ⟨fun hxy => hxy.elim (fun hx => False.elim (h ⟨x,hx⟩)) id, Or.inr⟩]
    exact b
  | live w lo hi hw l r =>
    cases b with
    | empty h =>
      rw [show (fun x => p x ∨ q x) = p from funext fun x => propext
        ⟨fun hxy => hxy.elim id (fun hx => False.elim (h ⟨x,hx⟩)), Or.inl⟩]
      exact .live w lo hi hw l r
    | live v _ top hv _ t =>
      refine .live w lo top (.inl hw) ?_ ?_
      · cases lo with
        | none =>
          intro y
          obtain ⟨x,hx,lt⟩ := l y
          exact ⟨x,.inl hx,lt⟩
        | some x =>
          refine ⟨.inl l.1,fun y hy => ?_⟩
          exact hy.elim (l.2 y) (fun h => Int.le_of_lt (sep x y l.1 h))
      · cases top with
        | none =>
          intro y
          obtain ⟨x,hx,lt⟩ := t y
          exact ⟨x,.inr hx,lt⟩
        | some x =>
          refine ⟨.inr t.1,fun y hy => ?_⟩
          exact hy.elim (fun h => Int.le_of_lt (sep y x h t.1)) (t.2 y)

private def ends : (bs : List Band) → Ordered bs → Ends (inside bs)
  | [], _ => .empty (by rintro ⟨x,hx⟩; exact hx)
  | b::bs, ord => combine (endpoints b ord.1) (ends bs ord.2.2) ord.2.1

structure Space where
  runs : List Band
  ordered : Ordered runs

def space (e : Region) : Space := ⟨e.runs,e.normalized.1⟩
def Space.holds (s : Space) := inside s.runs

theorem exact (e : Region) : e.holds = e.space.holds := e.normalized.2

namespace Space

variable (s : Space)

def choose : Decision (Ask.one s.holds) := by
  have a : Ends s.holds := ends s.runs s.ordered
  cases a with
  | empty h => exact ⟨none,h⟩
  | live w _ _ hw _ _ => exact ⟨some w,show Certified _ w from ⟨⟨w,hw⟩,hw⟩⟩

def enumerate : Decision (Ask.all s.holds) :=
  ⟨some s.holds,show Certified (Ask.all s.holds) s.holds from ⟨trivial,fun _ => Iff.rfl⟩⟩

def cardinality : Decision (Ask.count s.holds) :=
  ⟨some (amount s.runs),show Certified (Ask.count s.holds) _ from
    ⟨trivial,counted _ s.ordered _ rfl⟩⟩

def minimum : Decision (Ask.optimize s.holds id) := by
  have a : Ends s.holds := ends s.runs s.ordered
  cases a with
  | empty h => exact ⟨none,by rintro ⟨x,hx,_⟩; exact h ⟨x,hx⟩⟩
  | live _ lo _ _ l _ =>
    cases lo with
    | none => exact ⟨none,Evidence.no_optimum (p := s.holds) (f := id) (fun x _ => l x)⟩
    | some x => exact ⟨some x,show Certified (Ask.optimize s.holds id) x from ⟨⟨x,l⟩,l⟩⟩

private def maxOf {p : Int → Prop} (a : Ends p) : Decision (Ask.optimize p (fun x => -x)) := by
  cases a with
  | empty h => exact ⟨none,by rintro ⟨x,hx,_⟩; exact h ⟨x,hx⟩⟩
  | live _ _ hi _ _ r =>
    cases hi with
    | none =>
      refine ⟨none,Evidence.no_optimum (p := p) (f := fun x => -x) ?_⟩
      intro x _
      obtain ⟨y,hy,lt⟩ := r x
      exact ⟨y,hy,by omega⟩
    | some x =>
      have h : p x ∧ ∀ y, p y → -x ≤ -y :=
        ⟨r.1,fun y hy => Int.neg_le_neg (r.2 y hy)⟩
      exact ⟨some x,show Certified (Ask.optimize p (fun y => -y)) x from ⟨⟨x,h⟩,h⟩⟩

def maximum : Decision (Ask.optimize s.holds (fun x => -x)) :=
  maxOf (ends s.runs s.ordered)

def upper (b : Int) : Decision (Ask.prove (∀ x, s.holds x → x ≤ b)) := by
  have a : Ends s.holds := ends s.runs s.ordered
  cases a with
  | empty h =>
    have ok : ∀ x, s.holds x → x ≤ b := fun x hx => False.elim (h ⟨x,hx⟩)
    exact ⟨some (),show Certified (Ask.prove _) () from ⟨ok,ok⟩⟩
  | live _ _ hi _ _ r =>
    cases hi with
    | none =>
      refine ⟨none,show ¬ ∀ x, s.holds x → x ≤ b from ?_⟩
      obtain ⟨y,hy,lt⟩ := r b
      exact fun h => (Int.not_lt.mpr (h y hy)) lt
    | some x =>
      if le : x ≤ b then
        have ok : ∀ y, s.holds y → y ≤ b := fun y hy => Int.le_trans (r.2 y hy) le
        exact ⟨some (),show Certified (Ask.prove _) () from ⟨ok,ok⟩⟩
      else exact ⟨none,show ¬ ∀ y, s.holds y → y ≤ b from fun h => le (h x r.1)⟩

def shape : Decision (Ask.classify s.holds) := by
  have a : Ends s.holds := ends s.runs s.ordered
  cases a with
  | empty h => exact ⟨some .empty,show Certified (Ask.classify s.holds) .empty from ⟨trivial,h⟩⟩
  | live _ lo hi _ l r =>
    cases lo with
    | none =>
      refine ⟨some .unbounded,show Certified (Ask.classify s.holds) .unbounded from ⟨trivial,?_⟩⟩
      intro x _
      obtain ⟨y,hy,lt⟩ := l x
      exact ⟨y,hy,.inl lt⟩
    | some x =>
      cases hi with
      | none =>
        refine ⟨some .unbounded,show Certified (Ask.classify s.holds) .unbounded from ⟨trivial,?_⟩⟩
        intro _ z
        obtain ⟨y,hy,lt⟩ := r z
        exact ⟨y,hy,.inr lt⟩
      | some z =>
        if eq : x = z then
          refine ⟨some .singleton,show Certified (Ask.classify s.holds) .singleton from
            ⟨trivial,x,l.1,fun y hy => ?_⟩⟩
          have := l.2 y hy
          have := r.2 y hy
          omega
        else
          exact ⟨some .boundedMany,show Certified (Ask.classify s.holds) .boundedMany from
            ⟨trivial,⟨x,z,l.1,r.1,eq⟩,x,z,fun y hy => ⟨l.2 y hy,r.2 y hy⟩⟩⟩

def single : Decision (Ask.unique s.holds) := by
  have a : Ends s.holds := ends s.runs s.ordered
  cases a with
  | empty h => exact ⟨none,by rintro ⟨x,hx,_⟩; exact h ⟨x,hx⟩⟩
  | live w lo hi hw l r =>
    cases lo with
    | none =>
      refine ⟨none,show ¬ (Ask.unique s.holds).coherent from ?_⟩
      obtain ⟨y,hy,lt⟩ := l w
      exact Evidence.two y w ⟨hy,hw,by omega⟩
    | some x =>
      cases hi with
      | none =>
        refine ⟨none,show ¬ (Ask.unique s.holds).coherent from ?_⟩
        obtain ⟨y,hy,lt⟩ := r w
        exact Evidence.two w y ⟨hw,hy,by omega⟩
      | some z =>
        if eq : x = z then
          refine ⟨some x,show Certified (Ask.unique s.holds) x from ⟨⟨x,l.1,fun y hy => ?_⟩,l.1⟩⟩
          have := l.2 y hy
          have := r.2 y hy
          omega
        else exact ⟨none,Evidence.two (p := s.holds) x z ⟨l.1,r.1,eq⟩⟩

end Space

theorem upper (e : Region) (b : Int) :
    ((∃ x, e.holds x) ∧ (∀ x, e.holds x → x ≤ b)) ↔
    ∃ h, e.space.maximum.value = some h ∧ h ≤ b := by
  rw [e.exact]
  unfold Space.maximum Space.holds
  cases ends e.space.runs e.space.ordered with
  | empty h => simp [h,Space.maxOf]
  | live w _ hi hw _ r =>
    cases hi with
    | none =>
      obtain ⟨y,hy,lt⟩ := r b
      have n : ¬ ∀ x, inside e.space.runs x → x ≤ b := fun h => (Int.not_lt.mpr (h y hy)) lt
      simp [n,Space.maxOf]
    | some z =>
      simp only [Space.maxOf,Option.some.injEq]
      exact ⟨fun h => ⟨z,rfl,h.2 z r.1⟩,by
        rintro ⟨_,rfl,le⟩
        exact ⟨⟨w,hw⟩,fun y hy => Int.le_trans (r.2 y hy) le⟩⟩

end Region
end Problema
