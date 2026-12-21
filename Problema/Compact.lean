import Problema.Standard
import Problema.Convergence

namespace Problema.Compact

/-- The rational line with its usual metric. Open covers may be infinite. -/
def IsOpen (U : Rat → Prop) : Prop :=
  ∀ x, U x → ∃ r : Rat, 0 < r ∧ ∀ y : Rat, (y-x).abs < r → U y

def IsCompact (S : Rat → Prop) : Prop :=
  ∀ (I : Type) (U : I → Rat → Prop), (∀ i, IsOpen (U i)) →
    (∀ x, S x → ∃ i, U i x) →
    ∃ L : List I, ∀ x, S x → ∃ i ∈ L, U i x

def Adherent (S : Rat → Prop) (a : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ x, S x ∧ (x-a).abs < ε

private theorem abs_lt {x r : Rat} : x.abs < r ↔ -r < x ∧ x < r := by
  rcases @Rat.le_total 0 x with h|h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

private theorem triangle (x y z : Rat) : (x-z).abs ≤ (x-y).abs + (y-z).abs := by
  have bound (u : Rat) : -u.abs ≤ u ∧ u ≤ u.abs := by
    rcases @Rat.le_total 0 u with h|h
    · rw [Rat.abs_of_nonneg h]; grind
    · rw [Rat.abs_of_nonpos h]; grind
  have h₁ := bound (x-y)
  have h₂ := bound (y-z)
  rcases @Rat.le_total 0 (x-z) with h|h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

private theorem away_open (a r : Rat) : IsOpen (fun x => r < (x-a).abs) := by
  intro x hx
  refine ⟨(x-a).abs - r, by grind, fun y hy => ?_⟩
  rw [Rat.abs_sub_comm] at hy
  have := triangle x y a
  grind

/-- A compact set contains every adherent point. Otherwise the exteriors
    of all positive-radius closed balls about it admit no finite subcover. -/
theorem IsCompact.closed {S : Rat → Prop} (h : IsCompact S) {a : Rat}
    (ha : Adherent S a) : S a := by
  apply Classical.byContradiction
  intro hn
  let R := {r : Rat // 0 < r}
  let U := fun (r : R) (x : Rat) => r.val < (x-a).abs
  have cover (x : Rat) (hx : S x) : ∃ r, U r x := by
    have ne : x ≠ a := fun e => hn (e ▸ hx)
    have hp := Rat.abs_pos_iff.mpr (show x-a ≠ 0 by grind)
    have eq := Rat.div_mul_cancel (a := (x-a).abs) (by decide : (2 : Rat) ≠ 0)
    exact ⟨⟨(x-a).abs/2, by grind⟩, by unfold U; dsimp; grind⟩
  obtain ⟨L,hL⟩ := h R U (fun r => away_open a r.val) cover
  have lower (l : List R) : ∃ e : Rat, 0 < e ∧ ∀ r ∈ l, e ≤ r.val := by
    induction l with
    | nil => exact ⟨1,by decide,by simp⟩
    | cons r rs ih =>
      obtain ⟨e,he,hr⟩ := ih
      have := r.property
      refine ⟨min e r.val, by grind, ?_⟩
      rw [List.forall_mem_cons]; grind
  obtain ⟨e,he,hr⟩ := lower L
  obtain ⟨x,hx,hnear⟩ := ha e he
  obtain ⟨r,hi,hfar⟩ := hL x hx
  unfold U at hfar
  have := hr r hi
  grind

/-- Any convergent sequence together with its limit is compact. -/
theorem convergent_compact {f : Nat → Rat} {a : Rat} (h : Convergence.Tends f a) :
    IsCompact (fun x => x = a ∨ ∃ n, f n = x) := by
  intro I U ho hc
  obtain ⟨i,hi⟩ := hc a (.inl rfl)
  obtain ⟨r,hr,hu⟩ := ho i a hi
  obtain ⟨N,hN⟩ := h r hr
  have finite (k : Nat) : ∃ L : List I, ∀ n < k, ∃ j ∈ L, U j (f n) := by
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨j,hj⟩ := hc (f k) (.inr ⟨k,rfl⟩)
      refine ⟨j::L, fun n hn => ?_⟩
      by_cases e : n = k
      · exact ⟨j,by simp,e ▸ hj⟩
      obtain ⟨t,ht,ht'⟩ := hL n (by omega)
      exact ⟨t,by simp [ht],ht'⟩
  obtain ⟨L,hL⟩ := finite N
  refine ⟨i::L, ?_⟩
  rintro x (rfl|⟨n,rfl⟩)
  · exact ⟨i,by simp,hi⟩
  by_cases hn : N ≤ n
  · exact ⟨i,by simp,hu _ (hN n hn)⟩
  obtain ⟨j,hj,hj'⟩ := hL n (by omega)
  exact ⟨j,by simp [hj],hj'⟩

theorem IsCompact.union {S T : Rat → Prop} (h : IsCompact S) (g : IsCompact T) :
    IsCompact (fun x => S x ∨ T x) := by
  intro I U ho hc
  obtain ⟨l,hl⟩ := h I U ho fun x hx => hc x (.inl hx)
  obtain ⟨r,hr⟩ := g I U ho fun x hx => hc x (.inr hx)
  refine ⟨l ++ r, fun x hx => ?_⟩
  rcases hx with hx|hx
  · obtain ⟨i,hi,hu⟩ := hl x hx
    exact ⟨i,List.mem_append_left _ hi,hu⟩
  · obtain ⟨i,hi,hu⟩ := hr x hx
    exact ⟨i,List.mem_append_right _ hi,hu⟩

structure Tail where
  a : Rat
  b : Rat

def Tail.term (t : Tail) (n : Nat) : Rat := t.a + t.b / (n+1 : Rat)

theorem Tail.tends (t : Tail) : Convergence.Tends t.term t.a := by
  have h := (Convergence.Tends.const t.a).add
    ((Convergence.reciprocal (by decide : (0 : Rat) < 1) 0).scale t.b)
  unfold term
  simpa only [Nat.zero_add,Rat.pow_one,Rat.div_def,Rat.one_mul,Rat.mul_zero,
    Rat.add_zero] using h

/-- Constant tails represent individual points. -/
def region (ts : List Tail) (x : Rat) := ∃ t ∈ ts, ∃ n, t.term n = x

def augmented (ts : List Tail) (x : Rat) := ∃ t ∈ ts, x = t.a ∨ ∃ n, t.term n = x

theorem augmented_compact (ts : List Tail) : IsCompact (augmented ts) := by
  induction ts with
  | nil => exact fun _ _ _ _ => ⟨[], by simp [augmented]⟩
  | cons t ts ih =>
    have e : augmented (t::ts) =
        fun x => (x = t.a ∨ ∃ n, t.term n = x) ∨ augmented ts x := by
      funext x
      simp [augmented]
    rw [e]
    exact (convergent_compact t.tends).union ih

theorem closure (ts : List Tail) (x : Rat) :
    Adherent (region ts) x ↔ augmented ts x := by
  constructor
  · intro h
    apply (augmented_compact ts).closed
    intro ε he
    obtain ⟨y,⟨t,ht,hterm⟩,hy⟩ := h ε he
    exact ⟨y,⟨t,ht,.inr hterm⟩,hy⟩
  · rintro ⟨t,ht,h⟩ ε he
    rcases h with rfl|hs
    · obtain ⟨N,hN⟩ := t.tends ε he
      exact ⟨_,⟨t,ht,N,rfl⟩,hN N (Nat.le_refl _)⟩
    · exact ⟨x,⟨t,ht,hs⟩,by rwa [Rat.sub_self,Rat.abs_zero]⟩

theorem compact_iff (ts : List Tail) :
    IsCompact (region ts) ↔ ∀ t ∈ ts, region ts t.a := by
  constructor
  · exact fun h t ht => h.closed ((closure _ _).mpr ⟨t,ht,.inl rfl⟩)
  · intro h
    have e : region ts = augmented ts := by
      funext x
      apply propext
      constructor
      · rintro ⟨t,ht,hs⟩
        exact ⟨t,ht,.inr hs⟩
      · rintro ⟨t,ht,rfl|hs⟩
        · exact h t ht
        · exact ⟨t,ht,hs⟩
    rw [e]
    exact augmented_compact ts

private theorem denominator (n : Nat) : 0 < (n : Rat)+1 := by
  have := Rat.natCast_nonneg (a := n)
  grind

/-- Index zero represents denominator one. The candidate must still be
    checked, since the quotient need not be a positive integer. -/
def index (d c : Rat) : Nat := (d/c).ceil.toNat - 1

def contains (ts : List Tail) (x : Rat) : Bool :=
  ts.any fun t => decide (t.term (index t.b (x-t.a)) = x)

theorem contains_iff (ts : List Tail) (x : Rat) : contains ts x ↔ region ts x := by
  simp only [contains,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨t,ht,_,h⟩
  · rintro ⟨t,ht,n,h⟩
    refine ⟨t,ht,?_⟩
    have e : t.b = ((n : Rat)+1)*(x-t.a) := by
      have := Rat.div_mul_cancel (a := t.b) (Rat.ne_of_gt (denominator n))
      unfold Tail.term at h
      grind
    by_cases hz : x-t.a = 0
    · have hzero : t.b = 0 := by rw [e,hz,Rat.mul_zero]
      simp only [Tail.term,hzero,Rat.div_def,Rat.zero_mul,Rat.add_zero]
      grind
    have hi : index t.b (x-t.a) = n := by
      rw [index,e,Rat.mul_div_cancel hz]
      rw [show (n : Rat)+1 = ((↑(n+1) : Int) : Rat) by
        rw [Rat.intCast_natCast,Rat.natCast_add,Rat.natCast_ofNat],Rat.ceil_intCast]
      omega
    rwa [hi]

structure Ball where
  center : Rat
  radius : Rat

def Ball.inside (B : Ball) (x : Rat) : Prop := (x-B.center).abs < B.radius

theorem Ball.open (B : Ball) : IsOpen B.inside := by
  intro x hx
  unfold inside at hx
  refine ⟨B.radius - (x-B.center).abs, by grind, fun y hy => ?_⟩
  have := triangle y x B.center
  unfold inside
  grind

def Covered (bs : List Ball) (x : Rat) : Prop := ∃ B ∈ bs, B.inside x

def Covers (ts : List Tail) (bs : List Ball) : Prop :=
  ∀ x, region ts x → Covered bs x

def covered (bs : List Ball) (x : Rat) : Bool :=
  bs.any (fun B => decide ((x-B.center).abs < B.radius))

private theorem covered_iff (bs : List Ball) (x : Rat) :
    covered bs x ↔ Covered bs x := by
  simp only [covered,List.any_eq_true,decide_eq_true_eq,Covered,Ball.inside]

/-- Passing an open endpoint forces the next denominator to be the
    ceiling of a single rational quotient, even at exact equality. -/
private theorem crossing {c d : Rat} {n : Nat} (h : c*((n : Rat)+1) < d)
    (g : d ≤ c*((n : Rat)+1+1)) : 0 < d ∧ index d c = n+1 := by
  have hc : 0 < c := by grind
  have hd := Rat.mul_pos hc (denominator n)
  have lo : (↑(n+1) : Int) < (d/c).ceil := by
    rw [Rat.lt_ceil_iff,Rat.intCast_natCast,Rat.natCast_add,Rat.natCast_ofNat,
      Rat.lt_div_iff' hc]
    exact h
  have hi : (d/c).ceil ≤ (↑(n+1+1) : Int) := by
    rw [Rat.ceil_le_iff,Rat.intCast_natCast,Rat.natCast_add,Rat.natCast_add,
      Rat.natCast_ofNat]
    rw [← Rat.not_lt,Rat.lt_div_iff' hc,Rat.not_lt]
    exact g
  exact ⟨by grind, by unfold index; omega⟩

def exitIndex (t : Tail) (B : Ball) : Nat :=
  if 0 < t.b then index t.b (B.center-B.radius-t.a)
  else index (-t.b) (t.a-(B.center+B.radius))

theorem exit_exact (t : Tail) (B : Ball) (n : Nat) (h : B.inside (t.term n))
    (g : ¬ B.inside (t.term (n+1))) : exitIndex t B = n+1 := by
  have prev := abs_lt.mp h
  rw [Ball.inside,abs_lt] at g
  simp only [Tail.term,Rat.natCast_add,Rat.natCast_ofNat] at prev g
  have p := denominator n
  have q : 0 < (n : Rat)+1+1 := by grind
  have f := Rat.div_mul_cancel (a := t.b) (Rat.ne_of_gt q)
  by_cases hl : -B.radius < t.a + t.b / ((n : Rat)+1+1) - B.center
  · have hh : B.center+B.radius-t.a ≤ t.b / ((n : Rat)+1+1) := by grind
    have upper := Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt q)
    have lower := (Rat.div_lt_iff' p).mp
      (show t.b / ((n : Rat)+1) < B.center+B.radius-t.a by grind)
    have r := crossing (n := n) (c := t.a-(B.center+B.radius)) (d := -t.b)
      (by grind) (by grind)
    rw [exitIndex,ite_eq_right (by grind)]
    exact r.2
  · have hh : t.b / ((n : Rat)+1+1) ≤ B.center-B.radius-t.a := by grind
    have upper := Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt q)
    have lower := (Rat.lt_div_iff p).mp
      (show B.center-B.radius-t.a < t.b / ((n : Rat)+1) by grind)
    have r := crossing (n := n) (c := B.center-B.radius-t.a) (d := t.b)
      lower (by grind)
    rw [exitIndex,ite_eq_left r.1]
    exact r.2

def checks (t : Tail) (bs : List Ball) : List Nat := 0 :: bs.map (exitIndex t)

def misses (t : Tail) (bs : List Ball) : List Nat :=
  (checks t bs).filter fun n => !covered bs (t.term n)

def gap (t : Tail) (bs : List Ball) := (misses t bs).min?

private theorem mem_misses (t : Tail) (bs : List Ball) (n : Nat) :
    n ∈ misses t bs ↔ n ∈ checks t bs ∧ ¬ Covered bs (t.term n) := by
  simp only [misses,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,Ne,covered_iff]

/-- Every uncovered index is preceded or matched by an uncovered candidate.
    The finite test set has one index per ball plus the initial index. -/
theorem witness (t : Tail) (bs : List Ball) (n : Nat) (h : ¬ Covered bs (t.term n)) :
    ∃ k ∈ misses t bs, k ≤ n := by
  induction n with
  | zero => exact ⟨0,(mem_misses _ _ _).mpr ⟨by simp [checks],h⟩,Nat.le_refl _⟩
  | succ n ih =>
    by_cases prev : Covered bs (t.term n)
    · obtain ⟨B,hB,hprev⟩ := prev
      have ex := exit_exact t B n hprev fun g => h ⟨B,hB,g⟩
      have mem : n+1 ∈ checks t bs :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨B,hB,ex⟩)
      exact ⟨_,(mem_misses _ _ _).mpr ⟨mem,h⟩,Nat.le_refl _⟩
    obtain ⟨k,hk,hkn⟩ := ih prev
    exact ⟨k,hk,by omega⟩

def FirstMiss (t : Tail) (bs : List Ball) (n : Nat) : Prop :=
  ¬ Covered bs (t.term n) ∧ ∀ m, ¬ Covered bs (t.term m) → n ≤ m

theorem gap_iff (t : Tail) (bs : List Ball) (n : Nat) :
    gap t bs = some n ↔ FirstMiss t bs n := by
  rw [gap,List.min?_eq_some_iff]
  constructor
  · intro h
    refine ⟨((mem_misses _ _ _).mp h.1).2,fun m hm => ?_⟩
    obtain ⟨k,hk,hkm⟩ := witness t bs m hm
    exact Nat.le_trans (h.2 k hk) hkm
  · intro h
    have least (k : Nat) (hk : k ∈ misses t bs) := h.2 k ((mem_misses _ _ _).mp hk).2
    obtain ⟨k,hk,hkn⟩ := witness t bs n h.1
    exact ⟨Nat.le_antisymm hkn (least k hk) ▸ hk,least⟩

theorem no_gap_iff (t : Tail) (bs : List Ball) :
    gap t bs = none ↔ ∀ n, Covered bs (t.term n) := by
  rw [gap,List.min?_eq_none_iff,List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h n
    apply Classical.byContradiction
    intro hn
    obtain ⟨k,hk,_⟩ := witness t bs n hn
    exact h k hk
  · exact fun h k hk => ((mem_misses _ _ _).mp hk).2 (h k)

theorem covers_iff (ts : List Tail) (bs : List Ball) :
    Covers ts bs ↔ ts.all (fun t => (gap t bs).isNone) := by
  simp only [List.all_eq_true,Option.isNone_iff_eq_none,no_gap_iff]
  constructor
  · exact fun h t ht n => h _ ⟨t,ht,n,rfl⟩
  · rintro h x ⟨t,ht,n,rfl⟩
    exact h t ht n

open Classical in
noncomputable def first (t : Tail) (bs : List Ball) : Option Nat :=
  if h : ∃ n, FirstMiss t bs n then some (Classical.choose h) else none

theorem first_exact (t : Tail) (bs : List Ball) : first t bs = gap t bs := by
  rw [first]
  split
  · rename_i h
    exact ((gap_iff _ _ _).mpr (Classical.choose_spec h)).symm
  · rename_i h
    cases e : gap t bs with
    | none => rfl
    | some n => exact (h ⟨n,(gap_iff _ _ _).mp e⟩).elim

inductive Query where
  | compact
  | missing
  | covers (bs : List Ball)
  | gaps (bs : List Ball)

def tail (a b : Option Rat) : Option Tail := do return ⟨← a,← b⟩
def ball (c r : Option Rat) : Option Ball := do return ⟨← c,← r⟩

open Classical in
noncomputable def Query.read (ts : List Tail) : Query → List (Option Rat)
  | .compact => [some (if IsCompact (region ts) then 1 else 0)]
  | .missing => ts.map fun t => if region ts t.a then none else some t.a
  | .covers bs => [some (if Covers ts bs then 1 else 0)]
  | .gaps bs => ts.map fun t => (first t bs).map t.term

def Query.eval (ts : List Tail) : Query → List (Option Rat)
  | .compact => [some (if ts.all (fun t => contains ts t.a) then 1 else 0)]
  | .missing => ts.map fun t => if contains ts t.a then none else some t.a
  | .covers bs => [some (if ts.all (fun t => (gap t bs).isNone) then 1 else 0)]
  | .gaps bs => ts.map fun t => (gap t bs).map t.term

theorem Query.correct (ts : List Tail) (q : Query) : q.read ts = q.eval ts := by
  classical
  cases q with
  | compact => simp only [read,eval,compact_iff,List.all_eq_true,contains_iff]
  | missing => simp only [read,eval,contains_iff]
  | covers => simp only [read,eval,covers_iff]
  | gaps => simp only [read,eval,first_exact]

theorem missing_iff (ts : List Tail) (x : Rat) :
    some x ∈ Query.missing.eval ts ↔ Adherent (region ts) x ∧ ¬ region ts x := by
  classical
  rw [← Query.correct,Query.read,List.mem_map,closure]
  constructor
  · rintro ⟨t,ht,h⟩
    split at h
    · contradiction
    · rename_i hn
      cases Option.some.inj h
      exact ⟨⟨t,ht,.inl rfl⟩,hn⟩
  · rintro ⟨⟨t,ht,rfl|h⟩,hn⟩
    · exact ⟨t,ht,by simp [hn]⟩
    · exact (hn ⟨t,ht,h⟩).elim

noncomputable def reading (ts : List (Option Tail)) (qs : List (Option Query)) :=
  (ts.mapM id).toList.flatMap fun s => qs.reduceOption.flatMap (Query.read s)

def solve (ts : List (Option Tail)) (qs : List (Option Query)) :=
  (ts.mapM id).toList.flatMap fun s => qs.reduceOption.flatMap (Query.eval s)

theorem exact (ts : List (Option Tail)) (qs : List (Option Query)) :
    reading ts qs = solve ts qs := by
  have eq (s : List Tail) : Query.read s = Query.eval s := funext (Query.correct s)
  simp only [reading,solve,eq]

end Problema.Compact

namespace Problema.Standard.Compactness

structure Input where
  tails : List (Option Compact.Tail)
  queries : List (Option Compact.Query)
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Compact.reading i.tails i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Compact.solve i.tails i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Compact.exact i.tails i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Compactness
