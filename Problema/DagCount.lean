import Problema.Counting
import Problema.Graph

/- Count labeled acyclic digraphs by imposing and excluding sources.
   The size of an intersection depends only on the number of sources forced. -/
namespace Problema.Counting.Dag
open Sets Graph

variable {n : Nat}
abbrev Vertices (n : Nat) := List (Fin n)

private def On (vs : Vertices n) (g : Grid n n) :=
  Acyclic g ∧ ∀ i j, g i j = true → i ∈ vs ∧ j ∈ vs

private def Source (g : Grid n n) (j : Fin n) := ∀ i, g i j ≠ true

private theorem exists_source {vs : Vertices n} {g : Grid n n} (hg : On vs g)
    (v : Fin n) (hv : v ∈ vs) : ∃ j ∈ vs, Source g j := by
  have aux (xs : Vertices n) (sub : xs ⊆ vs) :
      ∃ j ∈ vs, ∀ i ∈ xs, ¬ Walk g i j := by
    induction xs with
    | nil => exact ⟨v,hv,by simp⟩
    | cons x xs ih =>
      obtain ⟨j,hj,h⟩ := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      by_cases e : Walk g x j
      · refine ⟨x,sub (by simp),?_⟩
        intro i hi w
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hg.1 i w
        · exact h i hi (.join w e)
      · exact ⟨j,hj,by simpa [e] using h⟩
  obtain ⟨j,hj,h⟩ := aux vs (fun _ hx => hx)
  exact ⟨j,hj,fun i e => h i (hg.2 _ _ e).1 (.edge e)⟩

private def Free {X : Type} (xs : List X) (f : X → Bool) := ∀ i, f i = true → i ∈ xs

private theorem free {X : Type} [DecidableEq X] (xs : List X) (d : xs.Nodup) :
    Size (Free xs) (2^xs.length) := by
  induction xs with
  | nil =>
    rw [List.length_nil, Nat.pow_zero]
    apply single (fun _ => false)
    intro f
    simp [Free, funext_iff]
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp d
    have choices : Size (fun _ : Bool => True) 2 :=
      ⟨[false,true],by decide,by intro b; cases b <;> simp,rfl⟩
    rw [List.length_cons, Nat.pow_succ]
    refine ((ih nd).product choices).via
      (fun z i => if i = x then z.2 else z.1 i)
      (fun f => ((fun i => if i = x then false else f i), f x)) ?_ ?_ ?_
    · rintro ⟨f,b⟩ ⟨h,_⟩
      have off : f x = false := Bool.eq_false_iff.mpr (fun e => fresh (h x e))
      apply Prod.ext
      · funext i
        by_cases e : i = x <;> simp [e,off]
      · simp
    · rintro ⟨f,b⟩ ⟨h,_⟩ i
      by_cases e : i = x
      · simp [e]
      · simpa [e] using h i
    · intro f h
      refine ⟨⟨?_,trivial⟩,?_⟩
      · intro i
        by_cases e : i = x
        · simp [e]
        · simpa [e] using h i
      · funext i; by_cases e : i = x <;> simp [e]

private def rest (vs ss : Vertices n) := vs.filter fun x => decide (x ∉ ss)

private theorem rest_len {vs ss : Vertices n} (dv : vs.Nodup) (ds : ss.Nodup)
    (sub : ss ⊆ vs) : (rest vs ss).length = vs.length - ss.length := by
  have d : (ss ++ rest vs ss).Nodup := by
    refine List.nodup_append.mpr ⟨ds, dv.sublist List.filter_sublist, ?_⟩
    rintro a ha _ hb rfl
    simp [rest,ha] at hb
  have e : (ss ++ rest vs ss).Perm vs := by
    apply (List.perm_ext_iff_of_nodup d dv).mpr
    intro x
    by_cases h : x ∈ ss
    · simp [h,sub h]
    · simp [rest,h]
  rw [← e.length_eq, List.length_append, Nat.add_sub_cancel_left]

private def combine (ss : Vertices n) (z : Grid n n × (Fin n × Fin n → Bool)) :
    Grid n n := fun i j => if i ∈ ss then z.2 (i,j) else z.1 i j

private def separate (ss : Vertices n) (g : Grid n n) :=
  ((fun i j => if i ∈ ss then false else g i j),
   fun t : Fin n × Fin n => if t.1 ∈ ss then g t.1 t.2 else false)

private theorem forced {vs ss : Vertices n} (dv : vs.Nodup) (ds : ss.Nodup)
    (sub : ss ⊆ vs) {m : Nat} (smaller : Size (On (rest vs ss)) m) :
    Size (fun g => On vs g ∧ ∀ j ∈ ss, Source g j)
      (m * 2^(ss.length * (vs.length - ss.length))) := by
  let edges := (Domain.ofList ss ds).product
    (Domain.ofList (rest vs ss) (dv.sublist List.filter_sublist))
  have mem (i j) : (i,j) ∈ edges.values ↔ i ∈ ss ∧ j ∈ vs ∧ j ∉ ss := by
    rw [edges.mem]
    simp [edges, Domain.product,Domain.ofList,rest]
  have len : edges.values.length = ss.length * (vs.length - ss.length) := by
    change (ss.flatMap (fun x => (rest vs ss).map (Prod.mk x))).length = _
    have aux (xs : Vertices n) : (xs.flatMap (fun x => (rest vs ss).map (Prod.mk x))).length =
        xs.length * (vs.length - ss.length) := by
      induction xs <;> simp_all [Nat.succ_mul, rest_len dv ds sub, Nat.add_comm]
    exact aux ss
  rw [← len]
  refine (smaller.product (free edges.values edges.distinct)).via (combine ss) (separate ss) ?_ ?_ ?_
  · rintro ⟨g,f⟩ ⟨hg,hf⟩
    apply Prod.ext
    · funext i j
      by_cases h : i ∈ ss
      · have off : g i j = false := Bool.eq_false_iff.mpr fun e =>
          (of_decide_eq_true (List.mem_filter.mp (hg.2 _ _ e).1).2) h
        simp [combine,separate,h,off]
      · simp [combine,separate,h]
    · funext ⟨i,j⟩
      by_cases h : i ∈ ss
      · simp [combine,separate,h]
      · have off : f (i,j) = false := Bool.eq_false_iff.mpr fun e =>
          h (((mem i j).mp (hf _ e)).1)
        simp [combine,separate,h,off]
  · rintro ⟨g,f⟩ ⟨hg,hf⟩
    have edge (i j) (e : combine ss (g,f) i j = true) :
        (i ∈ vs ∧ j ∈ vs) ∧ j ∉ ss ∧ (i ∉ ss → g i j = true) := by
      by_cases h : i ∈ ss
      · have a := (mem i j).mp (hf _ (by simpa [combine,h] using e))
        exact ⟨⟨sub h,a.2.1⟩,a.2.2,by simp [h]⟩
      · have a : g i j = true := by simpa [combine,h] using e
        have b := hg.2 i j a
        simp [rest] at b
        exact ⟨⟨b.1.1,b.2.1⟩,b.2.2,fun _ => a⟩
    have walk {i j} (w : Walk (combine ss (g,f)) i j) :
        j ∉ ss ∧ (i ∉ ss → Walk g i j) := by
      induction w with
      | edge e =>
        have a := (edge _ _ e).2
        exact ⟨a.1,fun h => .edge (a.2 h)⟩
      | join _ _ a b => exact ⟨b.1,fun h => .join (a.2 h) (b.2 a.1)⟩
    refine ⟨⟨fun i w => hg.1 i ((walk w).2 (walk w).1),fun i j e => (edge i j e).1⟩,
      fun j hj i e => (edge i j e).2.1 hj⟩
  · rintro g ⟨hg,hs⟩
    have edge {i j} (e : (separate ss g).1 i j = true) : g i j = true ∧ i ∉ ss := by
      by_cases h : i ∈ ss
      · simp [separate,h] at e
      · exact ⟨by simpa [separate,h] using e,h⟩
    have walk {i j} (w : Walk (separate ss g).1 i j) : Walk g i j := by
      induction w with
      | edge e => exact .edge (edge e).1
      | join _ _ a b => exact .join a b
    refine ⟨⟨⟨fun i w => hg.1 i (walk w),?_⟩,?_⟩,?_⟩
    · intro i j e
      have a := edge e
      have b := hg.2 i j a.1
      have c : j ∉ ss := fun h => hs j h i a.1
      simp [rest,b,a.2,c]
    · rintro ⟨i,j⟩ e
      rw [mem]
      by_cases h : i ∈ ss
      · have a : g i j = true := by simpa [separate,h] using e
        exact ⟨h,(hg.2 _ _ a).2,fun b => hs j b i a⟩
      · simp [separate,h] at e
    · funext i j
      by_cases h : i ∈ ss <;> simp [combine,separate,h]


/-- Require s specified sources and forbid f other vertices from being sources.
    Excluding a vertex subtracts the class in which it too is a source. -/
def avoid (d : Nat → Nat) (v s : Nat) : Nat → Nat
  | 0 => d (v-s) * 2^(s*(v-s))
  | f+1 => avoid d v s f - avoid d v (s+1) f

private def Class (vs ss fs : Vertices n) (g : Grid n n) :=
  (On vs g ∧ ∀ j ∈ ss, Source g j) ∧ ∀ j ∈ fs, ¬ Source g j

private theorem intersection {vs : Vertices n} (dv : vs.Nodup) {d : Nat → Nat}
    (small : ∀ us : Vertices n, us.Nodup → us.length < vs.length → Size (On us) (d us.length))
    (ss fs : Vertices n) (pos : 0 < ss.length)
    (ds : ss.Nodup) (df : fs.Nodup) (sub : ss ⊆ vs) (aux : fs ⊆ vs)
    (apart : ∀ i ∈ fs, i ∉ ss) :
    Size (Class vs ss fs) (avoid d vs.length ss.length fs.length) := by
  induction fs generalizing ss with
  | nil =>
    have e := rest_len dv ds sub
    have lt := ds.length_le_of_subset sub
    have h := small (rest vs ss) (dv.sublist List.filter_sublist) (by omega)
    rw [e] at h
    exact (forced dv ds sub h).congr fun g => by simp [Class]
  | cons x fs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp df
    have sub' : fs ⊆ vs := fun _ h => aux (List.mem_cons_of_mem _ h)
    have dis : ∀ i ∈ fs, i ∉ ss := fun i h => apart i (List.mem_cons_of_mem _ h)
    have a := ih ss pos ds nd sub sub' dis
    have b := ih (x::ss) (by simp) (List.nodup_cons.mpr ⟨apart x (by simp),ds⟩) nd
      (by intro i hi; rcases List.mem_cons.mp hi with rfl|e; exact aux (by simp); exact sub e)
      sub' (by
        intro i hi hx
        rcases List.mem_cons.mp hx with rfl|e
        · exact fresh hi
        · exact dis i hi e)
    refine (a.sub b ?_).congr ?_
    · rintro g ⟨⟨hg,s⟩,f⟩
      exact ⟨⟨hg,fun j hj => s j (List.mem_cons_of_mem _ hj)⟩,f⟩
    · intro g
      simp only [Class,List.forall_mem_cons]
      grind

/-- Count by the first source, so no DAG is counted once per topological order. -/
def first (d : Nat → Nat) (v : Nat) :=
  ((List.range v).map (avoid d v 1)).sum

private theorem first_size {vs : Vertices n} (dv : vs.Nodup) (ne : vs ≠ [])
    {d : Nat → Nat}
    (small : ∀ us : Vertices n, us.Nodup → us.length < vs.length → Size (On us) (d us.length)) :
    Size (On vs) (first d vs.length) := by
  have aux (xs : Vertices n) (nd : xs.Nodup) (sub : xs ⊆ vs) :
      Size (fun g => On vs g ∧ ∃ x ∈ xs, Source g x)
        (((List.range xs.length).map (avoid d vs.length 1)).sum) := by
    induction xs with
    | nil =>
      simp only [List.length_nil,List.range_zero,List.map_nil,List.sum_nil]
      exact empty (by simp)
    | cons x xs ih =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
      have tail : xs ⊆ vs := fun _ h => sub (List.mem_cons_of_mem _ h)
      have h := intersection dv small [x] xs (by simp) (by simp) nd
        (by simpa using (show x ∈ vs from sub (by simp))) tail
        (by intro i hi; simp; exact fun e => fresh (e ▸ hi))
      rw [List.length_cons,List.range_succ,List.map_append,List.sum_append,
          List.map_singleton,List.sum_singleton]
      refine ((ih nd tail).add h ?_).congr ?_
      · rintro g ⟨_,j,hj,s⟩ ⟨_,f⟩
        exact f _ hj s
      · intro g
        simp only [Class,List.mem_cons]
        grind
  refine (aux vs dv (.refl _)).congr ?_
  intro g
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil vs ne
  exact ⟨And.left,fun h => ⟨h,exists_source h v hv⟩⟩

def compute : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 1
  | fuel+1, v+1 => first (compute fuel) (v+1)

private theorem computed (fuel : Nat) (vs : Vertices n) (dv : vs.Nodup) (lt : vs.length < fuel) :
    Size (On vs) (compute fuel vs.length) := by
  induction fuel generalizing vs with
  | zero => omega
  | succ k ih =>
    cases vs with
    | nil =>
      apply single (fun _ _ => false)
      intro g
      constructor
      · intro h; funext i j
        exact Bool.eq_false_iff.mpr fun e => List.not_mem_nil ((h.2 i j e).1)
      · rintro rfl
        have no {i j : Fin n} (w : Walk (fun _ _ => false) i j) : False := by
          induction w with
          | edge e => contradiction
          | join _ _ a _ => exact a
        exact ⟨fun _ h => no h, by simp⟩
    | cons v vs =>
      rw [List.length_cons, compute]
      exact first_size dv (by simp) (fun us h e => ih us h (by omega))

def count (n : Nat) := compute (n+1) n

theorem correct (n : Nat) : Size (fun g : Grid n n => acyclic g = true) (count n) := by
  have h := computed (n+1) (List.finRange n) (List.nodup_finRange n) (by simp)
  rw [List.length_finRange] at h
  exact h.congr fun g => by simp [On,acyclic_iff]

/-- Every diagonal entry is false, so a row bound of n−1 is redundant. -/
theorem degree {g : Grid n n} (h : acyclic g = true) (i : Fin n) :
    (List.ofFn (g i)).count true < n := by
  have l := List.count_le_length (a := true) (l := List.ofFn (g i))
  rw [List.length_ofFn] at l
  apply Nat.lt_of_le_of_ne l
  intro eq
  have e := List.count_eq_length.mp (eq.trans List.length_ofFn.symm)
  exact (acyclic_iff g).mp h i (.edge (e _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).symm)

end Problema.Counting.Dag
