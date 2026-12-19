import Problema.Coloring

namespace Problema.Arrangement
open Sets Coloring

variable {n k : Nat}

/-- Positions are distinct. Copies of a symbol are indistinguishable. -/
def Matches (q : Fin k → Int) (f : Fin n → Fin k) : Prop :=
  ∀ c, Int.ofNat ((List.ofFn f).count c) = q c

def frequency (a : Grid n k) (c : Fin k) (q : Int) :=
  checkSize (fun t => decide (Int.ofNat t = q)) (List.ofFn (fun i => a i c)) 0

/-- Each position contributes once, including when a symbol repeats. -/
theorem sum_counts (xs : List (Fin k)) :
    ((List.finRange k).map fun c => Int.ofNat (xs.count c)).sum = Int.ofNat xs.length := by
  induction xs with
  | nil =>
    generalize List.finRange k = cs
    induction cs <;> simp_all
  | cons x xs ih =>
    have add (cs : List (Fin k)) :
        (cs.map fun c => Int.ofNat ((x::xs).count c)).sum =
        (cs.map fun c => Int.ofNat (xs.count c)).sum + Int.ofNat (cs.count x) := by
      induction cs with
      | nil => rfl
      | cons c cs h =>
        rw [List.map_cons, List.sum_cons, h, List.map_cons, List.sum_cons]
        by_cases e : c = x
        · subst c
          simp
          omega
        · simp [e, Ne.symm e, Int.add_assoc]
    rw [add, ih, (List.nodup_finRange k).count, ite_eq_left (List.mem_finRange x)]
    simp

/-- On total functions the first quota follows from the sum and the rest. -/
theorem balance (q : Fin k → Int) (f : Fin n → Fin k) :
    Matches q f ↔ ((List.finRange k).map q).sum = Int.ofNat n ∧
      ∀ c ∈ (List.finRange k).tail, Int.ofNat ((List.ofFn f).count c) = q c := by
  have sum := sum_counts (List.ofFn f)
  rw [List.length_ofFn] at sum
  constructor
  · intro h
    exact ⟨by rwa [← funext h], fun c _ => h c⟩
  · rintro ⟨amount,rest⟩ c
    have mem := List.mem_finRange c
    cases e : List.finRange k with
    | nil => simp [e] at mem
    | cons x xs =>
      rw [e, List.tail_cons] at rest
      rw [e, List.map_cons, List.sum_cons, List.map_congr_left rest] at sum
      rw [e, List.map_cons, List.sum_cons] at amount
      rcases List.mem_cons.mp (e ▸ mem : c ∈ x::xs) with rfl | hc
      · omega
      · exact rest c hc

/-- Check the sum even for an empty alphabet or signed quotas. -/
def check (a : Grid n k) (q : Fin k → Int) :=
  bif decide (((List.finRange k).map q).sum = Int.ofNat n) then
    (List.finRange k).tail.foldr
      (fun c rest => bif frequency a c (q c) then rest else false) (total a)
  else false

theorem frequency_iff (f : Fin n → Fin k) (c : Fin k) (q : Int) :
    frequency (paint f) c q = true ↔ Int.ofNat ((List.ofFn f).count c) = q := by
  have eq : (List.ofFn (fun i => paint f i c)).count true = (List.ofFn f).count c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.count_cons, List.count_cons]
      congr 1
      exact ih (fun i => f i.succ)
  simp [frequency, checkSize_eq, eq]

theorem check_iff (a : Grid n k) (q : Fin k → Int) :
    check a q = true ↔ ∃ f, Matches q f ∧ paint f = a := by
  have fold (cs : List (Fin k)) :
      cs.foldr (fun c rest => bif frequency a c (q c) then rest else false) (total a) = true
        ↔ total a = true ∧ ∀ c ∈ cs, frequency a c (q c) = true := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      rw [List.foldr_cons]
      cases h : frequency a c (q c)
      · simp [h]
      · simp only [Bool.cond_true, ih, List.forall_mem_cons, h, true_and]
  by_cases sum : ((List.finRange k).map q).sum = Int.ofNat n
  · simp only [check, sum, decide_true, Bool.cond_true, fold, total_iff, balance, true_and]
    constructor
    · rintro ⟨⟨f,rfl⟩,h⟩
      exact ⟨f, fun c hc => (frequency_iff _ _ _).mp (h c hc), rfl⟩
    · rintro ⟨f,h,rfl⟩
      exact ⟨⟨f,rfl⟩, fun c hc => (frequency_iff _ _ _).mpr (h c hc)⟩
  · simp only [check, balance, sum, decide_false, Bool.cond_false, false_and,
      Bool.false_eq_true, exists_false]

theorem check_paint (f : Fin n → Fin k) (q : Fin k → Int) :
    check (paint f) q = true ↔ Matches q f := by
  rw [check_iff]
  exact ⟨fun ⟨_,h,e⟩ => paint_injective e ▸ h, fun h => ⟨f,h,rfl⟩⟩

/-- Prescribing the multiplicities of any word means precisely permutation
    of that word, even if some symbols repeat or never occur. -/
theorem word_iff (f : Fin n → Fin k) (xs : List (Fin k)) :
    check (paint f) (fun c => Int.ofNat (xs.count c)) = true ↔ (List.ofFn f).Perm xs := by
  rw [check_paint, List.perm_iff_count]
  exact forall_congr' fun _ => ⟨Int.ofNat.inj, congrArg Int.ofNat⟩

theorem permutation_iff (f : Fin n → Fin k) :
    check (paint f) (fun _ => 1) = true ↔
      Function.Injective f ∧ ∀ c, ∃ i, f i = c := by
  rw [check_paint]
  have nodup : (List.ofFn f).Nodup ↔ Function.Injective f := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    constructor
    · intro h i j e
      exact Fin.ext (h i.val j.val (by simp) (by simp) (by simpa using e))
    · intro h i j hi hj e
      rw [List.getElem_ofFn, List.getElem_ofFn] at e
      exact congrArg Fin.val (h e)
  constructor
  · intro h
    have once (c : Fin k) : (List.ofFn f).count c = 1 := by
      exact Int.ofNat.inj (h c)
    have mem (c : Fin k) : c ∈ List.ofFn f := List.count_pos_iff.mp (by rw [once]; decide)
    exact ⟨nodup.mp (List.nodup_iff_count_eq_ite.mpr (fun c => by simp [once, mem])),
      fun c => List.mem_ofFn.mp (mem c)⟩
  · rintro ⟨hi,hs⟩ c
    rw [(nodup.mpr hi).count, ite_eq_left (List.mem_ofFn.mpr (hs c))]
    rfl

/-- No choices of hidden copy indices. The extra predicate can enforce
    restrictions on positions, adjacency, fixed points or other features. -/
theorem count_iff (q : Fin k → Int) (p : Grid n k → Prop) (m : Nat) :
    (Ask.count (fun f => Matches q f ∧ p (paint f))).valid (some m) ↔
    (Ask.count (fun a => check a q = true ∧ p a)).valid (some m) := by
  have free (f : Fin n → Fin k) : Proper (fun _ _ => false) f := by simp [Proper]
  have eq (a : Grid n k) :
      (Coloring.check a (fun _ _ => false) = true ∧ check a q = true ∧ p a) ↔
      (check a q = true ∧ p a) := by
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨f,_,rfl⟩ := (check_iff _ _).mp h.1
    exact (Coloring.check_paint _ _).mpr (free f)
  simpa only [eq, check_paint, free, true_and] using
    Coloring.count_iff (fun _ _ => false) (fun a => check a q = true ∧ p a) m

end Problema.Arrangement
