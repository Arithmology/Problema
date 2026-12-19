import Problema.Counting
import Problema.Network
import Problema.Coloring

namespace Problema.Counting.Rooks
open Sets Network

variable {m n : Nat}

/-- Skip the worker, or choose one of the free jobs and remove it.
    The factor n restores the multiplicity of the equal-size branches. -/
def count : Nat → Nat → Nat
  | 0, _ => 1
  | m+1, n => count m n + n * count m (n-1)

private def Fits (js : List (Fin n)) (g : Grid m n) :=
  Matching g ∧ ∀ i j, g i j = true → j ∈ js

private def tail (g : Grid (m+1) n) : Grid m n := fun i => g i.succ

private theorem fixed (p : Grid m n → Prop) {k : Nat} (h : Size p k) (r : Fin n → Bool) :
    Size (fun g : Grid (m+1) n => g 0 = r ∧ p (tail g)) k := by
  refine h.via (fun g => Fin.cases (motive := fun _ => Fin n → Bool) r g) tail (fun _ _ => rfl)
    (fun _ hg => ⟨rfl,hg⟩) ?_
  rintro g ⟨e,ok⟩
  refine ⟨ok,?_⟩
  funext i; cases i using Fin.cases
  · exact e.symm
  · rfl

private def takeJob (j : Fin n) (i : Fin n) := decide (i = j)

private theorem row_iff (r : Fin n → Bool) :
    (List.ofFn r).count true ≤ 1 ↔ r = (fun _ => false) ∨ ∃ j, r = takeJob j := by
  have one (f : Fin n → Bool) : (List.ofFn f).count true = 1 ↔ Coloring.single f = true := by
    clear r
    induction n with
    | zero => simp [Coloring.single]
    | succ n ih =>
      rw [List.ofFn_succ,Coloring.single]
      cases h : f 0
      · simp [ih]
      · simp [Coloring.clear_iff,List.count_eq_zero,List.mem_ofFn]
  have zero : (List.ofFn r).count true = 0 ↔ r = (fun _ => false) := by
    simp [List.count_eq_zero,List.mem_ofFn,funext_iff]
  rw [show (List.ofFn r).count true ≤ 1 ↔
      (List.ofFn r).count true = 0 ∨ (List.ofFn r).count true = 1 by omega,
      zero,one,Coloring.single_iff]
  have e (i j : Fin n) : decide (i = j) = decide (j = i) := by
    by_cases h : i = j <;> simp [h, Ne.symm]
  apply or_congr Iff.rfl
  apply exists_congr
  intro j
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [e j i]
  rfl

private theorem split {js : List (Fin n)} (d : js.Nodup) (g : Grid (m+1) n) :
    Fits js g ↔ (g 0 = (fun _ => false) ∧ Fits js (tail g)) ∨
      ∃ j ∈ js, g 0 = takeJob j ∧ Fits (js.erase j) (tail g) := by
  have cols : (∀ j, (List.ofFn (inverse g j)).count true ≤ 1) ↔
      (∀ j, (List.ofFn (inverse (tail g) j)).count true ≤ 1) ∧
      ∀ j, g 0 j = true → ∀ i, tail g i j ≠ true := by
    rw [← forall_and]
    apply forall_congr'
    intro j
    rw [List.ofFn_succ]
    change (g 0 j :: List.ofFn (inverse (tail g) j)).count true ≤ 1 ↔ _
    cases g 0 j with
    | false => simp
    | true =>
      simp only [List.count_cons_self,show ∀ x : Nat, x+1 ≤ 1 ↔ x = 0 by omega,true_implies]
      have h := List.count_eq_zero (l := List.ofFn (inverse (tail g) j)) (a := true)
      simp only [List.mem_ofFn,not_exists,inverse] at h
      exact ⟨fun e => ⟨by rw [e]; decide,h.mp e⟩, fun a => h.mpr a.2⟩
  rw [Fits,Matching,cols,Fin.forall_fin_succ,Fin.forall_fin_succ (P := fun i =>
    ∀ j, g i j = true → j ∈ js),row_iff]
  constructor
  · rintro ⟨⟨⟨z | ⟨j,e⟩,rows⟩,cs,free⟩,allowed,rest⟩
    · exact .inl ⟨z,⟨rows,cs⟩,rest⟩
    · have h : g 0 j = true := by simp [e,takeJob]
      refine .inr ⟨j,allowed _ h,e,⟨rows,cs⟩,fun i k a => d.mem_erase_iff.mpr ⟨?_,rest i k a⟩⟩
      rintro rfl
      exact free k h i a
  · rintro (⟨z,⟨rows,cs⟩,rest⟩ | ⟨j,hj,e,⟨rows,cs⟩,rest⟩)
    · exact ⟨⟨⟨.inl z,rows⟩,cs,by simp [z]⟩,by simp [z],rest⟩
    · refine ⟨⟨⟨.inr ⟨j,e⟩,rows⟩,cs,?_⟩,?_,fun i k h => (d.mem_erase_iff.mp (rest i k h)).2⟩
      · intro k h i a
        exact (d.mem_erase_iff.mp (rest i k a)).1 (by simpa [e,takeJob] using h)
      · intro k h
        have : k = j := by simpa [e,takeJob] using h
        exact this.symm ▸ hj

private theorem size (m : Nat) (js : List (Fin n)) (d : js.Nodup) :
    Size (Fits (m := m) js) (count m js.length) := by
  induction m generalizing js with
  | zero =>
    apply single (fun _ _ => false)
    intro g
    simp [Fits,Matching,funext_iff]
  | succ m ih =>
    have skip := fixed _ (ih js d) (fun _ => false)
    have jobs : Size (fun j => j ∈ js) js.length := ⟨js,d,fun _ => Iff.rfl,rfl⟩
    have take := uniform jobs
      (fun j (g : Grid (m+1) n) => g 0 = takeJob j ∧ Fits (js.erase j) (tail g))
      (m := count m (js.length-1)) (by
        intro j hj
        have h := ih (js.erase j) (d.sublist List.erase_sublist)
        rw [List.length_erase_of_mem hj] at h
        exact fixed _ h _) (by
        intro j k g a b
        have e := congrFun (a.1.symm.trans b.1) j
        simpa [takeJob] using e)
    refine (skip.add take ?_).congr (fun g => (split d g).symm)
    rintro g ⟨e,_⟩ ⟨j,_,h,_⟩
    have a := congrFun (e.symm.trans h) j
    simp [takeJob] at a

theorem correct (m n : Nat) : Size (fun g : Grid m n => matching g = true) (count m n) := by
  have h := size m (List.finRange n) (List.nodup_finRange _)
  rw [List.length_finRange] at h
  exact h.congr fun g => by simp [Fits,matching_iff]

end Problema.Counting.Rooks
