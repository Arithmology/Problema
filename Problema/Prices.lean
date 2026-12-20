import Problema.Reformulation

/- Price the quota at t. Every selected item incurs the same surcharge.
   Dropping the quota after subtracting that charge gives a lower bound,
   valid for arbitrary signed costs and including ties. -/
namespace Problema.Counting
open Sets Coloring Logic

def floorCost (pair neg : Bool) (t : Int) : Nat → List Int → Int
  | 0, _ => 0
  | n+1, w =>
    let a := signed neg (w.headD 0) - t
    let b := if pair then signed neg (w.tail.headD 0) else 0
    min a b + floorCost pair neg t n (if pair then w.tail.tail else w.tail)

private theorem subset_bound (neg : Bool) (t : Int) (bs : List Bool) (w : List Int) :
    floorCost false neg t bs.length w + (bs.count true : Int)*t ≤ signed neg (dot bs w) := by
  induction bs generalizing w with
  | nil => cases neg <;> simp [floorCost,dot,signed]
  | cons b bs ih =>
    specialize ih w.tail
    have le₁ := Int.min_le_left (signed neg (w.headD 0)-t) 0
    have le₂ := Int.min_le_right (signed neg (w.headD 0)-t) 0
    cases b <;> cases neg <;>
      simp [floorCost,dot,signed,Int.add_mul] at * <;> omega

private theorem word_bound (neg : Bool) (t : Int) {n : Nat}
    (f : Fin n → Fin 2) (w : List Int) :
    floorCost true neg t n w + ((List.ofFn f).count 0 : Int)*t ≤
      signed neg (dot (entries (paint f)) w) := by
  induction n generalizing w with
  | zero => cases neg <;> simp [floorCost,dot,signed,entries]
  | succ n ih =>
    let g : Fin n → Fin 2 := fun i => f i.succ
    specialize ih g w.tail.tail
    have le₁ := Int.min_le_left (signed neg (w.headD 0)-t) (signed neg (w.tail.headD 0))
    have le₂ := Int.min_le_right (signed neg (w.headD 0)-t) (signed neg (w.tail.headD 0))
    have split : entries (paint f) = decide (f 0 = 0) :: decide (f 0 = 1) :: entries (paint g) := by
      unfold entries
      rw [List.ofFn_succ,List.flatMap_cons]
      rw [show List.ofFn (paint f 0) = [decide (f 0 = 0),decide (f 0 = 1)] from by
        rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]; rfl]
      rfl
    rw [split,show List.ofFn f = f 0 :: List.ofFn g from List.ofFn_succ]
    have h : f 0 = 0 ∨ f 0 = 1 := by omega
    rcases h with h | h <;> cases neg <;>
      simp [h,floorCost,dot,signed,Int.add_mul] at * <;> omega

variable {X : Type} {p : X → Prop} {cost : X → Int} {n : Nat}

theorem cheapestSet (g : X → Grid n 1) (k t : Int) (neg : Bool) (w : List Int)
    (test : (fun x => exactly k (g x)) = p)
    (objective : (fun x => signed neg (dot (entries (g x)) w)) = cost)
    (x : X) (hx : p x) (tight : cost x = floorCost false neg t n w + k*t) :
    (Ask.optimize p cost).valid x := by
  refine ⟨hx,fun y hy => ?_⟩
  rw [← test] at hy
  change exactly k (g y) at hy
  simp only [exactly,checkSize_eq,Nat.zero_add,decide_eq_true_eq] at hy
  change ((entries (g y)).count true : Int) = k at hy
  have h := subset_bound neg t (entries (g y)) w
  rw [show (entries (g y)).length = n by rw [Words.entries,List.length_ofFn],hy] at h
  rw [tight,← objective]
  exact h

theorem cheapestWord (g : X → Grid n 2) (k t : Int) (neg : Bool) (w : List Int)
    (test : (fun x => Arrangement.check (g x) (quota n k) = true) = p)
    (objective : (fun x => signed neg (dot (entries (g x)) w)) = cost)
    (x : X) (hx : p x) (tight : cost x = floorCost true neg t n w + k*t) :
    (Ask.optimize p cost).valid x := by
  refine ⟨hx,fun y hy => ?_⟩
  rw [← test] at hy
  obtain ⟨f,hm,eq⟩ := (Arrangement.check_iff _ _).mp hy
  have hc : Int.ofNat ((List.ofFn f).count 0) = k := hm 0
  have h := word_bound neg t f w
  rw [tight,← objective]
  dsimp only
  rw [← eq,← hc]
  exact h

private theorem length_word {m : Nat} (f : Fin n → Fin m) :
    (entries (paint f)).count true = n := by
  induction n with
  | zero => simp [entries]
  | succ n ih =>
    have h : (List.ofFn (paint f 0)).count true = 1 := by
      have e : List.ofFn (paint f 0) = (List.finRange m).map (fun c => decide (f 0 = c)) := by
        apply List.ext_getElem <;> simp [paint]
      rw [e]
      have aux (xs : List (Fin m)) :
          (xs.map (fun c => decide (f 0 = c))).count true = xs.count (f 0) := by
        induction xs with
        | nil => rfl
        | cons a xs ih =>
          by_cases eq : f 0 = a
          · subst a; simp [ih]
          · simp [eq,Ne.symm eq,ih]
      rw [aux,(List.nodup_finRange m).count,ite_eq_left (List.mem_finRange _)]
    unfold entries
    rw [List.ofFn_succ,List.flatMap_cons,List.count_append,h]
    have := ih (fun i => f i.succ)
    exact (congrArg (1 + ·) this).trans (Nat.add_comm _ _)

theorem wordSize {m : Nat} (g : X → Grid n m) (q : Fin m → Int) (test : Nat → Bool)
    {claim : X → Prop}
    (rule : (fun x => Arrangement.check (g x) q = true) = p)
    (read : (fun x => checkSize test (entries (g x)) 0 = true) = claim)
    (ok : test n = true) : ∀ x, p x → claim x := by
  subst p claim
  intro x hx
  obtain ⟨f,_,e⟩ := (Arrangement.check_iff _ _).mp hx
  rw [← e,checkSize_eq,Nat.zero_add,length_word]
  exact ok

theorem rowSize {m : Nat} (g : X → Grid n m) (q : Fin m → Int) (test : Nat → Bool)
    (i : Fin n) {claim : X → Prop}
    (rule : (fun x => Arrangement.check (g x) q = true) = p)
    (read : (fun x => checkSize test (entries (row (g x) i)) 0 = true) = claim)
    (ok : test 1 = true) : ∀ x, p x → claim x := by
  subst p claim
  intro x hx
  obtain ⟨f,_,e⟩ := (Arrangement.check_iff _ _).mp hx
  have h := length_word (n := 1) (fun _ => f i)
  have he : entries (row (paint f) i) = entries (paint (v := 1) (fun _ => f i)) := by
    rw [Words.entries]
    unfold entries
    rw [List.ofFn_succ,List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,List.append_nil]
    rfl
  rw [← e,checkSize_eq,Nat.zero_add,he,h]
  exact ok

theorem setSize (g : X → Grid n 1) (k : Nat) (test : Nat → Bool)
    {claim : X → Prop}
    (rule : (fun x => exactly (Int.ofNat k) (g x)) = p)
    (read : (fun x => checkSize test (entries (g x)) 0 = true) = claim)
    (ok : test k = true) : ∀ x, p x → claim x := by
  subst p claim
  intro x hx
  simp only [exactly,checkSize_eq,Nat.zero_add,decide_eq_true_eq,Int.ofNat.injEq] at hx
  rw [checkSize_eq,Nat.zero_add,hx]
  exact ok

end Problema.Counting
