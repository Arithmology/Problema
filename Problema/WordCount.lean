import Problema.Counting
import Problema.Arrangement

namespace Problema.Counting.Words
open Sets

private def nextRow (prev : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => prev (n+1) + nextRow prev n

/-- Choose k places among k + n. Pascal's recurrence never divides. -/
def choose : Nat → Nat → Nat
  | 0 => fun _ => 1
  | k+1 => nextRow (choose k)

variable {X : Type} [DecidableEq X]

private def dropLetter (a : X) (ys : List X) := ys.filter fun x => decide (x ≠ a)

private def Shuffle (a : X) (k : Nat) (xs ys : List X) :=
  ys.count a = k ∧ dropLetter a ys = xs

private theorem length (a : X) (ys : List X) :
    ys.length = ys.count a + (dropLetter a ys).length := by
  induction ys with
  | nil => simp [dropLetter]
  | cons x ys ih =>
    by_cases h : x = a <;> simp [dropLetter,h] at ih ⊢ <;> omega

omit [DecidableEq X] in
private theorem constant (a : X) (ys : List X) (h : ∀ b ∈ ys, b = a) :
    ys = List.replicate ys.length a := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
    rw [List.length_cons,List.replicate_succ]
    rw [h b (by simp), ih (fun c hc => h c (by simp [hc])),List.length_replicate]

private theorem shuffle (a : X) (k : Nat) (xs : List X) (h : a ∉ xs) :
    Size (Shuffle a k xs) (choose k xs.length) := by
  induction k generalizing xs with
  | zero =>
    apply single xs
    intro ys
    constructor
    · rintro ⟨eq,rfl⟩
      have off := List.count_eq_zero.mp eq
      symm
      apply List.filter_eq_self.mpr
      exact fun b hb => decide_eq_true fun he => off (he ▸ hb)
    · rintro rfl
      exact ⟨List.count_eq_zero.mpr h,
        List.filter_eq_self.mpr fun b hb => decide_eq_true fun he => h (he ▸ hb)⟩
  | succ k prev =>
    induction xs with
    | nil =>
      apply single (List.replicate (k+1) a)
      intro ys
      constructor
      · rintro ⟨eq,e⟩
        have l := length a ys
        rw [eq,e,List.length_nil,Nat.add_zero] at l
        rw [← l] at eq ⊢
        exact constant a ys (fun b hb => (List.count_eq_length.mp eq b hb).symm)
      · rintro rfl; simp [Shuffle,dropLetter]
    | cons b xs ih =>
      have ne : b ≠ a := fun e => h (by simp [e])
      have fresh : a ∉ xs := fun hx => h (by simp [hx])
      have cons (p : List X → Prop) (x : X) {n : Nat} (s : Size p n) :
          Size (fun ys => ∃ zs, p zs ∧ x::zs = ys) n :=
        s.image (List.cons x) List.tail (by simp) (fun _ => Iff.rfl)
      have sa := cons _ a (prev (b::xs) h)
      have sb := cons _ b (ih fresh)
      refine (sa.add sb ?_).congr ?_
      · rintro ys ⟨u,_,rfl⟩ ⟨v,_,eq⟩
        exact ne (List.cons.inj eq).1
      · intro ys
        constructor
        · rintro (⟨zs,⟨l,e⟩,rfl⟩|⟨zs,⟨l,e⟩,rfl⟩)
          · simp [Shuffle,dropLetter,l] at e ⊢; exact e
          · simp [Shuffle,dropLetter,l,ne] at e ⊢; exact e
        · rintro ⟨l,e⟩
          cases ys with
          | nil => simp at l
          | cons x ys =>
            by_cases hx : x = a
            · subst x
              exact .inl ⟨ys,⟨by simpa using l,by simpa [dropLetter] using e⟩,rfl⟩
            · simp [dropLetter,hx] at e
              exact .inr ⟨ys,⟨by simpa [List.count_cons,hx] using l,e.2⟩,
                by rw [e.1]⟩

private def Bag (q : X → Nat) (alphabet ys : List X) :=
  ys.length = (alphabet.map q).sum ∧
  ∀ c, ys.count c = if c ∈ alphabet then q c else 0

def ways (q : X → Nat) : List X → Nat
  | [] => 1
  | a::xs => ways q xs * choose (q a) (xs.map q).sum

private theorem words (q : X → Nat) (xs : List X) (nd : xs.Nodup) :
    Size (Bag q xs) (ways q xs) := by
  induction xs with
  | nil => exact single [] (by intro ys; simp [Bag]; grind)
  | cons a xs ih =>
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp nd
    have group := uniform (ih d) (Shuffle a (q a)) (m := choose (q a) (xs.map q).sum)
      (by
        intro ys hy
        have h := hy.2 a
        simp [fresh,List.count_eq_zero] at h
        rw [← hy.1]
        exact shuffle _ _ _ h)
      (fun x z _ h g => h.2.symm.trans g.2)
    refine group.congr ?_
    intro zs
    have l := length a zs
    have keep (c : X) (hc : c ≠ a) : (dropLetter a zs).count c = zs.count c :=
      List.count_filter (by simp [hc])
    constructor
    · rintro ⟨ys,⟨len,values⟩,eq,rfl⟩
      refine ⟨by rw [l,eq,len,List.map_cons,List.sum_cons],fun c => ?_⟩
      by_cases hc : c = a
      · simp [hc,eq]
      · simpa [hc,keep c hc] using values c
    · rintro ⟨len,values⟩
      have ha := values a
      simp at ha
      rw [List.map_cons,List.sum_cons] at len
      refine ⟨_,⟨by omega,?_⟩,ha,rfl⟩
      intro c
      by_cases hc : c = a
      · simp [hc,fresh,List.count_eq_zero,dropLetter]
      · rw [keep c hc]
        simpa [hc] using values c


private theorem indexed {n m : Nat} {Y : Type} [Inhabited Y]
    {p : List Y → Prop} (h : Size p m) (l : ∀ xs, p xs → xs.length = n) :
    Size (fun f : Fin n → Y => p (List.ofFn f)) m := by
  let get := fun (xs : List Y) (i : Fin n) => xs[i.val]?.getD default
  have inv (f : Fin n → Y) : get (List.ofFn f) = f := by
    funext i
    simp [get]
  have rev (xs : List Y) (hx : p xs) : List.ofFn (get xs) = xs := by
    apply List.ext_getElem
    · simp [l xs hx]
    · intro i hi hj
      simp [get,List.getElem?_eq_getElem hj]
  exact h.via get List.ofFn rev (fun xs hx => by rwa [rev xs hx]) (fun f hf => ⟨hf,inv f⟩)

theorem arrangements {n k : Nat} (q : Fin k → Nat) (positive : 0 < k)
    (total : ((List.finRange k).map q).sum = n) :
    Size (fun a : Grid n k => Arrangement.check a (fun c => Int.ofNat (q c)) = true)
      (ways q (List.finRange k)) := by
  letI : Inhabited (Fin k) := ⟨⟨0,positive⟩⟩
  have h := indexed (words q (List.finRange k) (List.nodup_finRange _))
    (n := n) (fun _ hx => hx.1.trans total)
  have matchSize : Size (Arrangement.Matches (n := n) (fun c => Int.ofNat (q c)))
      (ways q (List.finRange k)) :=
    h.congr fun f => by
      simp [Bag,Arrangement.Matches,total]
      exact forall_congr' fun _ => ⟨congrArg Int.ofNat, Int.ofNat.inj⟩
  classical
  let read (a : Grid n k) : Fin n → Fin k :=
    if e : ∃ f, Coloring.paint f = a then Classical.choose e else default
  refine matchSize.image Coloring.paint read ?_ (fun _ => (Arrangement.check_iff _ _))
  intro f _
  have ok : ∃ g, Coloring.paint g = Coloring.paint f := ⟨f,rfl⟩
  simp only [read,dite_eq_left ok]
  exact Coloring.paint_injective (Classical.choose_spec ok)

theorem entries (a : Grid n 1) : Sets.entries a = List.ofFn (fun i => a i 0) := by
  induction n with
  | zero => simp [Sets.entries]
  | succ n ih =>
    rw [Sets.entries, List.ofFn_succ, List.ofFn_succ, List.flatMap_cons]
    have h := ih (fun i => a i.succ)
    rw [Sets.entries] at h
    rw [h]
    simp [List.ofFn_succ]

/-- A fixed-size set has the same choice factor as interleaving two symbols. -/
theorem subsets (n k : Nat) (le : k ≤ n) :
    Size (fun a : Grid n 1 =>
      checkSize (fun t => decide (Int.ofNat t = Int.ofNat k)) (Sets.entries a) 0 = true)
      (choose k (n-k)) := by
  have h := shuffle true k (List.replicate (n-k) false) (by simp)
  rw [List.length_replicate] at h
  have eq (xs : List Bool) :
      Shuffle true k (List.replicate (n-k) false) xs ↔ xs.length = n ∧ xs.count true = k := by
    have l := length true xs
    constructor
    · rintro ⟨a,b⟩
      rw [b,List.length_replicate] at l
      exact ⟨by omega,a⟩
    · rintro ⟨a,b⟩
      refine ⟨b,?_⟩
      have len : (dropLetter true xs).length = n-k := by omega
      exact (constant false _ (by simp [dropLetter])).trans (by rw [len])
  have b := indexed (h.congr eq) (n := n) (fun _ hx => hx.1)
  refine b.via (fun f i _ => f i) (fun a i => a i 0) (by simp) ?_ ?_
  · intro f hf; simp [entries,checkSize_eq,hf.2]
  · intro a ha
    simp [entries,checkSize_eq] at ha
    refine ⟨⟨List.length_ofFn,Int.ofNat.inj ha⟩,?_⟩
    funext i j
    rw [show j = 0 by omega]

end Problema.Counting.Words
