import Problema.Standard

namespace Problema.IntegerRegion

abbrev Box := List (Int × Int)
abbrev Point := List Int

/-- All axes and the sum constraint use inclusive endpoints. -/
def inside : Box → Point → Prop
  | [], [] => True
  | (a,b)::bs, x::xs => a ≤ x ∧ x ≤ b ∧ inside bs xs
  | _, _ => False

def feasible (bs : Box) (l h : Int) (xs : Point) :=
  inside bs xs ∧ l ≤ xs.sum ∧ xs.sum ≤ h

def width (a b : Int) := (b + 1 - a).toNat

/-- Rows in ascending order of the first coordinate. -/
def rows (f : Int → List Point) (a : Int) (n : Nat) :=
  (List.range n).flatMap fun i : Nat => (f (a+i)).map (List.cons (a+i))

def points : Box → Int → Int → List Point
  | [], l, h => if l ≤ 0 ∧ 0 ≤ h then [[]] else []
  | (a,b)::bs, l, h => rows (fun x => points bs (l-x) (h-x)) a (width a b)

theorem membership (bs : Box) (l h : Int) (xs : Point) :
    xs ∈ points bs l h ↔ feasible bs l h xs := by
  induction bs generalizing l h xs with
  | nil =>
    cases xs <;> simp [points,feasible,inside] <;> split <;> simp_all
  | cons ab bs ih =>
    obtain ⟨a,b⟩ := ab
    cases xs with
    | nil => simp [points,rows,feasible,inside]
    | cons x xs =>
      simp only [points,rows,List.mem_flatMap,List.mem_range,List.mem_map,
        List.cons.injEq,ih,feasible,inside,List.sum_cons,width]
      constructor
      · rintro ⟨i,hi,ys,⟨hy,hl,hh⟩,rfl,rfl⟩
        exact ⟨⟨by omega,by omega,hy⟩,by omega,by omega⟩
      · rintro ⟨⟨ha,hb,hx⟩,hl,hh⟩
        exact ⟨(x-a).toNat,by omega,xs,⟨hx,by omega,by omega⟩,by omega,rfl⟩

theorem distinct (bs : Box) (l h : Int) : (points bs l h).Nodup := by
  induction bs generalizing l h with
  | nil => simp only [points]; split <;> simp
  | cons ab bs ih =>
    obtain ⟨a,b⟩ := ab
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      exact List.pairwise_map.mpr ((ih _ _).imp fun ne e => ne (List.cons.inj e).2)
    · apply List.nodup_range.imp
      intro i j ne x hx y hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      intro e
      have := (List.cons.inj e).1
      omega

theorem split_rows (f : Int → List Point) (a : Int) (n m : Nat) :
    rows f a (n+m) = rows f a n ++ rows f (a+n) m := by
  simp [rows,List.range_add,List.flatMap_append,List.flatMap_map,Int.add_assoc]

/-- C(n+d,d), with recursion on dimension alone. -/
def simplex : Nat → Nat → Nat
  | 0, _ => 1
  | d+1, n => simplex d n * (n+d+1) / (d+1)

theorem pascal (d n : Nat) :
    simplex (d+1) (n+1) = simplex (d+1) n + simplex d (n+1) := by
  suffices ∀ d n, simplex (d+1) n * (d+1) = simplex d n * (n+d+1) ∧
      simplex (d+1) (n+1) = simplex (d+1) n + simplex d (n+1) from (this d n).2
  clear d n
  intro d
  induction d with
  | zero => intro n; simp [simplex]
  | succ d prev =>
    have step (n) (hn : simplex (d+2) n * (d+2) = simplex (d+1) n * (n+(d+1)+1)) :
        (simplex (d+2) n + simplex (d+1) (n+1)) * (d+2) =
          simplex (d+1) (n+1) * (n+1+(d+1)+1) := by
      have h := (prev n).2
      have e := (prev (n+1)).1
      grind
    have mul (n) : simplex (d+2) n * (d+2) = simplex (d+1) n * (n+(d+1)+1) := by
      induction n with
      | zero => simp [simplex]
      | succ n ih =>
        rw [simplex,← step n ih,Nat.mul_div_cancel _ (by omega)]
    intro n
    exact ⟨mul n, Nat.eq_of_mul_eq_mul_right (by omega : 0 < d+2)
      ((mul (n+1)).trans (step n (mul n)).symm)⟩

/-- Repeated differences of simplex counts implement inclusion-exclusion.
    Each axis removes a translated copy starting just past the upper bound. -/
def volume (d : Nat) : Box → Int → Int
  | [], t => if 0 ≤ t then (simplex d t.toNat : Int) else 0
  | (a,b)::bs, t => volume (d+1) bs (t-a) - volume (d+1) bs (t-a-width a b)

theorem difference (bs : Box) (d : Nat) (t : Int) :
    volume (d+1) bs t - volume (d+1) bs (t-1) = volume d bs t := by
  induction bs generalizing d t with
  | nil =>
    have zero (k) : simplex k 0 = 1 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [simplex,ih]
    simp only [volume]
    by_cases h : 0 < t
    · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
        show t.toNat = (t-1).toNat+1 by omega,pascal]
      omega
    · by_cases e : t = 0
      · simp [e,zero]
      · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]; rfl
  | cons ab bs ih =>
    obtain ⟨a,b⟩ := ab
    simp only [volume,show t-1-a = t-a-1 by omega,
      show t-a-1-width a b = t-a-width a b-1 by omega]
    have := ih (d+1) (t-a)
    have := ih (d+1) (t-a-width a b)
    omega

private theorem sum_rows (f : Int → List Point) (a : Int) (n : Nat)
    (F : Int → Int) (step : ∀ x, ((f x).length : Int) = F x - F (x+1)) :
    ((rows f a n).length : Int) = F a - F (a+n) := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [split_rows,List.length_append,Int.natCast_add,ih]
    have last : (rows f (a+n) 1).length = (f (a+n)).length := by simp [rows]
    rw [last,step]
    simp only [Int.natCast_add,Int.natCast_one,← Int.add_assoc]
    omega

def count (bs : Box) (l h : Int) :=
  if l ≤ h then (volume 0 bs h - volume 0 bs (l-1)).toNat else 0

theorem count_exact (bs : Box) (l h : Int) : (points bs l h).length = count bs l h := by
  unfold count
  split
  next ok =>
    suffices ((points bs l h).length : Int) = volume 0 bs h - volume 0 bs (l-1) by
      omega
    induction bs generalizing l h with
    | nil =>
      simp only [points,volume,simplex]
      split <;> simp <;> split <;> split <;> omega
    | cons ab bs ih =>
      obtain ⟨a,b⟩ := ab
      let F := fun x => volume 1 bs (h-x) - volume 1 bs (l-1-x)
      have step (x) : ((points bs (l-x) (h-x)).length : Int) = F x - F (x+1) := by
        dsimp only [F]
        rw [ih _ _ (by omega),show l-x-1 = l-1-x by omega,
          show h-(x+1) = h-x-1 by omega,show l-1-(x+1) = l-1-x-1 by omega]
        have e := difference bs 0 (h-x)
        have g := difference bs 0 (l-1-x)
        simp only [Nat.zero_add] at e g
        omega
      rw [points,sum_rows _ _ _ F step,volume,volume]
      simp only [Nat.zero_add]
      dsimp only [F]
      rw [show h-(a+width a b) = h-a-width a b by omega,
        show l-1-(a+width a b) = l-1-a-width a b by omega]
      omega
  next bad =>
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro xs
    rw [membership]
    unfold feasible
    omega

/-- Count all earlier rows and continue in the requested row. -/
def rank : Box → Int → Int → Point → Option Nat
  | [], l, h, [] => if l ≤ 0 ∧ 0 ≤ h then some 0 else none
  | (a,b)::bs, l, h, x::xs =>
    if a ≤ x ∧ x ≤ b then
      (rank bs (l-x) (h-x) xs).map (count ((a,x-1)::bs) l h + ·)
    else none
  | _, _, _, _ => none

private theorem slot {a b x l h : Int} {bs : Box} {xs : Point} {i : Nat}
    (ok : a ≤ x ∧ x ≤ b) (hi : (points bs (l-x) (h-x))[i]? = some xs) :
    (points ((a,b)::bs) l h)[count ((a,x-1)::bs) l h + i]? = some (x::xs) := by
  let f := fun y => points bs (l-y) (h-y)
  have cut : points ((a,b)::bs) l h = points ((a,x-1)::bs) l h ++
      ((f x).map (List.cons x) ++ rows f (x+1) (b-x).toNat) := by
    have e : width a b = width a (x-1) + (1 + (b-x).toNat) := by unfold width; omega
    have g : a + width a (x-1) = x := by unfold width; omega
    simp only [points,e,split_rows,g,Int.natCast_one]
    simp [rows,f]
  have lt := (List.getElem?_eq_some_iff.mp hi).choose
  rw [cut,← count_exact,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa [f]),List.getElem?_map,hi]
  rfl

theorem rank_iff (bs : Box) (l h : Int) (xs : Point) (i : Nat) :
    rank bs l h xs = some i ↔ (points bs l h)[i]? = some xs := by
  induction bs generalizing l h xs i with
  | nil =>
    cases xs <;> cases i <;> simp only [points,rank] <;> split <;> simp
  | cons ab bs ih =>
    obtain ⟨a,b⟩ := ab
    constructor
    · cases xs with
      | nil => simp [rank]
      | cons x xs =>
        rw [rank]
        split
        next ok =>
          intro e
          obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp e
          exact slot ok ((ih _ _ _ _).mp hj)
        next => simp
    · intro hi
      have mem := (membership _ _ _ _).mp (List.mem_of_getElem? hi)
      cases xs with
      | nil => simp [feasible,inside] at mem
      | cons x xs =>
        obtain ⟨⟨ha,hb,hx⟩,hl,hh⟩ := mem
        rw [List.sum_cons] at hl hh
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp
          ((membership bs (l-x) (h-x) xs).mpr ⟨hx,by omega,by omega⟩)
        rw [rank,ite_eq_left ⟨ha,hb⟩,(ih _ _ _ _).mpr hj]
        have e := slot ⟨ha,hb⟩ hj
        have lt := (List.getElem?_eq_some_iff.mp hi).choose
        have eq := (List.Nodup.getElem?_inj lt (distinct _ _ _)).mp (hi.trans e.symm)
        simp [eq]

theorem rank_exact (bs : Box) (l h : Int) (xs : Point) :
    (points bs l h).idxOf? xs = rank bs l h xs := by
  apply Option.eq_of_eq_some
  intro i
  rw [rank_iff,List.idxOf?_eq_some_iff,List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨hi,e,_⟩
    exact ⟨hi,e⟩
  · rintro ⟨hi,e⟩
    refine ⟨hi,e,?_⟩
    intro j lt eq
    have := (distinct bs l h).getElem_inj.mp (e.trans eq.symm)
    omega

/-- Binary search over the first axis using prefix cardinalities. -/
def bisect (row : Int → Nat → Option Point) (size : Int → Nat → Nat) :
    Nat → Int → Nat → Nat → Option Point
  | 0, a, n, i => if n = 0 then none else (row a i).map (List.cons a)
  | fuel+1, a, n, i =>
    if n ≤ 1 then bisect row size 0 a n i
    else
      let k := n/2
      let cut := size a k
      if i < cut then bisect row size fuel a k i
      else bisect row size fuel (a+k) (n-k) (i-cut)

private theorem bisect_exact (f : Int → List Point) (row : Int → Nat → Option Point)
    (size : Int → Nat → Nat) (r : ∀ a i, (f a)[i]? = row a i)
    (s : ∀ a n, (rows f a n).length = size a n)
    (fuel : Nat) (a : Int) (n i : Nat) (large : n ≤ 2^fuel) :
    (rows f a n)[i]? = bisect row size fuel a n i := by
  have small (a n i) (hn : n ≤ 1) :
      (rows f a n)[i]? = bisect row size 0 a n i := by
    have := show n = 0 ∨ n = 1 by omega
    rcases this with e|e <;> simp [e,rows,bisect,r]
  induction fuel generalizing a n i with
  | zero => exact small _ _ _ large
  | succ fuel ih =>
    rw [bisect]
    split
    next h => exact small _ _ _ h
    next h =>
      rw [Nat.pow_succ] at large
      have cut : rows f a n = rows f a (n/2) ++ rows f (a+(n/2 : Nat)) (n-n/2) := by
        rw [← split_rows,show n/2+(n-n/2) = n by omega]
      rw [cut,List.getElem?_append,s,ih _ _ _ (by omega),ih _ _ _ (by omega)]

def unrank : Box → Int → Int → Nat → Option Point
  | [], l, h, i => if i = 0 ∧ l ≤ 0 ∧ 0 ≤ h then some [] else none
  | (a,b)::bs, l, h, i =>
    bisect (fun x => unrank bs (l-x) (h-x))
      (fun x n => count ((x,x+n-1)::bs) l h)
      ((width a b).log2+1) a (width a b) i

theorem unrank_exact (bs : Box) (l h : Int) (i : Nat) :
    (points bs l h)[i]? = unrank bs l h i := by
  induction bs generalizing l h i with
  | nil => cases i <;> simp only [points,unrank] <;> split <;> simp_all
  | cons ab bs ih =>
    obtain ⟨a,b⟩ := ab
    rw [points,unrank]
    apply bisect_exact _ _ _ (fun x j => ih _ _ j) _ _ _ _ _ (Nat.le_of_lt Nat.lt_log2_self)
    intro x n
    rw [← count_exact,points,show width x (x+n-1) = n by unfold width; omega]

theorem bijection (bs : Box) (l h : Int) (xs : Point) (i : Nat) :
    rank bs l h xs = some i ↔ unrank bs l h i = some xs := by
  rw [rank_iff,unrank_exact]

theorem ranks (bs : Box) (l h : Int) (xs : Point) :
    feasible bs l h xs ↔ ∃ i, rank bs l h xs = some i := by
  simp only [← membership,List.mem_iff_getElem?,rank_iff]

theorem indices (bs : Box) (l h : Int) (i : Nat) :
    i < count bs l h ↔ ∃ xs, unrank bs l h i = some xs := by
  rw [← count_exact,← unrank_exact]
  constructor
  · intro lt
    exact ⟨_,List.getElem?_eq_getElem lt⟩
  · rintro ⟨xs,hx⟩
    exact (List.getElem?_eq_some_iff.mp hx).choose

/-- The finite index is a complete code for a feasible assignment. -/
def assignment (bs : Box) (l h : Int) (i : Fin (count bs l h)) :=
  (unrank bs l h i.val).getD []

theorem assignment_rank (bs : Box) (l h : Int) (i : Fin (count bs l h)) :
    rank bs l h (assignment bs l h i) = some i.val := by
  obtain ⟨xs,e⟩ := (indices bs l h i.val).mp i.isLt
  rw [bijection,assignment,e]
  rfl

theorem assignment_range (bs : Box) (l h : Int) (xs : Point) :
    feasible bs l h xs ↔ ∃ i, assignment bs l h i = xs := by
  rw [ranks]
  constructor
  · rintro ⟨j,hj⟩
    have e := (bijection _ _ _ _ _).mp hj
    exact ⟨⟨j,(indices _ _ _ _).mpr ⟨_,e⟩⟩,by simp [assignment,e]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,assignment_rank bs l h i⟩

theorem assignment_count (bs : Box) (l h : Int) :
    (Ask.count (feasible bs l h)).valid (some (count bs l h)) := by
  refine ⟨assignment bs l h,?_,assignment_range bs l h⟩
  intro i j e
  have eq := assignment_rank bs l h i
  rw [e,assignment_rank] at eq
  exact Fin.ext (Option.some.inj eq.symm)

/-- A zero-one linear objective, including individual coordinates and the total. -/
def selected (m : List Bool) : Point → Int
  | [] => 0
  | x::xs => (if m.headD false then x else 0) + selected m.tail xs

def low (bs : Box) := bs.map Prod.fst
def high (bs : Box) := bs.map Prod.snd
def valid (bs : Box) := bs.all fun p => decide (p.1 ≤ p.2)
def other (m : List Bool) (xs : Point) := xs.sum - selected m xs

private theorem ordered (bs : Box) (m : List Bool) (h : valid bs) :
    selected m (low bs) ≤ selected m (high bs) ∧ other m (low bs) ≤ other m (high bs) := by
  induction bs generalizing m with
  | nil => simp [low,high]
  | cons ab bs ih =>
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have := ih m.tail h.2
    simp only [low,high,other,List.map_cons,List.sum_cons,selected] at this ⊢
    split <;> omega

/-- Before imposing the sum constraint, the two group totals fill a rectangle. -/
theorem rectangle (bs : Box) (m : List Bool) (s t : Int) :
    (∃ xs, inside bs xs ∧ selected m xs = s ∧ xs.sum = s+t) ↔
      valid bs ∧ selected m (low bs) ≤ s ∧ s ≤ selected m (high bs) ∧
        other m (low bs) ≤ t ∧ t ≤ other m (high bs) := by
  induction bs generalizing m s t with
  | nil =>
    simp [valid,selected,other,low,high]
    constructor
    · rintro ⟨xs,hx,hs,ht⟩
      cases xs <;> simp [inside,selected] at * <;> omega
    · intro h
      exact ⟨[],by simp [inside],by simp [selected]; omega,by simp; omega⟩
  | cons ab bs ih =>
    obtain ⟨a,b⟩ := ab
    have split : (∃ xs, inside ((a,b)::bs) xs ∧ selected m xs = s ∧ xs.sum = s+t) ↔
        ∃ x, a ≤ x ∧ x ≤ b ∧
          ∃ xs, inside bs xs ∧ selected m.tail xs = s - (if m.headD false then x else 0) ∧
            xs.sum = s - (if m.headD false then x else 0) +
              (t - (if m.headD false then 0 else x)) := by
      constructor
      · rintro ⟨_|⟨x,xs⟩,hx,he,ht⟩
        · contradiction
        obtain ⟨ha,hb,hx⟩ := hx
        rw [selected] at he
        rw [List.sum_cons] at ht
        exact ⟨x,ha,hb,xs,hx,by omega,by split <;> omega⟩
      · rintro ⟨x,ha,hb,xs,hx,he,ht⟩
        refine ⟨x::xs,⟨ha,hb,hx⟩,?_,?_⟩
        · rw [selected]; omega
        · rw [List.sum_cons,ht]; split <;> omega
    rw [split]
    clear split
    simp only [ih,valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,low,high,
      other,List.map_cons,List.sum_cons,selected]
    cases m.headD false <;> simp only [Bool.false_eq_true,↓reduceIte] <;> constructor
    · rintro ⟨x,hx⟩; exact ⟨⟨by omega,hx.2.2.1⟩,by omega⟩
    · intro h
      have := ordered bs m.tail h.1.2
      simp only [low,high,other] at this
      refine ⟨max a (t - other m.tail (high bs)),?_,?_,h.1.2,?_⟩ <;> unfold other high <;> omega
    · rintro ⟨x,hx⟩; exact ⟨⟨by omega,hx.2.2.1⟩,by omega⟩
    · intro h
      have := ordered bs m.tail h.1.2
      simp only [low,high,other] at this
      refine ⟨max a (s - selected m.tail (high bs)),?_,?_,h.1.2,?_⟩ <;> unfold high <;> omega

def lower (bs : Box) (m : List Bool) (l : Int) :=
  max (selected m (low bs)) (l - other m (high bs))

def upper (bs : Box) (m : List Bool) (h : Int) :=
  min (selected m (high bs)) (h - other m (low bs))

theorem projection (bs : Box) (m : List Bool) (l h s : Int) :
    s ∈ (points bs l h).map (selected m) ↔
      (valid bs ∧ l ≤ h) ∧ lower bs m l ≤ s ∧ s ≤ upper bs m h := by
  simp only [List.mem_map,membership,feasible,lower,upper]
  constructor
  · rintro ⟨xs,⟨hx,hl,hh⟩,rfl⟩
    have e := (rectangle bs m _ (xs.sum - selected m xs)).mp ⟨xs,hx,rfl,by omega⟩
    exact ⟨⟨e.1,by omega⟩,by omega⟩
  · rintro ⟨⟨ok,le⟩,hl,hh⟩
    have := ordered bs m ok
    obtain ⟨xs,hx,he,ht⟩ := (rectangle bs m s (max (l-s) (other m (low bs)))).mpr
      ⟨ok,by omega⟩
    exact ⟨xs,⟨hx,by omega,by omega⟩,he⟩

def optimum (bs : Box) (m : List Bool) (l h : Int) (greatest : Bool) :=
  if (valid bs ∧ l ≤ h) ∧ lower bs m l ≤ upper bs m h then
    some (if greatest then upper bs m h else lower bs m l)
  else none

theorem optimum_exact (bs : Box) (m : List Bool) (l h : Int) (greatest : Bool) :
    (if greatest then ((points bs l h).map (selected m)).max?
     else ((points bs l h).map (selected m)).min?) = optimum bs m l h greatest := by
  apply Option.eq_of_eq_some
  intro s
  cases greatest <;>
    simp only [Bool.false_eq_true,↓reduceIte,List.max?_eq_some_iff,List.min?_eq_some_iff,
      projection,optimum] <;> split
  · rename_i ok
    constructor
    · rintro ⟨hs,optimal⟩
      have := optimal _ ⟨ok.1,Int.le_refl _,ok.2⟩
      congr 1; omega
    · rintro e
      cases e
      exact ⟨⟨ok.1,Int.le_refl _,ok.2⟩,fun _ hb => hb.2.1⟩
  · grind
  · rename_i ok
    constructor
    · rintro ⟨hs,optimal⟩
      have := optimal _ ⟨ok.1,ok.2,Int.le_refl _⟩
      congr 1; omega
    · rintro e
      cases e
      exact ⟨⟨ok.1,ok.2,Int.le_refl _⟩,fun _ hb => hb.2.2⟩
  · grind

/-- Every returned objective value is attained at a feasible index. -/
theorem optimal_witness (bs : Box) (m : List Bool) (l h s : Int) (g : Bool)
    (ok : optimum bs m l h g = some s) :
    ∃ i, selected m (assignment bs l h i) = s ∧
      (Ask.optimize (feasible bs l h) (fun x =>
        if g then -selected m x else selected m x)).valid (assignment bs l h i) := by
  rw [← optimum_exact] at ok
  have witness : s ∈ (points bs l h).map (selected m) := by
    split at ok
    · exact (List.max?_eq_some_iff.mp ok).1
    · exact (List.min?_eq_some_iff.mp ok).1
  obtain ⟨xs,hx,he⟩ := List.mem_map.mp witness
  have valid := (membership _ _ _ _).mp hx
  obtain ⟨i,rfl⟩ := (assignment_range _ _ _ _).mp valid
  refine ⟨i,he,valid,?_⟩
  intro ys hy
  have mem := List.mem_map_of_mem (f := selected m) ((membership _ _ _ _).mpr hy)
  split at ok
  · have := (List.max?_eq_some_iff.mp ok).2 _ mem
    rename_i hg; simp only [hg,↓reduceIte,he]; omega
  · have := (List.min?_eq_some_iff.mp ok).2 _ mem
    rename_i hg; simpa only [hg,Bool.false_eq_true,↓reduceIte,he] using this

abbrev Cell := Option Rat
abbrev Column := List Cell

def integer (v : Cell) : Option Int := do
  let q ← v
  if q.den = 1 then some q.num else none

def index (v : Cell) : Option Nat := do
  let z ← integer v
  if 0 ≤ z then some z.toNat else none

def bounds (a b : Column) (l h : Cell) : Option (Box × Int × Int) := do
  if a.length ≠ b.length then none
  else return ((← a.mapM integer).zip (← b.mapM integer), ← integer l, ← integer h)

inductive Query where
  | population
  | position (xs : Column)
  | unrank (i : Cell) (axis : Nat)
  | extremum (greatest : Bool) (mask : List Bool)

def observe (bs : Box) (l h : Int) : Query → Cell
  | .population => some (points bs l h).length
  | .position xs => do
    let x ← xs.mapM integer
    return (← (points bs l h).idxOf? x)
  | .unrank i axis => do
    let x ← (points bs l h)[← index i]?
    return (← x[axis]?)
  | .extremum g m =>
    let scores := (points bs l h).map (selected m)
    (if g then scores.max? else scores.min?).map Rat.ofInt

def evaluate (bs : Box) (l h : Int) : Query → Cell
  | .population => some (count bs l h)
  | .position xs => do
    return (← rank bs l h (← xs.mapM integer))
  | .unrank i axis => do
    let x ← unrank bs l h (← index i)
    return (← x[axis]?)
  | .extremum g m => (optimum bs m l h g).map Rat.ofInt

theorem evaluate_exact (bs : Box) (l h : Int) : observe bs l h = evaluate bs l h := by
  funext q
  cases q <;> simp only [observe,evaluate,count_exact,rank_exact,unrank_exact,optimum_exact]

def reading (a b : Column) (l h : Cell) (qs : List Query) :=
  match bounds a b l h with
  | some (bs,u,v) => qs.map (observe bs u v)
  | none => []

def solve (a b : Column) (l h : Cell) (qs : List Query) :=
  match bounds a b l h with
  | some (bs,u,v) => qs.map (evaluate bs u v)
  | none => []

theorem exact (a b : Column) (l h : Cell) (qs : List Query) :
    reading a b l h qs = solve a b l h qs := by
  simp only [reading,solve,evaluate_exact]

end Problema.IntegerRegion

namespace Problema.Standard.Regions

structure Input where
  lower : IntegerRegion.Column
  upper : IntegerRegion.Column
  lo : IntegerRegion.Cell
  hi : IntegerRegion.Cell
  queries : List IntegerRegion.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (IntegerRegion.reading i.lower i.upper i.lo i.hi i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (IntegerRegion.solve i.lower i.upper i.lo i.hi i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (IntegerRegion.exact i.lower i.upper i.lo i.hi i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Regions
