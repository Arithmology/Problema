import Problema.Window
import Problema.Completion

namespace Problema.PowerWindow
open Window Links Completion

/- Pull an entire budget classification back to the exponential family.
   The parameter is never expanded into the integer it describes. -/
variable (h d : Nat)
def exponent (t : Nat) := 2*h+2*3^d*t
def tower (t : Nat) := 2^exponent h d t-1

theorem unit (t : Nat) : 2^exponent h d t%3=1 := by
  rw [show exponent h d t=2*(h+3^d*t) by simp only [exponent,Nat.mul_add,Nat.mul_assoc],
    Nat.pow_mul,Nat.pow_mod]
  simp

theorem digit (u s t : Nat) :
    2^exponent h d (u+3^s*t)/3^(d+1+s)%3=(2^exponent h d u/3^(d+1+s)+t)%3 := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨x,hx,g⟩ := cycle (d+s)
    rw [show d+s+1=d+1+s by omega] at g
    have e : exponent h d (u+3^s*(t+1))=exponent h d (u+3^s*t)+period (d+s) := by
      rw [period,Nat.pow_add,← Nat.mul_assoc,Nat.mul_succ,← Nat.add_assoc]
      unfold exponent;rw [Nat.mul_add (2*3^d) (u+3^s*t),Nat.add_assoc]
    rw [e,Nat.pow_add,g,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ (3^(d+1+s)),
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.add_mod,
      Nat.mul_mod (2^exponent h d _) x,unit,hx,ih]
    simp [Nat.add_assoc,Nat.mod_add_mod]

theorem digits (t u s : Nat) (e : 2^exponent h d t%3^(d+1+s)=2^exponent h d u%3^(d+1+s)) :
    t%3^s=u%3^s := by
  induction s with
  | zero => simp [Nat.mod_one]
  | succ s ih =>
    rw [← Nat.add_assoc,Nat.pow_succ 3 (d+1+s)] at e
    have low := ih (by
      rw [← Nat.mod_mul_right_mod _ _ 3,e,Nat.mod_mul_right_mod])
    have hi := congrArg (fun x => x/3^(d+1+s)) e
    rw [Nat.mod_mul, Nat.mod_mul (x:=2^exponent h d u),
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))] at hi
    have de (x : Nat) :
        2^exponent h d x/3^(d+1+s)%3=(2^exponent h d (x%3^s)/3^(d+1+s)+x/3^s)%3 := by
      have g := digit h d (x%3^s) s (x/3^s)
      rw [Nat.mod_add_div] at g
      exact g
    rw [de,de u,low] at hi
    have eq : t/3^s%3=u/3^s%3 := by omega
    rw [Nat.pow_succ,Nat.mod_mul,Nat.mod_mul (x:=u),low,eq]

variable {h d} {A B a b : Nat} {p : Line}

/-- One modular calculation certifies all repetitions of an address. -/
theorem repeats {u r m : Nat} (lo : A ≤ 2*h)
    (test : Nat.powMod 2 (exponent h d u) (2^A*3^(d+1+r))=m+1) (t : Nat) :
    (tower h d (u+3^r*t))%(2^A*3^(d+1+r))=m := by
  let s := 2^A*3^(d+1+r)
  have rem : 2^exponent h d (u+3^r*t)%s=m+1 := by
    induction t with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero,Nat.powMod_def] using test
    | succ t ih =>
      let k := exponent h d (u+3^r*t)
      have e : exponent h d (u+3^r*(t+1))=k+period (d+r) := by
        unfold k exponent period
        rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_succ,← Nat.add_assoc,
          Nat.mul_add (2*3^d) (u+3^r*t),Nat.add_assoc]
      obtain ⟨x,_,g⟩ := cycle (d+r)
      rw [show d+r+1=d+1+r by omega] at g
      obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 2 (show A ≤ k by unfold k exponent;omega)
      have q : 2^k*(3^(d+1+r)*x)=s*(v*x) := by
        rw [hv,Nat.mul_assoc,Nat.mul_left_comm v,← Nat.mul_assoc]
      rw [e,Nat.pow_add,g,Nat.mul_add,Nat.mul_one,q,Nat.add_mul_mod_self_left]
      exact ih
  have sm : m<s := by
    have := Nat.mod_lt (2^exponent h d (u+3^r*t)) (show 0<s from
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))
    omega
  have q := Nat.mod_add_div (2^exponent h d (u+3^r*t)) s
  rw [rem] at q
  unfold tower
  rw [← q,Nat.add_right_comm,Nat.add_sub_cancel,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]

structure Address where
  rule : Rule
  depth : Nat
  offset : Nat

def fits (h d A : Nat) (p : Line) :=
  decide (A ≤ 2*h ∧ p.stride=2^A*3^(d+1) ∧ Nat.powMod 2 (2*h) p.stride=p.base+1)

def Address.check (h d : Nat) (p : Line) (z : Address) :=
  decide (z.offset < 3^z.depth ∧ z.rule.index.stride=3^z.depth ∧
    Nat.powMod 2 (exponent h d z.offset) (p.stride*3^z.depth)=p.atK z.rule.index.base+1)

def coordinate (h d : Nat) (p : Line) (t : Nat) := tower h d t/p.stride

theorem index (c : fits h d A p) (t : Nat) :
    tower h d t=p.atK (coordinate h d p t) := by
  obtain ⟨l,s,r⟩ := of_decide_eq_true c
  have test : Nat.powMod 2 (exponent h d 0) (2^A*3^(d+1+0))=p.base+1 := by
    simpa [exponent,s] using r
  have rem : tower h d t%p.stride=p.base := by simpa [s] using repeats l test t
  rw [Line.atK,coordinate,← rem,Nat.mod_add_div]

theorem address (c : fits h d A p) {z : Address} (v : z.check h d p) (t : Nat) :
    z.rule.index.Has (coordinate h d p t) ↔ t%z.rule.index.stride=z.offset := by
  obtain ⟨l,s,r⟩ := of_decide_eq_true c
  obtain ⟨o,g,e⟩ := of_decide_eq_true v
  have dst : p.stride*3^z.depth=2^A*3^(d+1+z.depth) := by
    rw [s,Nat.pow_add 3 (d+1),Nat.mul_assoc]
  have pos : 0<p.stride := by rw [s];exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  rw [dst] at e
  constructor
  · rintro ⟨u,eu⟩
    have q := index c t
    rw [eu,Line.atK,Line.atK,g,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,dst] at q
    have eq : 2^exponent h d t%(2^A*3^(d+1+z.depth))=p.atK z.rule.index.base+1 := by
      have low := Nat.mod_lt (2^exponent h d z.offset)
        (Nat.mul_pos (Nat.two_pow_pos A) (Nat.pow_pos (by decide : 0<3) (n:=d+1+z.depth)))
      rw [Nat.powMod_def] at e
      rw [e] at low
      have base : 2^exponent h d t=tower h d t+1 := (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm
      rw [base,q,Nat.add_right_comm,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt low
    rw [Nat.powMod_def] at e
    have low := congrArg (·%3^(d+1+z.depth)) (eq.trans e.symm)
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left ..),Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left ..)] at low
    rw [g,digits h d _ _ _ low,Nat.mod_eq_of_lt o]
  intro eq
  have rem := repeats l e (t/3^z.depth)
  rw [g] at eq
  rw [← eq,Nat.mod_add_div,← dst] at rem
  have q := Nat.mod_add_div (tower h d t) (p.stride*3^z.depth)
  rw [rem,index c t] at q
  refine ⟨(p.atK (coordinate h d p t))/(p.stride*3^z.depth),?_⟩
  apply Nat.eq_of_mul_eq_mul_left pos
  apply Nat.add_left_cancel (n:=p.base)
  rw [Line.atK,g,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc]
  exact q.symm

def selected (zs : List Address) (a b t : Nat) :=
  ∃ z ∈ zs, z.rule.steps ≤ a ∧ z.rule.back ≤ b ∧ t%z.rule.index.stride=z.offset

def solution (h d a b t : Nat) :=
  Meets (fun t => collatz.walk (tower h d t)) collatz.walk
    (fun t w => 0<w ∧ w<tower h d t) t a b

variable {zs : List Address}

def check (h d A B : Nat) (p : Line) (zs : List Address) :=
  fits h d A p && zs.all (Address.check h d p) && Window.check collatz p A B (zs.map Address.rule)

theorem exact_at (ok : check h d A B p zs) (ha : a ≤ A) (hb : b ≤ B) (t : Nat) :
    solution h d a b t ↔ selected zs a b t := by
  obtain ⟨⟨c,v⟩,w⟩ := And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok)
  have he : solution h d a b t ↔ joint collatz p a b (coordinate h d p t) := by
    simp only [solution,Meets,joint,index c t]
  rw [he,Window.exact_at w ha hb]
  constructor
  · rintro ⟨r,m,i,j,f⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    exact ⟨z,hz,i,j,(address c (List.all_eq_true.mp v z hz) t).mp f⟩
  rintro ⟨z,hz,i,j,f⟩
  exact ⟨_,List.mem_map_of_mem hz,i,j,(address c (List.all_eq_true.mp v z hz) t).mpr f⟩

theorem support (ok : check h d A B p zs) :
    Coverage (solution h d A B) (zs.head?.map Address.offset) := by
  cases zs with
  | nil =>
    rintro ⟨t,h⟩
    obtain ⟨z,m,_⟩ := (exact_at ok (Nat.le_refl A) (Nat.le_refl B) t).mp h
    contradiction
  | cons z zs =>
    have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    obtain ⟨o,g,_⟩ := of_decide_eq_true (List.all_eq_true.mp v z (List.mem_cons_self ..))
    have w := (Bool.and_eq_true_iff.mp ok).2
    have r := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp w).1).2
    have check := List.all_eq_true.mp r z.rule (List.mem_map_of_mem (List.mem_cons_self ..))
    obtain ⟨l,k,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp check).2
    exact (exact_at ok (Nat.le_refl A) (Nat.le_refl B) _).mpr
      ⟨z,List.mem_cons_self ..,l,k,by rw [g,Nat.mod_eq_of_lt o]⟩

open Collatz (run jump)
open Delayed (rise restart)

theorem lowerRun (x s : Nat) : x+1 ≤ 2^s*(run x s+1) := by
  induction s with
  | zero => simp [run]
  | succ s ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,run]
    apply Nat.le_trans ih
    apply Nat.mul_le_mul_left
    unfold jump
    split <;> omega

theorem growing (B k i : Nat) (hk : B ≤ k) (hi : B ≤ i)
    (cap : 2^(i-B) ≤ 3^(k-B)) :
    3^B*2^k ≤ 2^B*(run (2^k-1) i+1) := by
  let n := 2^k-1
  have e : n+1=2^k := Nat.sub_add_cancel (Nat.two_pow_pos k)
  change _ ≤ 2^B*(run n i+1)
  by_cases q : i ≤ k
  · have g := (rise n (2^(k-i)) i
      (by rw [← Nat.pow_add,Nat.add_sub_of_le q,e])).1
    rw [g,show 3^i=3^B*3^(i-B) by rw [← Nat.pow_add,Nat.add_sub_of_le hi]]
    have p : 2^k=2^B*(2^(i-B)*2^(k-i)) := by
      rw [← Nat.pow_add,← Nat.pow_add];congr 1;omega
    rw [p,Nat.mul_assoc (3^B) (3^(i-B)),Nat.mul_left_comm (2^B) (3^B) _]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)))
  have g := (rise n 1 k (by rw [Nat.mul_one,e])).1
  rw [Nat.mul_one] at g
  have b := lowerRun (run n k) (i-k)
  rw [← restart,Nat.add_sub_of_le (by omega : k ≤ i),g] at b
  have f := Nat.le_trans (Nat.mul_le_mul_left (3^B) cap)
    (by rw [← Nat.pow_add,Nat.add_sub_of_le hk];exact b)
  rw [show i-B=(i-k)+(k-B) by omega,Nat.pow_add,Nat.mul_left_comm] at f
  have l := Nat.le_of_mul_le_mul_left f (Nat.two_pow_pos _)
  rw [show 2^k=2^B*2^(k-B) by rw [← Nat.pow_add,Nat.add_sub_of_le hk],Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ l

/-- The source may keep growing long after the last affordable meeting.
    This bound still applies if every step after the initial rise halves. -/
theorem widen (ok : check h d A B p zs) (enough : b ≤ A+1) (t : Nat)
    (hk : b ≤ exponent h d t) (cap : 2^(a-b) ≤ 3^(exponent h d t-b)) (hb : b ≤ B) :
    solution h d a b t ↔ selected zs (min a A) b t := by
  rw [← exact_at ok (Nat.min_le_right ..) hb]
  constructor
  · rintro ⟨w,⟨pos,lt⟩,i,hi,j,hj,e⟩
    by_cases q : i≤A
    · exact ⟨w,⟨pos,lt⟩,i,Nat.le_min.mpr ⟨hi,q⟩,j,hj,e⟩
    change collatz.walk (tower h d t) i = collatz.walk w j at e
    rw [Fork.walk_eq] at e
    have u := upper (f:=collatz) (by decide) w b j hj
    rw [← e] at u
    have l := growing b _ i hk (by omega) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le_sub_right hi b)) cap)
    have bound := Nat.le_of_mul_le_mul_left (Nat.le_trans l u)
      (Nat.pow_pos (by decide : 0<3))
    unfold tower at lt
    omega
  rintro ⟨w,hw,i,hi,j,hj,e⟩
  exact ⟨w,hw,i,Nat.le_trans hi (Nat.min_le_left ..),j,hj,e⟩

def common (zs : List Address) (M : Nat) := decide (0<M) &&
  zs.all fun z => decide (z.offset < z.rule.index.stride ∧ z.rule.index.stride ∣ M)



-- A disjoint cover counts each address just once, even when many costs
-- are available. The list of actual residues is used only in the proof.
def pieces (zs : List Address) := zs.map fun z => Line.mk z.offset z.rule.index.stride

def inside (xs ys : List Line) :=
  xs.all fun x => ys.any fun y => decide (y.stride ∣ x.stride ∧ x.base%y.stride=y.base)

def belongs (xs : List Line) (t : Nat) := ∃ x ∈ xs, t%x.stride=x.base

theorem subset {xs ys : List Line} (ok : inside xs ys) (t : Nat) :
    belongs xs t → belongs ys t := by
  rintro ⟨x,m,e⟩
  obtain ⟨y,h,c⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok x m)
  obtain ⟨l,g⟩ := of_decide_eq_true c
  exact ⟨y,h,by rw [← Nat.mod_mod_of_dvd t l,e,g]⟩

def cells (M : Nat) (xs : List Line) :=
  xs.flatMap fun x => (List.range (M/x.stride)).map x.atK

def weight (M : Nat) (xs : List Line) := (xs.map fun x => M/x.stride).sum

def clear (M : Nat) : List Line → Bool
  | [] => true
  | x::xs => decide (x.base<x.stride ∧ x.stride ∣ M) &&
    xs.all (fun y => decide (x.stride ∣ y.stride ∧ y.base%x.stride≠x.base)) && clear M xs

theorem block {xs : List Line} {M : Nat} (c : clear M xs) :
    (cells M xs).length=weight M xs ∧ (cells M xs).Nodup ∧
    ∀ t, t ∈ cells M xs ↔ t<M ∧ belongs xs t := by
  induction xs with
  | nil => simp [cells,weight,belongs]
  | cons x xs ih =>
    rw [clear,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at c
    obtain ⟨⟨⟨o,w⟩,sep⟩,rest⟩ := c
    obtain ⟨len,nd,mem⟩ := ih rest
    have head (t : Nat) : t ∈ (List.range (M/x.stride)).map x.atK ↔
        t<M ∧ t%x.stride=x.base := by
      rw [List.mem_map]
      constructor
      · rintro ⟨i,u,rfl⟩
        have l := Nat.mul_le_mul_left x.stride (List.mem_range.mp u)
        rw [Nat.mul_succ,Nat.mul_div_cancel' w] at l
        exact ⟨by unfold Line.atK;omega,by rw [Line.atK,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt o]⟩
      rintro ⟨lt,e⟩
      refine ⟨t/x.stride,List.mem_range.mpr (Nat.div_lt_of_lt_mul ?_),?_⟩
      · rw [Nat.mul_div_cancel' w];exact lt
      rw [Line.atK,← e,Nat.mod_add_div]
    rw [show cells M (x::xs)=(List.range (M/x.stride)).map x.atK ++ cells M xs by
      rw [cells,List.flatMap_cons];rfl]
    refine ⟨by rw [List.length_append,List.length_map,List.length_range,len];simp [weight],
      List.nodup_append.mpr ⟨?_,nd,?_⟩,?_⟩
    · refine List.Pairwise.map _ ?_ List.nodup_range
      intro i j ne e
      exact ne (Nat.eq_of_mul_eq_mul_left (show 0<x.stride by omega) (Nat.add_left_cancel e))
    · intro a ha b hb eq
      obtain ⟨y,m,g⟩ := ((mem b).mp hb).2
      obtain ⟨div,no⟩ := of_decide_eq_true (List.all_eq_true.mp sep y m)
      apply no
      rw [← g,Nat.mod_mod_of_dvd _ div,← eq]
      exact ((head a).mp ha).2
    intro t
    rw [List.mem_append,head,mem]
    simp [belongs,and_or_left]

theorem census (ok : check h d A B p zs) {M n : Nat} (xs : List Line)
    (c : clear M xs) (l : inside (pieces zs) xs) (r : inside xs (pieces zs))
    (len : weight M xs=n) :
    (Ask.count (fun t => t<M ∧ solution h d A B t)).valid (some n) := by
  obtain ⟨sz,nd,mem⟩ := block c
  have good := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).2).1).2
  have e (t : Nat) : belongs xs t ↔ solution h d A B t := by
    rw [exact_at ok (Nat.le_refl _) (Nat.le_refl _)]
    constructor
    · intro a
      obtain ⟨x,m,g⟩ := subset r t a
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      have u := List.all_eq_true.mp good z.rule (List.mem_map_of_mem hz)
      obtain ⟨i,j,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp u).2
      exact ⟨z,hz,i,j,g⟩
    rintro ⟨z,hz,_,_,g⟩
    exact subset l t ⟨_,List.mem_map_of_mem hz,g⟩
  let domain : Domain Nat := ⟨fun t => t<M ∧ solution h d A B t, cells M xs,
    fun t => by rw [mem,e],nd⟩
  exact domain.count n (sz.trans len)

theorem repeats_solution (ok : check h d A B p zs) (ha : a ≤ A) (hb : b ≤ B)
    {M : Nat} (c : common zs M) (t : Nat) :
    solution h d a b t ↔ solution h d a b (t%M) := by
  rw [exact_at ok ha hb,exact_at ok ha hb]
  have same (z : Address) (m : z ∈ zs) : t%M%z.rule.index.stride=t%z.rule.index.stride :=
    Nat.mod_mod_of_dvd _ (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp c).2 z m)).2
  constructor <;> rintro ⟨z,m,i,j,e⟩ <;> exact ⟨z,m,i,j,by simpa only [same z m] using e⟩

end Problema.PowerWindow
