import Problema.Profile

namespace Problema.Prefix
open Collatz
open Profile

theorem fast_step (n : Nat) : stepFast n = jump n := by
  unfold stepFast jump odd
  simp only [decide_eq_true_eq]
  by_cases e : n%2 = 1
  · rw [e];simp <;> omega
  rw [show n%2=0 by omega];simp

private theorem shift (n i : Nat) : run (jump n) i = run n (i+1) := by
  induction i with
  | zero => rfl
  | succ i e => rw [run,e];rfl

theorem scan_height (n d : Nat) : scan n d = height n d := by
  have one (x : Nat) : (if odd x then 1 else 0) = x%2 := by
    simp only [odd,decide_eq_true_eq];split <;> omega
  have next (x i : Nat) : height x (i+1) = x%2 + height (jump x) i := by
    induction i with
    | zero => simp [height,trace,ones,one,run]
    | succ i ih =>
      unfold height at *
      simp only [trace,ones,shift] at ih ⊢
      omega
  induction d generalizing n with
  | zero => rfl
  | succ d ih => rw [scan,fast_step,ih,next]

theorem early_sound {n x t : Nat} (h : early n x t) : ∃ i ≤ t, run x i < n := by
  induction t generalizing x with
  | zero => exact ⟨0,Nat.le_refl _,of_decide_eq_true h⟩
  | succ t ih =>
    rw [early,fast_step,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0,Nat.zero_le _,of_decide_eq_true h⟩
    obtain ⟨i,hi,lt⟩ := ih h
    rw [shift] at lt
    exact ⟨i+1,by omega,lt⟩

private theorem bump_combine (n : Nat) (a b : List Nat) :
    bump n (combine a b) = combine (bump n a) b := by
  induction n generalizing a b with
  | zero => cases a <;> cases b <;> simp [combine,bump] <;> omega
  | succ n ih =>
    cases a <;> cases b <;> simp [bump,combine,ih]
    exact ih [] _

theorem bins_append (d : Nat) (a b : List Nat) :
    bins d (a++b) = combine (bins d a) (bins d b) := by
  induction a with
  | nil => rfl
  | cons n xs ih => simp only [List.cons_append,bins,ih,bump_combine]

theorem merge {d : Nat} {xs ys a b u v : List Nat} (x : Group d xs a u) (y : Group d ys b v) :
    Group d (xs++ys) (combine a b) (u++v) := by
  obtain ⟨e,f,g,h⟩ := x
  obtain ⟨i,j,k,l⟩ := y
  simp only [aligned,safe,lows] at *
  simp [Group,bins_append,e,i,aligned,safe,lows,f,g,h,j,k,l]

theorem empty (d : Nat) : Group d [] [] [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem cut_step (d : Nat) : cut d ≤ cut (d+1) ∧ cut (d+1) ≤ cut d+1 := by
  unfold cut
  split <;> split <;> omega

-- A test can depend on the depth and the total number of odd updates.
abbrev Test := Nat → Nat → Bool

-- Explicit refinement of a binary progression, retaining the actual representatives.
def leaves (ok : Test) (n d : Nat) : Nat → List Nat
  | 0 => [n]
  | k+1 =>
    (if ok (d+1) (height n (d+1)) then leaves ok n (d+1) k else []) ++
    (if ok (d+1) (height (n+2^d) (d+1)) then leaves ok (n+2^d) (d+1) k else [])

-- The summary recurrence forgets the representative.
def ways (ok : Test) (d h : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    (if ok (d+1) h then ways ok (d+1) h k else 0) +
    (if ok (d+1) (h+1) then ways ok (d+1) (h+1) k else 0)

theorem exact_count (ok : Test) (n d k : Nat) :
    (leaves ok n d k).length = ways ok d (height n d) k := by
  induction k generalizing n d with
  | zero => rfl
  | succ k ih =>
    rw [leaves,ways,List.length_append]
    simp only [apply_ite List.length,List.length_nil,ih]
    have a := (lift n d 1).1
    rw [Nat.mul_one] at a
    have b := flip n d
    unfold height
    simp only [trace,ones,a]
    cases c : odd (run n d) <;> cases e : odd (run (n+2^d) d) <;>
      simp [c,e] at b <;> simp [Nat.add_comm]

def live (d h : Nat) := decide (cut d ≤ h)

-- A rational bound valid at every depth. Its use avoids giant powers in each row.
set_option exponentiation.threshold 512 in
private theorem crossing : 300001^306 < 2^485 * 100000^306 := by decide

set_option exponentiation.threshold 512 in
private theorem threshold (d h : Nat) (est : 2^d * 100000^h ≤ 300001^h) :
    cut d ≤ h := by
  by_cases z : d = 0
  · simp [cut,z]
  have pos : 0 < h := by
    apply Nat.lt_of_not_ge
    intro h0
    rw [show h=0 by omega] at est
    simp at est
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ d by omega)
    rw [Nat.pow_one] at this
    omega
  apply Nat.le_of_not_gt
  intro wrong
  have hd : 485*h ≤ d*306 := by unfold cut at wrong;split at wrong <;> omega
  have a := Nat.pow_le_pow_left est 306
  have b := Nat.pow_lt_pow_left crossing (by omega : h ≠ 0)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at a
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 306] at b
  have c := Nat.mul_le_mul_right (100000^(h*306)) (Nat.pow_le_pow_right (n := 2) (by decide) hd)
  exact (Nat.not_lt_of_ge (Nat.le_trans c a)) b

-- Include all values of the parameter. No lower bound is inferred from density.
theorem necessary (x : Nat) (big : 100000 ≤ x) (no : ∀ i, x ≤ run x i) (d : Nat) :
    live d (height x d) := by
  have est (t : Nat) : (2^t * 100000^(height x t)) * run x t ≤ 300001^(height x t) * x := by
    induction t with
    | zero => simp [height,trace,ones,run]
    | succ t ih =>
      have lo := no t
      have ht : height x (t+1) = height x t + (if odd (run x t) then 1 else 0) := rfl
      rw [ht,run,Nat.pow_succ]
      by_cases oddStep : odd (run x t)
      · have stepBound : 2*100000*jump (run x t) ≤ 300001*run x t := by
          simp only [jump,oddStep,ite_true]
          omega
        simp only [oddStep,ite_true,Nat.pow_succ]
        refine Nat.le_trans (m := (2^t * 100000^(height x t)) * (300001 * run x t)) ?_ ?_
        · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
            Nat.mul_le_mul_left (2^t * 100000^(height x t)) stepBound
        · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
            Nat.mul_le_mul_left 300001 ih
      · have stepBound : 2*jump (run x t) ≤ run x t := by
          simp only [jump,oddStep,Bool.false_eq_true,ite_false]
          omega
        simp only [oddStep,Bool.false_eq_true,ite_false,Nat.add_zero]
        exact Nat.le_trans (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (2^t * 100000^(height x t)) stepBound) ih
  apply decide_eq_true
  apply threshold
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left _ (no d)) (est d)) (by omega : 0 < x)

theorem complete (x n d k : Nat) (base : ∃ t, x = n + 2^d*t)
    (big : 100000 ≤ x) (no : ∀ i, x ≤ run x i) :
    ∃ b ∈ leaves live n d k, ∃ t, x = b + 2^(d+k)*t := by
  induction k generalizing n d with
  | zero => exact ⟨n,by simp [leaves],base⟩
  | succ k ih =>
    have child (b : Nat) (p : ∃ t, x = b + 2^(d+1)*t) :
        ∃ c ∈ (if live (d+1) (height b (d+1)) then leaves live b (d+1) k else []),
          ∃ t, x = c + 2^(d+(k+1))*t := by
      have same : height x (d+1) = height b (d+1) := by
        obtain ⟨t,e⟩ := p
        rw [e];exact congrArg ones (lift b (d+1) t).1
      rw [← same,ite_eq_left (necessary x big no _),show d+(k+1)=d+1+k by omega]
      exact ih b (d+1) p
    obtain ⟨t,e⟩ := base
    rw [leaves]
    by_cases h : t%2 = 0
    · obtain ⟨b,hb,q⟩ := child n ⟨t/2, by rw [Nat.pow_succ,Nat.mul_assoc,show 2*(t/2)=t by omega,e]⟩
      exact ⟨b,List.mem_append.mpr (.inl hb),q⟩
    · obtain ⟨b,hb,q⟩ := child (n+2^d) ⟨t/2,by
        rw [Nat.pow_succ,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm (2^d),← Nat.mul_succ,show (2*(t/2)).succ=t by omega,e]⟩
      exact ⟨b,List.mem_append.mpr (.inr hb),q⟩

open Problema.Links

def representatives (xs : List Nat) (d k : Nat) :=
  xs.flatMap (fun n => leaves live n d k)

def total (xs : List Nat) (d k : Nat) :=
  (xs.map (fun n => ways live d (height n d) k)).sum

theorem sum_count (xs : List Nat) (d k : Nat) :
    (representatives xs d k).length = total xs d k := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    simp only [representatives,total,List.flatMap_cons,List.length_append,
      List.map_cons,List.sum_cons,exact_count] at *
    rw [ih]

variable {d i j s : Nat}

theorem limit (p : Page collatz (2^d) ⟨2,1⟩ i) (q : Page collatz s ⟨2,1⟩ j)
    (k start : Nat) (cop : Nat.Coprime (2^(d+k)) s)
    (xs : List Nat) (nd : xs.Nodup)
    (ok : ∀ n ∈ xs, start ≤ n ∧ n < start+2^(d+k)*s ∧
      Pending (2^(d+k)) (representatives p.tree.todo d k) n ∧ q.Left n) :
    xs.length ≤ total p.tree.todo d k * j := by
  have v := product_bound (x := representatives p.tree.todo d k) (y := q.tree.todo) cop start xs nd ok
  rw [sum_count,q.count] at v
  exact v

-- Directly checked first drops discharge the finite exceptions. If the
-- period is at least the threshold, the representative is the only one to test.
theorem reduction (p : Page collatz (2^d) ⟨2,1⟩ i) (q : Page collatz s ⟨2,1⟩ j)
    (period : 100000 ≤ 2^d) (short : safe p.tree.todo 135) (k : Nat) :
    (∀ n, 0 < n → Reaches n) ↔
    ∀ n, p.Left n → q.Left n →
      Pending (2^(d+k)) (representatives p.tree.todo d k) n → Reaches n := by
  constructor
  · intro h n a _ _
    have := ((p.exact n).mp a).1
    exact h n (by omega)
  intro h n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos
    by_cases one : n = 1
    · exact ⟨0,one⟩
    by_cases a : Used p.tree.book n
    · exact method p.full.lemmas collatz_invariant n pos a (fun x hx lt => ih x lt hx)
    by_cases b : Used q.tree.book n
    · exact method q.full.lemmas collatz_invariant n pos b (fun x hx lt => ih x lt hx)
    have A := (p.exact n).mpr ⟨by omega,a⟩
    have B := (q.exact n).mpr ⟨by omega,b⟩
    by_cases no : ∀ t, n ≤ run n t
    · apply h n A B
      obtain ⟨u,mem,t,eq⟩ := A
      change n = u+2^d*t at eq
      have big : 100000 ≤ n := by
        cases t with
        | succ t => rw [Nat.mul_succ] at eq;omega
        | zero =>
          simp at eq
          subst u
          have st := List.all_eq_true.mp short n mem
          rw [Bool.or_eq_true] at st
          rcases st with st | st
          · exact of_decide_eq_true st
          obtain ⟨z,_,e⟩ := early_sound st
          exact False.elim (Nat.not_lt_of_ge (no z) e)
      obtain ⟨v,hv,hx⟩ := complete n u d k ⟨t,eq⟩ big no
      exact ⟨v,List.mem_flatMap.mpr ⟨u,mem,hv⟩,hx⟩
    obtain ⟨t,lt⟩ := Classical.not_forall.mp no
    rw [← ordinary] at lt
    obtain ⟨z,hz⟩ := ih _ (Nat.lt_of_not_ge lt) (positive pos _)
    have restart (m r : Nat) : orbit n (m+r) = orbit (orbit n m) r := by
      induction r with
      | zero => rfl
      | succ r e => rw [Nat.add_succ,orbit,e]; rfl
    exact ⟨_,(restart _ z).trans hz⟩

/-- A partial page may only replace obligations inside its own scope.
    Small starts are explicit unless they have separate descent proofs. -/
theorem local_reduction {b w : Nat} {t : Tree} (p : Report collatz b w (2^d) t) (k : Nat) :
    (∀ n, 0 < n → Reaches n) ↔
    ∀ n, 0 < n → (¬ (2 ≤ n ∧ n%w = b%w) ∨
      (Pending (2^d) t.todo n ∧
        (n < 100000 ∨ Pending (2^(d+k)) (representatives t.todo d k) n))) → Reaches n := by
  constructor
  · exact fun h n pos _ => h n pos
  intro h n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos
    by_cases active : 2 ≤ n ∧ n%w = b%w
    · by_cases used : Used t.book n
      · exact method p.lemmas collatz_invariant n pos used (fun x hx lt => ih x lt hx)
      have a := (p.remainder n).mpr ⟨active,used⟩
      by_cases small : n < 100000
      · exact h n pos (.inr ⟨a,.inl small⟩)
      by_cases no : ∀ i, n ≤ run n i
      · apply h n pos
        refine .inr ⟨a,.inr ?_⟩
        obtain ⟨u,mem,base⟩ := a
        obtain ⟨v,hv,hx⟩ := complete n u d k base (by omega) no
        exact ⟨v,List.mem_flatMap.mpr ⟨u,mem,hv⟩,hx⟩
      obtain ⟨z,lt⟩ := Classical.not_forall.mp no
      rw [← ordinary] at lt
      obtain ⟨r,hr⟩ := ih _ (Nat.lt_of_not_ge lt) (positive pos _)
      have restart (j q : Nat) : orbit n (j+q) = orbit (orbit n j) q := by
        induction q with
        | zero => rfl
        | succ q e => rw [Nat.add_succ,orbit,e]; rfl
      exact ⟨_,(restart _ r).trans hr⟩
    exact h n pos (.inl active)

end Problema.Prefix
