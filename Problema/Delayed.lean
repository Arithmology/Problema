import Problema.Prefix

namespace Problema.Delayed
open Collatz Profile Prefix Links

/-- Sufficient test for every start in a binary prefix to avoid early descent.
    Compare the growing slope to the denominator after each step. -/
def check (x g p : Nat) : Nat → Bool
  | 0 => decide (p ≤ g)
  | d+1 => decide (p ≤ g) && check (stepFast x) ((1+2*(x%2))*g) (2*p) d

def safe (a d : Nat) := check a 1 1 d

theorem restart (x d k : Nat) : run x (d+k) = run (run x d) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg jump ih

private theorem guard (x n g p d : Nat) (ok : check x g p d)
    (start : g*n ≤ p*x) (pos : 0 < p) (j : Nat) (hj : j ≤ d) : n ≤ run x j := by
  induction d generalizing x g p j with
  | zero =>
    rw [show j=0 by omega,run]
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right n (of_decide_eq_true ok)) start) pos
  | succ d ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases j with
    | zero => exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right n ok.1) start) pos
    | succ j =>
      have t : (1+2*(x%2))*x ≤ 2*stepFast x := by
        unfold stepFast
        rcases Nat.mod_two_eq_zero_or_one x with e|e <;> rw [e] <;> simp <;> omega
      have z := Nat.mul_le_mul_left (1+2*(x%2)) start
      have h := Nat.mul_le_mul_left p t
      rw [Nat.mul_left_comm _ p] at z
      rw [Nat.mul_left_comm p 2] at h
      rw [Nat.add_comm j,restart,run,run,← fast_step]
      refine ih _ _ _ ok.2 ?_ (by omega) _ (by omega)
      rw [Nat.mul_assoc,Nat.mul_assoc 2]
      exact Nat.le_trans z h

private theorem same (a x g p d : Nat) (e : trace a d = trace x d) :
    check a g p d = check x g p d := by
  have tr (n i : Nat) : trace n (i+1) = trace (jump n) i ++ [odd n] := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h : run n (i+1) = run (jump n) i := by rw [Nat.add_comm,restart];rfl
      rw [trace,ih,h,trace,List.cons_append]
  induction d generalizing a x g p with
  | zero => rfl
  | succ d ih =>
    rw [tr,tr] at e
    have r := congrArg List.reverse e
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.cons.injEq,List.reverse_inj] at r
    have m : a%2=x%2 := by
      have := r.1
      simp only [odd,decide_eq_decide] at this
      omega
    rw [check,check,m,fast_step,fast_step,ih _ _ _ _ r.2]


theorem stable {a x d : Nat} (ok : safe a d) (e : x%2^d = a%2^d) :
    ∀ j ≤ d, x ≤ run x j := by
  have c := same a x 1 1 d ((trace_iff ..).mpr e.symm)
  exact guard x x 1 1 d (c ▸ (show check a 1 1 d from ok)) (by simp) (by decide)

/-- Every odd stride hits every binary target. The lift constructs a
    nonnegative parameter, so the starting point can exceed any cutoff. -/
theorem meet (a b s k : Nat) (o : s%2=1) :
    ∃ t q, a+s*t = b+2^k*q := by
  induction k with
  | zero =>
    refine ⟨b,a+(s-1)*b,?_⟩
    rw [Nat.pow_zero,Nat.one_mul,Nat.sub_mul,Nat.one_mul]
    have := Nat.mul_le_mul_right b (show 1 ≤ s by omega)
    omega
  | succ k ih =>
    obtain ⟨t,q,h⟩ := ih
    by_cases v : q%2=0
    · exact ⟨t,q/2,by rw [Nat.pow_succ,Nat.mul_assoc,show 2*(q/2)=q by omega,h]⟩
    refine ⟨t+2^k,(q+s)/2,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,show 2*((q+s)/2)=q+s by omega,
      Nat.mul_add,Nat.mul_add,Nat.mul_comm s (2^k)]
    omega

/-- Two closed forms retain the parameter through a rise and a fall. -/
theorem rise (x u k : Nat) (h : x+1=2^k*u) :
    run x k + 1 = 3^k*u ∧ height x k = k ∧ ∀ j ≤ k, x ≤ run x j := by
  induction k generalizing x u with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at h
    exact ⟨by simpa [run],rfl,fun j l => by rw [show j=0 by omega,run];exact Nat.le_refl _⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at h
    have oddStep : x%2=1 := by omega
    have e : jump x + 1 = 2^k*(3*u) := by
      simp only [jump,odd,oddStep,decide_true,ite_true]
      rw [Nat.mul_left_comm];omega
    obtain ⟨a,b,c⟩ := ih (jump x) (3*u) e
    refine ⟨?_,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_assoc,Nat.add_comm k,restart];exact a
    · rw [← scan_height,scan,fast_step,scan_height,b,oddStep,Nat.add_comm]
    intro j lt
    cases j with
    | zero => exact Nat.le_refl _
    | succ j =>
      have l : x ≤ jump x := by simp [jump,odd,oddStep]; omega
      rw [Nat.add_comm j,restart]
      exact Nat.le_trans l (c j (by omega))

theorem fall (v e : Nat) :
    run (2^e*v) e = v ∧ height (2^e*v) e = 0 ∧
    ∀ j < e, 2*v ≤ run (2^e*v) j := by
  induction e with
  | zero => simp [run,height,trace,ones]
  | succ e ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm]
    let y := 2^e*v
    have even : (y*2)%2=0 := by omega
    have eq : jump (y*2) = y := by simp [jump,odd,even]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.add_comm e,restart,run,run,eq];exact ih.1
    · rw [← scan_height,scan,fast_step,eq,scan_height,ih.2.1,even]
    intro j lt
    cases j with
    | zero =>
      have a := Nat.mul_le_mul_right v (Nat.two_pow_pos e)
      rw [run];omega
    | succ j =>
      rw [Nat.add_comm j,restart,run,run,eq]
      exact ih.2.2 _ (by omega)


theorem height_add (x d k : Nat) :
    height x (d+k) = height x d + height (run x d) k := by
  induction k with
  | zero => simp [height,trace,ones]
  | succ k ih =>
    have step (a i : Nat) : height a (i+1) =
        height a i + (if odd (run a i) then 1 else 0) := rfl
    rw [← Nat.add_assoc,step,ih,restart,step,Nat.add_assoc]

private theorem upper (x d : Nat) : run x d ≤ 2^d*x := by
  induction d with
  | zero => simp [run]
  | succ d ih =>
    rw [run,Nat.pow_succ,Nat.mul_right_comm]
    unfold jump odd
    split <;> simp_all only [decide_eq_true_eq] <;> omega

/-- All starts in this progression have the indicated accelerated delay.
    This only requires prefix safety when proving the lower bound. -/
def Delays (a d s b k x : Nat) :=
  1 < x ∧ x%2^d=a%2^d ∧ x%s=b%s ∧ height x (d+k)=height a d+k ∧
  (∀ i ≤ d+k, x ≤ run x i) ∧ ∃ i ≤ 2*(d+k)+1, run x i < x

def Extension (a d s b k x : Nat) :=
  1 < x ∧ x%2^d=a%2^d ∧ x%s=b%s ∧ height x (d+k)=height a d+k ∧
  (safe a d → ∀ i ≤ d+k, x ≤ run x i) ∧ ∃ i ≤ 2*(d+k)+1, run x i < x

def Continued (a d s b k x : Nat) :=
  1 < x ∧ x%2^d=a%2^d ∧ x%s=b%s ∧ height x (d+k)=height a d+k ∧
  ((∀ i ≤ d, x ≤ run x i) → ∀ i ≤ d+k, x ≤ run x i) ∧
  ∃ i ≤ 2*(d+k)+1, run x i < x

private theorem delayed {a d s b k x u v : Nat} (big : 1 < x)
    (part : x%2^d=a%2^d) (other : x%s=b%s)
    (up : run x d+1 = 2^k*u) (down : run x (d+k) = 2^(d+k+1)*v) :
    Continued a d s b k x := by
  obtain ⟨_,h,l⟩ := rise _ _ _ up
  have high := upper x (d+k)
  rw [down,Nat.pow_succ,Nat.mul_assoc] at high
  have := Nat.le_of_mul_le_mul_left high (Nat.two_pow_pos _)
  refine ⟨big,part,other,?_,?_,d+k+(d+k+1),by omega,?_⟩
  · rw [height_add,h,height,(trace_iff ..).mpr part];rfl
  · intro ok j hj
    by_cases small : j ≤ d
    · exact ok j small
    rw [show j=d+(j-d) by omega,restart]
    exact Nat.le_trans (ok d (by omega)) (l _ (by omega))
  rw [restart,down,(fall v _).1]
  omega

private theorem target (x s d t b : Nat) (o : s%2=1) :
    ∃ i j, run (x+2^d*(s*i)) d + b = 2^t*j := by
  have odd : (slope (trace x d)*s)%2=1 := by rw [Nat.mul_mod,slope_odd,o]
  obtain ⟨i,j,h⟩ := meet (run x d+b) 0 _ t odd
  refine ⟨i,j,?_⟩
  rw [(lift ..).2,← Nat.mul_assoc]
  omega

/-- Every finite binary class, with any odd congruence, admits
    arbitrarily large descending extensions. -/
theorem continueFrom {s : Nat} (o : s%2=1) (a d b k cutoff : Nat) :
    ∃ x ≥ cutoff, Continued a d s b k x := by
  obtain ⟨i,j,h⟩ := meet (b+s*(cutoff+2)) a s d o
  let z := a+2^d*j
  have hi : cutoff+2 ≤ z := by
    have := Nat.mul_le_mul_right (cutoff+2) (show 1 ≤ s by omega)
    unfold z;omega
  obtain ⟨t,u,r⟩ := target z s d k 1 o
  let y := z+2^d*(s*t)
  obtain ⟨q,v,w⟩ := target y s (d+k) (d+k+1) 0 o
  let x := y+2^(d+k)*(s*q)
  have link : x = z+2^d*(s*(t+2^k*q)) := by
    unfold x y
    rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_add s,Nat.mul_left_comm s (2^k),
      Nat.mul_add (2^d),Nat.add_assoc]
  have low : 1 < x ∧ cutoff ≤ x := by omega
  refine ⟨x,low.2,delayed (u:=u+slope (trace y d)*(s*q)) (v:=v) low.1 ?_ ?_ ?_ ?_⟩
  · rw [link,Nat.add_mul_mod_self_left]
    exact Nat.add_mul_mod_self_left _ _ _
  · rw [link,Nat.mul_left_comm,Nat.add_mul_mod_self_left]
    unfold z
    rw [← h,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  · unfold x
    rw [Nat.pow_add,Nat.mul_assoc,(lift ..).2,Nat.mul_add,Nat.mul_left_comm (slope _)]
    change run y d+1 = 2^k*u at r
    omega
  · exact (Nat.add_zero _).symm.trans w


theorem extend {s : Nat} (o : s%2=1) (a d b k cutoff : Nat) :
    ∃ x ≥ cutoff, Extension a d s b k x := by
  obtain ⟨x,hi,p,e,r,h,u,l⟩ := continueFrom o a d b k cutoff
  exact ⟨x,hi,p,e,r,h,fun ok => u (stable ok e),l⟩

theorem unbounded {a d s : Nat} (ok : safe a d) (o : s%2=1) (b k cutoff : Nat) :
    ∃ x ≥ cutoff, Delays a d s b k x := by
  obtain ⟨x,hi,p,e,r,h,u,l⟩ := extend o a d b k cutoff
  exact ⟨x,hi,p,e,r,h,u ok,l⟩

/-- Any all-odd extension remains in the certified prefix filter, even if
    the initial odd count sits exactly at the cutoff. -/
theorem retained {x a d k : Nat} (base : ∃ t, x=a+2^d*t)
    (ok : cut d ≤ height a d) (full : height x (d+k) = height a d + k) :
    Pending (2^(d+k)) (leaves live a d k) x := by
  induction k generalizing a d with
  | zero => exact ⟨a,by simp [leaves],base⟩
  | succ k ih =>
    have child (b : Nat) (p : ∃ t, x=b+2^(d+1)*t) :
        Pending (2^(d+k.succ))
          (if live (d+1) (height b (d+1)) then leaves live b (d+1) k else []) x := by
      have max (n j : Nat) : height n j ≤ j := by
        induction j with
        | zero => exact Nat.le_refl _
        | succ j h =>
          have e : height n (j+1) = height n j + (if odd (run n j) then 1 else 0) := rfl
          rw [e];split <;> omega
      have same {z u : Nat} (hz : ∃ t, x=z+2^u*t) : height x u = height z u := by
        obtain ⟨t,ht⟩ := hz
        rw [height,ht,(lift ..).1];rfl
      have e : height b (d+1) = height a d+1 := by
        have h := max (run x (d+1)) k
        have t := max (run x d) 1
        rw [show d+k.succ=d+1+k by omega,height_add x (d+1) k] at full
        rw [← same p]
        have := same base
        have := height_add x d 1
        omega
      have v : cut (d+1) ≤ height b (d+1) := by have := cut_step d; omega
      rw [show d+k.succ=d+1+k by omega] at full ⊢
      rw [show live (d+1) (height b (d+1)) = true from decide_eq_true v,ite_eq_left rfl]
      exact ih p v (by omega)
    rw [leaves]
    obtain ⟨t,h⟩ := base
    by_cases q : t%2=0
    · obtain ⟨z,l,v⟩ := child a ⟨t/2, by rw [Nat.pow_succ,Nat.mul_assoc,
          show 2*(t/2)=t by omega,h]⟩
      exact ⟨z,List.mem_append_left _ l,v⟩
    obtain ⟨z,l,v⟩ := child (a+2^d) ⟨t/2, by
      have e : t = 1+2*(t/2) := by omega
      conv => lhs;rw [h,e]
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.add_assoc]⟩
    exact ⟨z,List.mem_append_right _ l,v⟩


/-- The two columns of each equation check the constant term and the
    coefficient of the free parameter independently. -/
structure Series where
  start : Nat
  stride : Nat
  riseBase : Nat
  riseStep : Nat
  last : Nat
  gain : Nat

def Series.check (r : Series) (a d s b k e : Nat) := decide (
  a ≤ r.start ∧ 1 < r.start ∧ r.start%2^d=a%2^d ∧ r.start%s=b%s ∧
  r.stride=s*2^(d+k+e) ∧ 0 < r.stride ∧ 0 < e ∧
  run a d + slope (trace a d)*((r.start-a)/2^d)+1 = 2^k*r.riseBase ∧
  slope (trace a d)*(s*2^(k+e)) = 2^k*r.riseStep ∧
  3^k*r.riseBase = 2^e*r.last+1 ∧ 3^k*r.riseStep = 2^e*r.gain ∧
  r.last < r.start ∧ r.gain ≤ r.stride ∧ r.start ≤ 2*r.last ∧ r.stride ≤ 2*r.gain)

def First (n i j y : Nat) :=
  (∀ t < i, n ≤ run n t) ∧ run n i = y ∧
  (∀ t < j, n ≤ orbit n t) ∧ orbit n j = y ∧ 0 < y ∧ y < n

theorem earlier (x i : Nat) (h : ∀ t < i, x ≤ run x t) :
    ∀ t < ticks (trace x i), x ≤ orbit x t := by
  induction i with
  | zero => simp [trace,ticks]
  | succ i ih =>
    intro t ht
    by_cases q : t < ticks (trace x i)
    · exact ih (fun j hj => h j (by omega)) t q
    have low := h i (by omega)
    change t < cost (odd (run x i)) + ticks (trace x i) at ht
    unfold cost at ht
    by_cases eq : t = ticks (trace x i)
    · rwa [eq,ordinary]
    have b : odd (run x i) = true := by split at ht <;> first | assumption | omega
    rw [show t=ticks (trace x i)+1 by split at ht <;> omega,orbit,ordinary,step,
      of_decide_eq_true b]
    simp;omega

theorem elapsed (x d : Nat) : ticks (trace x d) = d + height x d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [ticks,height,trace,List.map_cons,List.sum_cons,ones,cost] at ih ⊢
    split <;> omega

theorem Series.correct {r : Series} {a d s b k e : Nat}
    (ok : safe a d) (valid : r.check a d s b k e) (t : Nat) :
    let n := r.start+r.stride*t
    n%2^d=a%2^d ∧ n%s=b%s ∧ height n (d+k)=height a d+k ∧
    First n (d+k+e) (d+k+e+height a d+k) (r.last+r.gain*t) := by
  unfold Series.check at valid
  obtain ⟨le,pos,part,other,width,_,pe,h₀,h₁,h₂,h₃,lo,lg,hi,hg⟩ := of_decide_eq_true valid
  let n := r.start+r.stride*t
  let u := r.riseBase+r.riseStep*t
  let v := r.last+r.gain*t
  have rep : n = a+2^d*((r.start-a)/2^d+s*2^(k+e)*t) := by
    have rem := Nat.mod_add_div r.start (2^d)
    have rem' := Nat.mod_add_div a (2^d)
    have dv : 2^d ∣ r.start-a := by
      exact ⟨r.start/2^d-a/2^d,by rw [Nat.mul_sub];omega⟩
    unfold n
    rw [Nat.mul_add,Nat.mul_div_cancel' dv,width,Nat.add_assoc d,Nat.pow_add,
      Nat.mul_left_comm s,← Nat.mul_assoc (2^d) _ t]
    omega
  have p : n%2^d=a%2^d := by rw [rep,Nat.add_mul_mod_self_left]
  have q : n%s=b%s := by unfold n; rw [width,Nat.mul_assoc,Nat.add_mul_mod_self_left,other]
  have up : run n d+1 = 2^k*u := by
    rw [rep,(lift ..).2,Nat.mul_add,← Nat.mul_assoc _ _ t,h₁]
    unfold u
    rw [Nat.mul_add,← Nat.mul_assoc _ _ t]
    omega
  obtain ⟨endRise,h,earlyRise⟩ := rise _ _ _ up
  have down : run n (d+k)=2^e*v := by
    rw [restart]
    unfold u at endRise
    rw [Nat.mul_add,← Nat.mul_assoc _ _ t,h₂,h₃] at endRise
    unfold v
    rw [Nat.mul_add,← Nat.mul_assoc _ _ t]
    omega
  have count : height n (d+k)=height a d+k := by
    rw [height_add,h,height,(trace_iff ..).mpr p];rfl
  have before : ∀ j < d+k+e, n ≤ run n j := by
    intro j lt
    by_cases m : j ≤ d
    · exact stable ok p j m
    by_cases l : j ≤ d+k
    · rw [show j=d+(j-d) by omega,restart]
      exact Nat.le_trans (stable ok p d (by omega)) (earlyRise _ (by omega))
    rw [show j=d+k+(j-(d+k)) by omega,restart,down]
    apply Nat.le_trans _ ((fall v e).2.2 _ (by omega))
    unfold v n
    rw [Nat.mul_add,← Nat.mul_assoc _ _ t]
    exact Nat.add_le_add hi (Nat.mul_le_mul_right _ hg)
  have last : run n (d+k+e)=v := by rw [restart,down,(fall ..).1]
  have time : ticks (trace n (d+k+e))=d+k+e+height a d+k := by
    rw [elapsed,height_add,count,down,(fall ..).2.1];omega
  have eq := (ordinary n (d+k+e)).trans last
  have prev := earlier n _ before
  rw [time] at eq prev
  have hn : 0 < n := by unfold n;omega
  have less : v < n := Nat.add_lt_add_of_lt_of_le lo (Nat.mul_le_mul_right t lg)
  exact ⟨p,q,count,before,last,prev,eq,by change 0 < v;rw [← eq];exact positive hn _,less⟩

end Problema.Delayed
