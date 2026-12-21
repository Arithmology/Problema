import Problema.Family

/- One accelerated step performs one ordinary step on evens and two on odds.
   All descent statements below refer back to the ordinary map. -/
namespace Problema.Collatz

def step (n : Nat) := if n % 2 = 0 then n/2 else 3*n+1

def orbit (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => step (orbit n t)

def Drops (n limit : Nat) : Prop := ∃ i, i ≤ limit ∧ 0 < orbit n i ∧ orbit n i < n

theorem descent_iff : (∀ n, 0 < n → ∃ t, orbit n t = 1) ↔
    ∀ n, 1 < n → ∃ limit, Drops n limit := by
  constructor
  · intro h n hn
    obtain ⟨t, ht⟩ := h n (by omega)
    exact ⟨t,t,Nat.le_refl t,by omega⟩
  · intro h n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases one : n = 1
      · exact ⟨0,one⟩
      obtain ⟨_,s,_,pos,lt⟩ := h n (by omega)
      obtain ⟨t,ht⟩ := ih _ lt pos
      have restart (j : Nat) : orbit n (s+j) = orbit (orbit n s) j := by
        induction j with
        | zero => rfl
        | succ j hj => rw [Nat.add_succ,orbit,hj]; rfl
      exact ⟨s+t, (restart t).trans ht⟩

def odd (n : Nat) := decide (n % 2 = 1)
def jump (n : Nat) := if odd n then (3*n+1)/2 else n/2
def factor (o : Bool) : Nat := if o then 3 else 1
def cost (o : Bool) : Nat := if o then 2 else 1
def price (o : Bool) : Nat := if o then 7 else 4

def run (n : Nat) : Nat → Nat
  | 0 => n
  | d+1 => jump (run n d)

-- Store parity in reverse order so extension takes constant time.
def trace (n : Nat) : Nat → List Bool
  | 0 => []
  | d+1 => odd (run n d) :: trace n d

def slope (w : List Bool) := (w.map factor).prod
def ticks (w : List Bool) := (w.map cost).sum
def weight (w : List Bool) := (w.map price).prod

theorem ordinary (n d : Nat) : orbit n (ticks (trace n d)) = run n d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [trace,run]
    change orbit n (cost (odd (run n d)) + ticks (trace n d)) = _
    rw [Nat.add_comm]
    unfold cost odd
    simp only [decide_eq_true_eq]
    split <;> simp only [orbit,ih,step,jump,odd,decide_eq_true_eq] <;> (repeat' split) <;> omega

theorem ticks_le (n d : Nat) : ticks (trace n d) ≤ 2*d := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    rw [trace]
    change cost _ + ticks (trace n d) ≤ _
    unfold cost
    split <;> omega

theorem slope_odd (w : List Bool) : slope w % 2 = 1 := by
  induction w with
  | nil => rfl
  | cons h t ih =>
    change factor h * slope t % 2 = 1
    unfold factor
    split <;> omega

/-- All starts in a residue class take the same branches. -/
theorem lift (n d k : Nat) :
    trace (n + 2^d*k) d = trace n d ∧
    run (n + 2^d*k) d = run n d + slope (trace n d)*k := by
  induction d generalizing k with
  | zero => simp [run,trace,slope]
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨a,b⟩ := ih (2*k)
    rw [trace,trace,run,run,a,b,Nat.mul_left_comm (slope _) 2]
    have parity (x y : Nat) : odd (x+2*y) = odd x := by simp [odd]
    rw [parity]
    refine ⟨rfl, ?_⟩
    change _ = _ + factor _ * slope _ * k
    rw [Nat.mul_assoc]
    unfold jump factor
    rw [parity]
    split <;> omega

private theorem split_run (n d : Nat) :
    run n d = run (n % 2^d) d + slope (trace (n % 2^d) d)*(n / 2^d) := by
  simpa only [Nat.mod_add_div] using (lift (n % 2^d) d (n / 2^d)).2

/-- A word that occurs determines exactly one residue and vice versa. -/
theorem trace_iff (n m d : Nat) :
    trace n d = trace m d ↔ n % 2^d = m % 2^d := by
  constructor
  · induction d with
    | zero => simp; omega
    | succ d ih =>
      rw [trace,trace,List.cons.injEq]
      rintro ⟨eq,eq'⟩
      have same := ih eq'
      rw [split_run n d,split_run m d,same] at eq
      unfold odd at eq
      rw [decide_eq_decide, Nat.add_mod, Nat.add_mod (run _ _) (_ * _),
        Nat.mul_mod, Nat.mul_mod (slope _) (m / _), slope_odd] at eq
      rw [Nat.pow_succ,Nat.mod_mul,Nat.mod_mul (x := m),same]
      congr 2
      omega
  · intro same
    have reduce (x : Nat) : trace x d = trace (x % 2^d) d := by
      simpa only [Nat.mod_add_div] using (lift (x % 2^d) d (x / 2^d)).1
    rw [reduce n,reduce m,same]

/-- At each depth, splitting a residue gives both next parities. -/
theorem flip (n d : Nat) : odd (run (n + 2^d) d) ≠ odd (run n d) := by
  have eq := (lift n d 1).2
  simp only [Nat.mul_one] at eq
  rw [eq]
  unfold odd
  rw [Nat.add_mod,slope_odd]
  intro bad
  have := decide_eq_decide.mp bad
  omega

def residues : Nat → List Nat
  | 0 => [0]
  | d+1 => residues d ++ (residues d).map (· + 2^d)

theorem residue_list (d : Nat) : (residues d).Nodup ∧ (residues d).length = 2^d ∧
    ∀ x, x ∈ residues d ↔ x < 2^d := by
  induction d with
  | zero => simp [residues]
  | succ d ih =>
    obtain ⟨nd,len,mem⟩ := ih
    rw [residues,Nat.pow_succ]
    refine ⟨List.nodup_append.mpr ⟨nd,?_,?_⟩, ?_, ?_⟩
    · apply List.pairwise_map.mpr
      exact nd.imp fun ne h => ne (Nat.add_right_cancel h)
    · intro a ha b hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      have := (mem a).mp ha
      omega
    · simp [len,Nat.mul_two]
    · intro x
      simp only [List.mem_append,List.mem_map,mem]
      constructor
      · rintro (h|⟨y,hy,rfl⟩) <;> omega
      · intro h
        by_cases small : x < 2^d
        · exact .inl small
        · exact .inr ⟨x - 2^d,by omega,by omega⟩

private theorem mass_split (d : Nat) (xs : List Nat) :
    ((xs ++ xs.map (· + 2^d)).map (fun n => weight (trace n (d+1)))).sum =
      11 * (xs.map (fun n => weight (trace n d))).sum := by
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def]
  induction xs with
  | nil => simp
  | cons n xs ih =>
    simp only [List.map_cons,List.sum_cons, trace, weight, List.prod_cons] at *
    have := flip n d
    have h := (lift n d 1).1
    simp only [Nat.mul_one] at h
    rw [h]
    cases a : odd (run n d) <;> cases b : odd (run (n + 2^d) d) <;>
      simp [a,b] at this <;> simp only [price,ite_true,Bool.false_eq_true,ite_false] at * <;> omega

theorem mass (d : Nat) :
    ((residues d).map (fun n => weight (trace n d))).sum = 11^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [residues,mass_split,ih,Nat.pow_succ,Nat.mul_comm]

theorem positive {n : Nat} (h : 0 < n) (i : Nat) : 0 < orbit n i := by
  induction i with
  | zero => exact h
  | succ i ih => rw [orbit,step]; split <;> omega

private theorem small {n : Nat} (hn : 1 < n) (lo : n < 16) : Drops n 24 := by
  have check : (List.range 16).all (fun x => decide (x ≤ 1) ||
      (List.range 25).any (fun i => decide (orbit x i < x))) = true := by decide
  have h := List.all_eq_true.mp check n (List.mem_range.mpr lo)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range] at h
  obtain h|⟨t,ht,lt⟩ := h
  · omega
  · exact ⟨t,by omega,positive (by omega) t,lt⟩

/-- While the trajectory stays at least 16, an even step multiplies by
    16/32, and an odd pair multiplies by at most 49/32. -/
private theorem potential (n d : Nat) (hn : 16 ≤ n) (h : ¬ Drops n (2*d)) :
    32^d * run n d ≤ weight (trace n d)^2 * n := by
  induction d with
  | zero => simp [run,trace,weight]
  | succ d ih =>
    have prev : ¬ Drops n (2*d) := by
      rintro ⟨i,hi,rest⟩
      exact h ⟨i,by omega,rest⟩
    have big : 16 ≤ run n d := by
      rw [← ordinary]
      have ht := ticks_le n d
      have hp := positive (n := n) (by omega) (ticks (trace n d))
      apply Nat.le_of_not_gt
      intro hl
      exact prev ⟨_,ht,hp,by omega⟩
    have localBound : 32 * jump (run n d) ≤ price (odd (run n d))^2 * run n d := by
      unfold jump price
      split <;> omega
    rw [trace,run,Nat.pow_succ,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ localBound) ?_
    change _ ≤ (price _ * weight _)^2 * n
    rw [Nat.mul_pow,Nat.mul_assoc,Nat.mul_left_comm (32^d)]
    exact Nat.mul_le_mul_left _ (ih prev)

def heavy (m r : Nat) := decide (32^m ≤ weight (trace r (2*m)))

/-- The mask is periodic. Every start above 1 outside it drops in time. -/
theorem light_drops (m n : Nat) (hn : 1 < n) (clear : heavy m (n % 2^(2*m)) = false) :
    Drops n (max 24 (4*m)) := by
  by_cases lo : n < 16
  · obtain ⟨t,ht,a⟩ := small hn lo
    exact ⟨t,by omega,a⟩
  have eq := (lift (n % 2^(2*m)) (2*m) (n / 2^(2*m))).1
  simp only [Nat.mod_add_div] at eq
  unfold heavy at clear
  rw [← eq,decide_eq_false_iff_not] at clear
  apply Classical.byContradiction
  intro no
  have prev : ¬ Drops n (2*(2*m)) := by
    rintro ⟨t,ht,a⟩
    exact no ⟨t,by omega,a⟩
  have big : n ≤ run n (2*m) := by
    rw [← ordinary]
    have ht := ticks_le n (2*m)
    apply Nat.le_of_not_gt
    intro lt
    exact prev ⟨_,ht,positive (by omega) _,lt⟩
  have h := Nat.le_trans (Nat.mul_le_mul_left _ big) (potential n (2*m) (by omega) prev)
  rw [Nat.mul_comm 2 m,Nat.pow_mul,Nat.mul_comm m 2] at h
  exact Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left (Nat.lt_of_not_ge clear) (by decide)) (by omega))

def remaining (m : Nat) := (residues (2*m)).filter (heavy m)

private theorem weigh (m : Nat) (xs : List Nat) :
    (xs.filter (heavy m)).length * 32^m ≤ (xs.map (fun r => weight (trace r (2*m)))).sum := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rename_i h
      rw [heavy,decide_eq_true_eq] at h
      rw [List.length_cons,Nat.succ_mul]
      omega
    · omega

theorem tail (m : Nat) : (remaining m).length * 32^m ≤ 121^m := by
  have h := weigh m (residues (2*m))
  rw [mass,Nat.pow_mul] at h
  exact h

/-- Any requested number of decimal places, without evaluating an exponential list. -/
theorem decimal (digits : Nat) :
    (remaining (41*digits)).length * 10^digits ≤ 2^(82*digits) := by
  have h := Nat.mul_le_mul_right (10^digits) (tail (41*digits))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 32) (n := 41*digits) (by decide))
  rw [← Nat.mul_assoc,Nat.mul_comm (32^_),Nat.mul_comm (32^_)]
  refine Nat.le_trans h ?_
  rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

/-- The mask contains all failures, but may also contain successful starts. -/
theorem mask (p n : Nat) (hn : 1 < n) (h : ¬ Drops n (164*p)) (hp : 0 < p) :
    n % 2^(82*p) ∈ remaining (41*p) := by
  have clear : heavy (41*p) (n % 2^(2*(41*p))) = true := by
    cases e : heavy (41*p) (n % 2^(2*(41*p))) with
    | true => rfl
    | false =>
      obtain ⟨i,hi,rest⟩ := light_drops _ _ hn e
      exact False.elim (h ⟨i,by omega,rest⟩)
  rw [remaining,List.mem_filter,(residue_list _).2.2,show 82*p = 2*(41*p) by omega]
  exact ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)),clear⟩

private theorem close {x y m : Nat} (h : x%m = y%m) (a : x < y+m) (b : y < x+m) :
    x = y := by
  have := Nat.mod_add_div x m
  have := Nat.mod_add_div y m
  by_cases lt : x/m < y/m
  · have l := Nat.mul_le_mul_left m lt
    rw [Nat.mul_succ] at l
    omega
  by_cases gt : y/m < x/m
  · have l := Nat.mul_le_mul_left m gt
    rw [Nat.mul_succ] at l
    omega
  have e : x/m = y/m := by omega
  rw [← Nat.mod_add_div x m,h,e,Nat.mod_add_div]

def BlockBound (depth time scale : Nat) : Prop :=
  ∀ (start : Nat) (xs : List Nat), xs.Nodup →
    (∀ n ∈ xs, 1 < n ∧ start ≤ n ∧ n < start + 2^depth ∧ ¬ Drops n time) →
      xs.length * scale ≤ 2^depth

/-- Count actual exceptions on any full block, using injectivity of reduction. -/
theorem block (p : Nat) (hp : 0 < p) : BlockBound (82*p) (164*p) (10^p) := by
  intro start xs nd bad
  let ys := xs.map (· % 2^(82*p))
  have unique : ys.Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro x y hx hy ne eq
    obtain ⟨_,a,b,_⟩ := bad x hx
    obtain ⟨_,c,d,_⟩ := bad y hy
    exact ne (close eq (by omega) (by omega))
  have sub : ys ⊆ remaining (41*p) := by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hr
    exact mask p n (bad n hn).1 (bad n hn).2.2.2 hp
  have bound := unique.length_le_of_subset sub
  rw [show ys.length = xs.length by simp [ys]] at bound
  exact Nat.le_trans (Nat.mul_le_mul_right _ bound) (decimal p)

private theorem repeated (rs : List Nat) (m k : Nat) :
    (rs.flatMap (fun r => (List.range k).map (fun i => r + m*i))).length = rs.length*k := by
  induction rs with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]

/-- Every distinct set of exceptions below N has size at most (N+period)/10^p.
    This includes partial blocks and needs no assumption of random parity. -/
theorem initial (p n : Nat) (hp : 0 < p) (xs : List Nat) (nd : xs.Nodup)
    (bad : ∀ x ∈ xs, 1 < x ∧ x < n ∧ ¬ Drops x (164*p)) :
    xs.length * 10^p ≤ n + 2^(82*p) := by
  let m := 2^(82*p)
  let k := n/m+1
  have sub : xs ⊆ (remaining (41*p)).flatMap (fun r =>
      (List.range k).map (fun i => r + m*i)) := by
    intro x hx
    obtain ⟨a,b,c⟩ := bad x hx
    exact List.mem_flatMap.mpr ⟨x%m, mask p x a c hp, List.mem_map.mpr
      ⟨x/m,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt b))),
       Nat.mod_add_div x m⟩⟩
  have bound := nd.length_le_of_subset sub
  rw [repeated] at bound
  apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right k (decimal p))
  exact Nat.mul_succ m (n/m) ▸ Nat.add_le_add_right (Nat.mul_div_le n m) m

/-- In the natural density sense, the set of starts that never descend has
    density zero. This statement does not assert that the set is empty. -/
theorem density_one (q : Nat) : ∃ cutoff, ∀ n ≥ cutoff, ∀ xs : List Nat, xs.Nodup →
    (∀ x ∈ xs, 1 < x ∧ x < n ∧ ∀ t, ¬ Drops x t) → xs.length * q ≤ n := by
  let p := 2*q+1
  refine ⟨2^(82*p),?_⟩
  intro n hn xs nd bad
  have h := initial p n (by unfold p; omega) xs nd fun x hx =>
    ⟨(bad x hx).1,(bad x hx).2.1,(bad x hx).2.2 _⟩
  have le : 2*q ≤ 10^p := by
    have := Nat.lt_two_pow_self (n := p)
    have := Nat.pow_le_pow_left (show 2 ≤ 10 by decide) p
    unfold p at *
    omega
  have l := Nat.mul_le_mul_left xs.length le
  rw [Nat.mul_left_comm] at l
  omega

/-- No fixed time horizon can certify all starts. For example, starts one
    below a large power of two can begin with arbitrarily many odd pairs. -/
theorem delay (d n : Nat) (h : 2^d ∣ n+1) : ∀ i ≤ d, n ≤ orbit n i := by
  induction d generalizing n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    rw [this,orbit]
    exact Nat.le_refl n
  | succ d ih =>
    obtain ⟨a,ha⟩ := h
    rw [Nat.pow_succ,Nat.mul_right_comm] at ha
    have even : n % 2 ≠ 0 := by omega
    intro i hi
    match i with
    | 0 => exact Nat.le_refl n
    | 1 => simp only [orbit,step,even,ite_false]; omega
    | t+2 =>
      let y := (3*n+1)/2
      have hy : 2^d ∣ y+1 := by
        refine ⟨a*3,?_⟩
        rw [← Nat.mul_assoc]
        unfold y
        omega
      have shift (j : Nat) : orbit n (j+2) = orbit y j := by
        induction j with
        | zero =>
          simp only [orbit,step,even,ite_false]
          unfold y
          split <;> omega
        | succ j hj => rw [orbit,hj]; rfl
      rw [shift]
      exact Nat.le_trans (show n ≤ y by unfold y; omega) (ih y hy t (by omega))

theorem open_horizon (d : Nat) : ∃ n, 1 < n ∧ ¬ Drops n d := by
  have p := Nat.pow_pos (a := 2) (n := d) (by decide)
  refine ⟨2^d*4-1,by omega,?_⟩
  rintro ⟨t,ht,_,lt⟩
  exact Nat.not_lt_of_ge (delay d _ ⟨4,by omega⟩ t ht) lt

/- A cell describes precisely the starts base + stride*k (k ≥ 0), with
   value height + gain*k after time ordinary steps. All of these fields
   are checked. Enumerate from 2 so that 0 and 1 need no exceptions. -/
structure Cell where
  base : Nat
  stride : Nat
  height : Nat
  gain : Nat
  time : Nat
  word : List Bool
  deriving DecidableEq, Repr

namespace Cell

def root : Cell := ⟨2,1,2,1,0,[]⟩

def live (c : Cell) := decide (c.base ≤ c.height ∧ c.stride ≤ c.gain)
def done (c : Cell) := decide (c.height < c.base ∧ c.gain ≤ c.stride)

def child (c : Cell) (bit : Nat) : Cell :=
  let v := c.height + c.gain * bit
  let o := odd v
  ⟨c.base + c.stride*bit, c.stride*2, jump v, factor o * c.gain,
   cost o + c.time, o :: c.word⟩

def Has (c : Cell) (n : Nat) := ∃ k, n = c.base + c.stride*k

structure Real (c : Cell) : Prop where
  base : 2 ≤ c.base
  least : c.base < 2+c.stride
  width : c.stride = 2^c.word.length
  path : trace c.base c.word.length = c.word
  value : run c.base c.word.length = c.height
  scale : slope c.word = c.gain
  elapsed : ticks c.word = c.time
  before : ∀ n, c.Has n → ∀ i < c.time, n ≤ orbit n i

variable {c : Cell}

theorem root_real : Real root :=
  ⟨by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ _ _ h => by simp [root] at h⟩

theorem Real.affine (h : Real c) (k : Nat) :
    trace (c.base+c.stride*k) c.word.length = c.word ∧
    run (c.base+c.stride*k) c.word.length = c.height+c.gain*k := by
  rw [h.width]
  simpa only [h.path,h.value,h.scale] using lift c.base c.word.length k

theorem Real.address (h : Real c) (n : Nat) (hn : 2 ≤ n) :
    c.Has n ↔ trace n c.word.length = c.word := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (h.affine k).1
  · intro eq
    have e := (trace_iff n c.base _).mp (eq.trans h.path.symm)
    rw [← h.width] at e
    have a := Nat.mod_add_div n c.stride
    have b := Nat.mod_add_div c.base c.stride
    have le : c.base / c.stride ≤ n / c.stride := by
      apply Nat.le_of_not_gt
      intro lt
      have l := Nat.mul_le_mul_left c.stride lt
      rw [Nat.mul_succ] at l
      have := h.least
      omega
    refine ⟨n/c.stride-c.base/c.stride,?_⟩
    rw [Nat.mul_sub]
    have bound := Nat.mul_le_mul_left c.stride le
    omega

theorem Real.endpoint (h : Real c) (k : Nat) :
    orbit (c.base+c.stride*k) c.time = c.height+c.gain*k := by
  obtain ⟨a,b⟩ := h.affine k
  rw [← h.elapsed,← a,ordinary,b]

theorem Real.continues (h : Real c) (l : c.live) {n : Nat} (hn : c.Has n) :
    n ≤ orbit n c.time := by
  obtain ⟨k,rfl⟩ := hn
  rw [h.endpoint]
  obtain ⟨a,b⟩ := of_decide_eq_true l
  exact Nat.add_le_add a (Nat.mul_le_mul_right _ b)

theorem Real.first (h : Real c) (f : c.done) {n : Nat} (hn : c.Has n) :
    (∀ i < c.time, n ≤ orbit n i) ∧ 0 < orbit n c.time ∧ orbit n c.time < n := by
  refine ⟨h.before _ hn,?_⟩
  obtain ⟨k,rfl⟩ := hn
  have := h.base
  refine ⟨positive (by omega) _,?_⟩
  rw [h.endpoint]
  obtain ⟨a,b⟩ := of_decide_eq_true f
  exact Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right _ b)

theorem child_has (c : Cell) (b n : Nat) :
    (c.child b).Has n ↔ ∃ k, n = c.base + c.stride*(b+2*k) := by
  simp only [Has,child,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem Real.next (h : Real c) (l : c.live) (b : Nat) (hb : b ≤ 1) :
    Real (c.child b) := by
  obtain ⟨a,v⟩ := h.affine b
  have stepPath : trace (c.child b).base (c.child b).word.length = (c.child b).word := by
    simp only [child,List.length_cons,trace,a,v]
  constructor
  · have := h.base; simp only [child]; omega
  · have := h.least
    simp only [child]
    have := Nat.mul_le_mul_left c.stride hb
    omega
  · simp only [child,List.length_cons,Nat.pow_succ,h.width]
  · exact stepPath
  · simp only [child,List.length_cons,run,v]
  · change factor _ * slope c.word = _
    rw [h.scale]; rfl
  · change cost _ + ticks c.word = _
    rw [h.elapsed]; rfl
  · intro n hn i hi
    obtain ⟨k,eq⟩ := (child_has _ _ _).mp hn
    have par : c.Has n := ⟨_,eq⟩
    have last := h.continues l par
    by_cases earlier : i < c.time
    · exact h.before _ par _ earlier
    by_cases same : i = c.time
    · exact same.symm ▸ last
    have bit : odd (c.height+c.gain*b) = true := by
      simp only [child,cost] at hi
      split at hi <;> omega
    have path := (h.affine (b+2*k)).1
    have tr : trace n (c.word.length+1) = (c.child b).word := by
      have e : trace n (c.child b).word.length =
          trace (c.child b).base (c.child b).word.length := by
        apply (trace_iff ..).mpr
        obtain ⟨j,rfl⟩ := hn
        simp only [child,List.length_cons,Nat.pow_succ,← h.width,Nat.add_mul_mod_self_left]
      exact e.trans stepPath
    have oddLast : odd (orbit n c.time) = true := by
      rw [← h.elapsed,← (show trace n c.word.length = c.word by rw [eq,path]),ordinary]
      rw [trace] at tr
      exact (List.cons.inj tr).1.trans bit
    have ix : i = c.time+1 := by
      simp only [child,cost] at hi
      split at hi <;> omega
    rw [ix,orbit,step]
    simp only [odd,decide_eq_true_eq] at oddLast
    split <;> omega

private theorem children (c : Cell) (n : Nat) :
    c.Has n ↔ (c.child 0).Has n ∨ (c.child 1).Has n := by
  rw [child_has,child_has]
  constructor
  · rintro ⟨k,rfl⟩
    by_cases h : k%2=0
    · exact .inl ⟨k/2, by rw [show 0+2*(k/2) = k by omega]⟩
    · exact .inr ⟨k/2, by rw [show 1+2*(k/2) = k by omega]⟩
  · rintro (⟨k,h⟩|⟨k,h⟩) <;> exact ⟨_,h⟩

private theorem disjoint (h : Real c) {n : Nat}
    (a : (c.child 0).Has n) (b : (c.child 1).Has n) : False := by
  obtain ⟨i,hi⟩ := (child_has ..).mp a
  obtain ⟨j,hj⟩ := (child_has ..).mp b
  have pos : 0 < c.stride := h.width.symm ▸ Nat.pow_pos (by decide)
  have := Nat.mul_left_cancel pos (Nat.add_left_cancel (hi.symm.trans hj))
  omega

/-- Each child is checked on its entire progression. A mixed comparison
    cannot be published as either a descent or a surviving branch. -/
def scan : Nat → Cell → Option (List Cell)
  | 0, c => if c.live || c.done then some [c] else none
  | d+1, c =>
    if c.done then some [c]
    else if c.live then do
      let left ← scan d (c.child 0)
      let right ← scan d (c.child 1)
      return left ++ right
    else none

def pending (xs : List Cell) := (xs.filter live).map base

/-- Distinct leaves partition the query. A live leaf represents one
    residue at the horizon, even if a closed leaf represents many. -/
structure Partition (c : Cell) (d : Nat) (xs : List Cell) : Prop where
  cover : ∀ n, c.Has n ↔ ∃ z ∈ xs, z.Has n
  apart : xs.Pairwise (fun a b => ∀ n, a.Has n → b.Has n → False)
  correct : ∀ z ∈ xs, z.Real ∧ z.word.length ≤ c.word.length + d ∧
    (z.done ∨ (z.live ∧ z.word.length = c.word.length + d))
  limit : (pending xs).length ≤ 2^d

private theorem finish (h : Real c) {d : Nat}
    (ok : c.done ∨ (c.live ∧ d = 0)) : Partition c d [c] := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨h,by omega,ok.imp_right fun ⟨a,b⟩ => ⟨a,by omega⟩⟩
  · have := Nat.pow_pos (a := 2) (n := d) (by decide)
    simp only [pending,List.filter_cons,List.filter_nil,List.length_map]
    split <;> simp <;> omega

theorem Real.scan_correct (h : Real c) {d : Nat} {xs : List Cell}
    (ok : scan d c = some xs) : Partition c d xs := by
  induction d generalizing c xs with
  | zero =>
    rw [scan] at ok
    split at ok
    · rename_i e
      obtain rfl := Option.some.inj ok
      exact finish h ((Bool.or_eq_true _ _).mp e |>.symm.imp_right fun a => ⟨a,rfl⟩)
    · contradiction
  | succ d ih =>
    rw [scan] at ok
    split at ok
    · rename_i e
      obtain rfl := Option.some.inj ok
      exact finish h (.inl e)
    split at ok
    · rename_i l
      cases el : scan d (c.child 0) with
      | none => simp [el] at ok
      | some left =>
        cases er : scan d (c.child 1) with
        | none => simp [el,er] at ok
        | some right =>
          simp [el,er] at ok
          subst xs
          have a := ih (h.next l 0 (by decide)) el
          have b := ih (h.next l 1 (by decide)) er
          refine ⟨?_,?_,?_,?_⟩
          · intro n
            rw [children,a.cover,b.cover]
            simp only [List.mem_append]
            grind
          · refine List.pairwise_append.mpr ⟨a.apart,b.apart,?_⟩
            intro x hx y hy n nx ny
            exact disjoint h ((a.cover n).mpr ⟨x,hx,nx⟩) ((b.cover n).mpr ⟨y,hy,ny⟩)
          · intro z hz
            rcases List.mem_append.mp hz with hl|hr
            · simpa only [child,List.length_cons,Nat.succ_add,Nat.add_succ] using a.correct z hl
            · simpa only [child,List.length_cons,Nat.succ_add,Nat.add_succ] using b.correct z hr
          · have le := Nat.add_le_add a.limit b.limit
            simpa only [pending,List.filter_append,List.map_append,List.length_append,
              Nat.pow_succ,Nat.mul_two] using le
    · contradiction

private theorem monotone (n : Nat) {i j : Nat} (h : i ≤ j) :
    ticks (trace n i) ≤ ticks (trace n j) := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [trace]
    exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- A pending leaf means no ordinary step through the accelerated horizon
    has descended. No claim is made about steps after that. -/
theorem Partition.frontier {d : Nat} {xs : List Cell} (s : Partition c d xs)
    {n : Nat} (hn : c.Has n) (pos : 2 ≤ n) :
    (∃ z ∈ xs, z.live ∧ z.Has n) ↔
      ¬ Drops n (ticks (trace n (c.word.length+d))) := by
  constructor
  · rintro ⟨z,hz,l,belongs⟩
    obtain ⟨r,_,endCase⟩ := s.correct z hz
    have e : z.word.length = c.word.length + d := by
      rcases endCase with f|a
      · have := r.continues l belongs
        have := (r.first f belongs).2.2
        omega
      exact a.2
    rw [← e,(r.address n pos).mp belongs,r.elapsed]
    rintro ⟨i,hi,_,lt⟩
    rcases Nat.eq_or_lt_of_le hi with eq|lt'
    · rw [eq] at lt; exact Nat.not_lt_of_ge (r.continues l belongs) lt
    exact Nat.not_lt_of_ge (r.before n belongs i lt') lt
  · intro no
    obtain ⟨z,hz,belongs⟩ := (s.cover n).mp hn
    obtain ⟨r,le,f|l⟩ := s.correct z hz
    · have h := monotone n le
      rw [(r.address n pos).mp belongs,r.elapsed] at h
      exact False.elim (no ⟨_,h,(r.first f belongs).2⟩)
    exact ⟨z,hz,l.1,belongs⟩

theorem Partition.distinct {d : Nat} {xs : List Cell} (s : Partition c d xs) :
    (pending xs).Nodup := by
  apply List.pairwise_map.mpr
  apply (s.apart.sublist List.filter_sublist).imp
  intro a b h eq
  exact h a.base ⟨0,by simp⟩ ⟨0,by simp [eq]⟩

theorem Partition.representatives {d : Nat} {xs : List Cell} (s : Partition c d xs)
    (n : Nat) : n ∈ pending xs ↔
      c.Has n ∧ n < 2+2^(c.word.length+d) ∧
        ¬ Drops n (ticks (trace n (c.word.length+d))) := by
  have lengthEq (z : Cell) (hz : z ∈ xs) (l : z.live) :
      z.stride = 2^(c.word.length+d) := by
    obtain ⟨r,_,f|a⟩ := s.correct z hz
    · have := of_decide_eq_true l
      have := of_decide_eq_true f
      omega
    rw [r.width,a.2]
  constructor
  · rintro mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hz,l⟩ := List.mem_filter.mp hz
    have r := (s.correct z hz).1
    have own : z.Has z.base := ⟨0,by simp⟩
    have start := (s.cover z.base).mpr ⟨z,hz,own⟩
    have lo := r.least
    rw [lengthEq z hz l] at lo
    exact ⟨start,lo,(s.frontier start r.base).mp ⟨z,hz,l,own⟩⟩
  · rintro ⟨hn,lt,no⟩
    obtain ⟨z,hz,belongs⟩ := (s.cover n).mp hn
    have pos := (s.correct z hz).1.base
    obtain ⟨k,hk⟩ := belongs
    have npos : 2 ≤ n := by omega
    obtain ⟨a,ha,l,j,hj⟩ := (s.frontier hn npos).mpr no
    have aPos := (s.correct a ha).1.base
    rw [← lengthEq a ha l] at lt
    have eq : a.base = n := by
      cases j with
      | zero => simpa using hj.symm
      | succ j => rw [Nat.mul_succ] at hj; omega
    exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,l⟩,eq⟩

/-- Descend only through parents still unresolved at their own horizon. -/
def seek : Nat → Nat → Cell → Option Cell
  | 0, _, c => if c.live then some c else none
  | d+1, offset, c =>
    if c.live then seek d (offset/2) (c.child (offset%2)) else none

private theorem seeking (h : Real c) {d offset : Nat} {z : Cell}
    (ok : seek d offset c = some z) :
    z.Real ∧ z.live ∧ z.word.length = c.word.length + d := by
  induction d generalizing c offset with
  | zero =>
    rw [seek] at ok
    split at ok
    · rename_i l
      obtain rfl := Option.some.inj ok
      exact ⟨h,l,rfl⟩
    contradiction
  | succ d ih =>
    rw [seek] at ok
    split at ok
    · rename_i l
      obtain ⟨a,b,e⟩ := ih (h.next l (offset%2) (by omega)) ok
      exact ⟨a,b,by simp only [child,List.length_cons] at e; omega⟩
    contradiction

def query (b a : Nat) : Meaning Nat (Nat → Prop) :=
  ⟨none, fun n => 2 ≤ n ∧ n % 2^b = a % 2^b, .all⟩

def compiled (c : Cell) : Meaning Nat (Nat → Prop) := ⟨none,c.Has,.all⟩

theorem Real.faithful (h : Real c) :
    Faithful (query c.word.length c.base) (compiled c) (compiled c).problem := by
  refine ⟨rfl,?_,rfl,rfl⟩
  funext n
  apply propext
  change (2 ≤ n ∧ n % 2^c.word.length = c.base % 2^c.word.length) ↔ c.Has n
  rw [← trace_iff,h.path]
  constructor
  · exact fun ⟨p,e⟩ => (h.address n p).mpr e
  · intro h'
    have h0 := h.base
    obtain ⟨k,rfl⟩ := h'
    exact ⟨by omega,(h.affine k).1⟩

def output (xs : List Cell) (n : Nat) := ∃ z ∈ xs, z.Has n

/-- The reported partition must solve the independently stated congruence
    problem and preserve exact first-descent and survivor information. -/
structure Report (bits start depth total left : Nat) (c : Cell) (xs : List Cell) : Prop where
  prefixReal : c.Real
  unresolved : c.live
  address : c.base = start ∧ c.word.length = bits
  count : total = 2^depth ∧ left = (pending xs).length
  certified : Released (query bits start) (compiled c) (compiled c).problem (output xs)
  coverage : Coverage (query bits start).feasible (some start)
  partition : Partition c depth xs

theorem report {bits start depth total left : Nat} {xs : List Cell}
    (rootEq : seek bits (start-2) root = some c)
    (startEq : c.base = start) (tree : scan depth c = some xs)
    (size : 2^depth = total) (openEq : (pending xs).length = left) :
    Report bits start depth total left c xs := by
  obtain ⟨h,l,len⟩ := seeking root_real rootEq
  have b : c.word.length = bits := len.trans (Nat.zero_add _)
  have part := h.scan_correct tree
  subst start
  subst bits
  exact ⟨h,l,⟨rfl,rfl⟩,⟨size.symm,openEq.symm⟩,
    ⟨h.faithful, trivial, fun n => (part.cover n).symm⟩,⟨h.base,rfl⟩,part⟩

/-- Replacing the complete question about this progression with just the
    remaining problems is lossless for eventual descent. -/
theorem Partition.reduce {d : Nat} {xs : List Cell} (s : Partition c d xs) :
    (∀ n, c.Has n → ∃ t, Drops n t) ↔
      ∀ z ∈ xs, z.live → ∀ n, z.Has n → ∃ t, Drops n t := by
  constructor
  · intro all z hz _ n hn
    exact all n ((s.cover n).mpr ⟨z,hz,hn⟩)
  · intro todo n hn
    obtain ⟨z,hz,inside⟩ := (s.cover n).mp hn
    obtain ⟨real,_,hit|openCase⟩ := s.correct z hz
    · exact ⟨z.time,z.time,Nat.le_refl _,(real.first hit inside).2⟩
    exact todo z hz openCase.1 n inside

/-- Count the actual distinct representatives of the requested class
    in the canonical block, including those covered by early exits. -/
theorem Real.population (h : Real c) (d : Nat) :
    ∃ ys : List Nat, ys.Nodup ∧ ys.length = 2^d ∧
      ∀ n, n ∈ ys ↔ c.Has n ∧ n < 2+2^(c.word.length+d) := by
  have pos : 0 < c.stride := by rw [h.width]; exact Nat.pow_pos (by decide)
  refine ⟨(List.range (2^d)).map (fun i => c.base + c.stride*i),?_,by simp,?_⟩
  · apply List.pairwise_map.mpr
    exact List.nodup_range.imp fun ne eq => ne (Nat.mul_left_cancel pos (Nat.add_left_cancel eq))
  intro n
  rw [Nat.pow_add,← h.width]
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have mul := Nat.mul_le_mul_left c.stride hi
    rw [Nat.mul_succ] at mul
    have := h.least
    exact ⟨⟨i,rfl⟩,by omega⟩
  · rintro ⟨⟨i,rfl⟩,lt⟩
    refine ⟨i,?_,rfl⟩
    apply Nat.lt_of_mul_lt_mul_left (a := c.stride)
    have := h.base
    omega

end Cell

/-- A request for p places asks for a bit depth and ordinary time bound
    that work in *every* block. The computed mask also supplies a specific
    finite cover for the exceptions. -/
def boundProblem (p : Nat) : Problem (Nat × Nat) :=
  ⟨0 < p, fun answer => BlockBound answer.1 answer.2 (10^p)⟩

theorem guarantee (p bits time : Nat) (hp : 0 < p)
    (b : 82*p = bits) (t : 164*p = time) :
    Certified (boundProblem p) (bits,time) ∧
    (remaining (41*p)).length * 10^p ≤ 2^bits ∧
    (∀ n, 1 < n → n % 2^bits ∉ remaining (41*p) → Drops n time) := by
  subst bits
  subst time
  refine ⟨⟨hp, block p hp⟩,decimal p,?_⟩
  intro n hn outside
  exact Classical.byContradiction fun h => outside (mask p n hn h hp)

/-- What the aggregate bound leaves to prove. This equivalence does not
    discharge the residual statement. -/
theorem residual (p : Nat) (hp : 0 < p) :
    (∀ n, 0 < n → ∃ t, orbit n t = 1) ↔
    (∀ n, 1 < n → heavy (41*p) n → ∃ t, Drops n t) := by
  rw [descent_iff]
  constructor
  · exact fun h n hn _ => h n hn
  · intro h n hn
    cases e : heavy (41*p) n with
    | true => exact h n hn e
    | false =>
      refine ⟨164*p, (guarantee p _ _ hp rfl rfl).2.2 n hn ?_⟩
      intro mem
      have h' := (List.mem_filter.mp mem).2
      have eq := (lift (n % 2^(82*p)) (82*p) (n / 2^(82*p))).1
      simp only [Nat.mod_add_div] at eq
      unfold heavy at h' e
      rw [show 2*(41*p) = 82*p by omega,← eq] at h'
      rw [show 2*(41*p) = 82*p by omega] at e
      simp [e] at h'

end Problema.Collatz
