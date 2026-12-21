import Problema.Prefix

namespace Problema.Packed
open Profile Prefix

/-- Interpret a distribution of heights as a polynomial at radix r. -/
def encode (r : Nat) : List Nat → Nat
  | [] => 0
  | a::xs => a + r * encode r xs

private theorem update (r i : Nat) (xs : List Nat) :
    encode r (bump i xs) = r^i + encode r xs := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [bump,encode] <;> omega
  | succ i ih =>
    cases xs with
    | nil =>
      simp only [bump,encode,Nat.zero_add]
      rw [ih,encode,Nat.add_zero,Nat.pow_succ,Nat.mul_comm,Nat.add_zero]
    | cons x xs =>
      simp only [bump,encode,ih,Nat.pow_succ,Nat.mul_add]
      rw [Nat.mul_comm r (r^i)];omega

def mass (f : Nat → Nat) (xs : List Nat) := (xs.map f).sum

def weight (d r h : Nat) := r^(h - cut d)

theorem initial (d r : Nat) (xs : List Nat) :
    encode r (bins d xs) = mass (weight d r) (xs.map (fun n => height n d)) := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    simp only [bins,update,scan_height,ih,mass,List.map_cons,List.sum_cons,weight]

def Valid (d : Nat) (xs : List Nat) := ∀ h ∈ xs, cut d ≤ h

def children (d h : Nat) : List Nat :=
  if cut (d+1) ≤ h then [h,h+1] else [h+1]

def expand (d : Nat) (xs : List Nat) := xs.flatMap (children d)

private theorem next (d : Nat) (xs : List Nat) (ok : Valid d xs) :
    Valid (d+1) (expand d xs) ∧ (expand d xs).length ≤ xs.length*2 := by
  constructor
  · intro y hy
    obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp hy
    have := ok x hx
    have := (cut_step d).2
    unfold children at m
    split at m <;> simp at m <;> omega
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons h xs ih =>
    have := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    simp only [expand,List.flatMap_cons,List.length_append,List.length_cons] at *
    unfold children at *
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

private theorem recurrence (d k : Nat) (xs : List Nat) (ok : Valid d xs) :
    mass (fun h => ways live d h (k+1)) xs =
      mass (fun h => ways live (d+1) h k) (expand d xs) := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    have a := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    have v := ok h (by simp)
    have b : cut (d+1) ≤ h+1 := by have := cut_step d;omega
    simp only [mass,expand,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append] at a ⊢
    rw [a,ways]
    simp only [children,live,decide_eq_true_eq,b,ite_true]
    split <;> simp

private def carry (d h : Nat) := if h = cut d then 1 else 0
private def high (d r h : Nat) := if h = cut d then 0 else weight (d+1) r h

private theorem carry_le (d : Nat) (xs : List Nat) : mass (carry d) xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons h xs ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at *
    unfold carry at *
    split <;> omega

-- Advancing the cutoff removes exactly the low digit of the unshifted copy.
private theorem rising (d r : Nat) (xs : List Nat) (ok : Valid d xs)
    (inc : cut (d+1) = cut d + 1) :
    mass (weight d r) xs = mass (carry d) xs + r * mass (high d r) xs ∧
    mass (weight (d+1) r) (expand d xs) = mass (weight d r) xs + mass (high d r) xs := by
  induction xs with
  | nil => simp [mass,expand]
  | cons h xs ih =>
    obtain ⟨a,b⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    have v := ok h (by simp)
    have same : weight (d+1) r (h+1) = weight d r h := by simp [weight,inc]
    simp only [mass,expand,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
      List.sum_append] at a b ⊢
    rw [b,Nat.mul_add]
    by_cases e : h = cut d
    · have low : ¬ cut (d+1) ≤ h := by omega
      have wh : weight d r h = 1 := by simp [weight,e]
      simp only [children,ite_eq_right low,List.map_cons,List.sum_cons,List.map_nil,
        List.sum_nil,same,wh,carry,high,ite_eq_left e,Nat.mul_zero]
      constructor <;> omega
    · have large : cut (d+1) ≤ h := by omega
      have wh : weight d r h = r * weight (d+1) r h := by
        unfold weight
        rw [show h - cut d = h - cut (d+1) + 1 by omega,Nat.pow_succ,Nat.mul_comm]
      simp only [children,ite_eq_left large,List.map_cons,List.sum_cons,List.map_nil,
        List.sum_nil,same,carry,high,ite_eq_right e]
      constructor <;> omega

private theorem flat (d r : Nat) (xs : List Nat) (ok : Valid d xs)
    (eq : cut (d+1) = cut d) :
    mass (weight (d+1) r) (expand d xs) =
      mass (weight d r) xs + r * mass (weight d r) xs := by
  induction xs with
  | nil => simp [mass,expand]
  | cons h xs ih =>
    have a := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    have v := ok h (by simp)
    have large : cut (d+1) ≤ h := by omega
    have plus : weight (d+1) r (h+1) = r * weight d r h := by
      unfold weight
      rw [show h+1-cut (d+1)=h-cut d+1 by omega,Nat.pow_succ,Nat.mul_comm]
    have same : weight (d+1) r h = weight d r h := by simp [weight,eq]
    simp only [mass,expand,List.flatMap_cons,List.map_append,List.sum_append] at a ⊢
    rw [a]
    simp only [children,ite_eq_left large,List.map_cons,List.sum_cons,List.map_nil,
      List.sum_nil,plus,same,Nat.mul_add]
    omega

def step (r d x : Nat) :=
  if cut d < cut (d+1) then x + x/r else x + x*r

def iterate (r d x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => step r (d+k) (iterate r d x k)

private theorem update_mass (d r : Nat) (xs : List Nat) (ok : Valid d xs)
    (bound : xs.length < r) :
    step r d (mass (weight d r) xs) = mass (weight (d+1) r) (expand d xs) := by
  have := cut_step d
  unfold step
  split
  · obtain ⟨a,b⟩ := rising d r xs ok (by omega)
    rw [b,a,Nat.add_mul_div_left _ _ (by omega : 0 < r),
      Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (carry_le d xs) bound),Nat.zero_add]
  rw [flat d r xs ok (by omega),Nat.mul_comm]

private theorem at_one (d r : Nat) (xs : List Nat) (bound : xs.length < r-1) :
    mass (weight d r) xs % (r-1) = xs.length := by
  have hr : r % (r-1) = 1 ∨ xs = [] := by
    cases xs with
    | nil => exact .inr rfl
    | cons h xs =>
      simp only [List.length_cons] at bound
      left
      conv => lhs;lhs;rw [show r = 1+(r-1) by omega]
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rcases hr with hr|rfl
  · induction xs with
    | nil => simp [mass]
    | cons h xs ih =>
      rw [List.length_cons] at bound ⊢
      have a := ih (by omega)
      have b : weight d r h % (r-1) = 1 := by
        unfold weight
        rw [Nat.pow_mod,hr,Nat.one_pow,Nat.mod_eq_of_lt (by omega)]
      change (weight d r h + mass (weight d r) xs) % (r-1) = _
      rw [Nat.add_mod,b,a,Nat.add_comm,Nat.mod_eq_of_lt bound]
  simp [mass]

private theorem slide (r d x k : Nat) :
    iterate r d x (k+1) = iterate r (d+1) (step r d x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate,ih,show d+k.succ=d+1+k by omega]
    rfl

theorem packed (r d k : Nat) (xs : List Nat) (ok : Valid d xs)
    (bound : xs.length*2^k < r-1) :
    iterate r d (mass (weight d r) xs) k % (r-1) = mass (fun h => ways live d h k) xs := by
  induction k generalizing d xs with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at bound
    rw [iterate,at_one _ _ _ bound]
    clear bound ok
    induction xs with
    | nil => rfl
    | cons h xs ih => simp only [mass,List.map_cons,List.sum_cons,ways,List.length_cons] at *;omega
  | succ k ih =>
    obtain ⟨a,b⟩ := next d xs ok
    have hr : xs.length < r := by
      have := Nat.mul_le_mul_left xs.length (Nat.two_pow_pos (k+1))
      omega
    rw [slide,update_mass _ _ _ ok hr,recurrence d k xs ok]
    apply ih _ _ a
    rw [Nat.pow_succ,Nat.mul_comm (2^k),← Nat.mul_assoc] at bound
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ b) bound

def count (r d k : Nat) (counts : List Nat) :=
  iterate r d (encode r counts) k % (r-1)

theorem correct {d : Nat} {xs counts : List Nat} (h : bins d xs = counts)
    (valid : aligned d xs) (r k : Nat) (bound : xs.length*2^k < r-1) :
    total xs d k = count r d k counts := by
  have ok : Valid d (xs.map (fun n => height n d)) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    rw [← scan_height]
    exact of_decide_eq_true (List.all_eq_true.mp valid n hn)
  rw [count,← h,initial,packed _ _ _ _ ok (by simpa using bound)]
  simp [total,mass,Function.comp_def]

end Problema.Packed
