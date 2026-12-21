import Problema.Links

namespace Problema.Links

/- An optional, more expensive lower bound. Independently rule out
   *all* smaller uniform-parity affine witnesses at a fixed endpoint. -/
def below (x y : Line) := decide
  (0 < y.base ∧ y.base < x.base ∧ y.stride ≤ x.stride)

def absent (f : Map) (x : Line) : Nat → Line → Bool
  | 0, y => !below x y
  | j+1, y =>
    !below x y &&
    absent f x j ⟨2*y.base,2*y.stride⟩ &&
    (if (2*y.base - f.add)%f.mul = 0 ∧ y.stride%f.mul = 0 then
      absent f x j ⟨(2*y.base-f.add)/f.mul,2*(y.stride/f.mul)⟩
     else true)

variable {f : Map} {x y : Line}

private theorem backstep (a : f.mul%2 = 1) (c : f.add%2 = 1)
    (even : 2 ∣ y.stride) (i : Nat)
    (h : absent f x (i+1) (y.advance f)) : absent f x i y := by
  obtain ⟨b,w⟩ := y
  change 2 ∣ w at even
  obtain ⟨k,rfl⟩ := even
  simp only [absent,Bool.and_eq_true,Line.advance,Map.step,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  by_cases e : b%2 = 0
  · have u := h.1.2
    simpa only [ite_eq_left e,Nat.one_mul,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e)] using u
  have pos : 0 < f.mul := by omega
  have e' : 2*((f.mul*b+f.add)/2) = f.mul*b+f.add := by
    apply Nat.mul_div_cancel'
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod,a,c,show b%2 = 1 by omega]
  have u := h.2
  simp only [ite_eq_right e,e',Nat.add_sub_cancel,Nat.mul_mod_right,Nat.mul_div_cancel_left _ pos,
    and_self,ite_true] at u
  exact u

private theorem retreat (a : f.mul%2 = 1) (c : f.add%2 = 1)
    {j : Nat} (div : 2^j ∣ y.stride) (i : Nat)
    (h : absent f x (j+i) (travel f j y)) : absent f x i y := by
  induction j generalizing i y with
  | zero => simpa [travel] using h
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at div
    obtain ⟨k,e⟩ := div
    rw [Nat.mul_assoc] at e
    apply backstep a c ⟨_,e⟩
    rw [travel,Nat.succ_add,← Nat.add_succ] at h
    apply ih _ _ h
    simp only [Line.advance,e,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _

def Alternative (f : Map) (steps : Nat) (x : Line) (a : Link) :=
  a.source = x ∧ a.steps = steps ∧ 0 < a.smaller.stride ∧ a.check f

theorem excluded {d j : Nat} (a : f.mul%2 = 1) (c : f.add%2 = 1)
    (bound : x.stride < 2^(j+1)) (h : absent f x j (travel f d x)) :
    Coverage (Alternative f d x) none := by
  rintro ⟨⟨u,i,v,k⟩,rfl,rfl,vp,ok⟩
  have info := of_decide_eq_true ok
  change 0 < v.base ∧ v.base < u.base ∧ v.stride ≤ u.stride ∧
    2^i ∣ u.stride ∧ 2^k ∣ v.stride ∧ travel f i u = travel f k v at info
  obtain ⟨pos,lt,le,_,div,eq⟩ := info
  change 0 < v.stride at vp
  change u.stride < 2^(j+1) at bound
  have kl : k ≤ j := by
    apply Nat.le_of_not_gt
    intro gt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) gt
    have := Nat.le_of_dvd vp div
    omega
  rw [eq,show j = k+(j-k) by omega] at h
  have nope := retreat a c div _ h
  have ok' : below u v := decide_eq_true ⟨pos,lt,le⟩
  generalize j-k = r at nope
  cases r <;> simp [absent,ok'] at nope

private theorem travel_add (i j : Nat) (x : Line) :
    travel f (i+j) x = travel f j (travel f i x) := by
  induction i generalizing x with
  | zero => simp [travel]
  | succ i ih => rw [Nat.succ_add,travel,travel,ih]

private theorem width (a : f.mul%2 = 1) {i : Nat}
    (div : 2^i ∣ x.stride) (j : Nat) :
    2^j ∣ (travel f i x).stride ↔ 2^(i+j) ∣ x.stride := by
  induction i generalizing x with
  | zero => simp [travel]
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at div
    obtain ⟨k,e⟩ := div
    rw [Nat.mul_assoc] at e
    have mul : (x.advance f).stride =
        (if x.base%2 = 0 then 1 else f.mul)*(2^i*k) := by
      simp only [Line.advance,e,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have step : 2^i ∣ (x.advance f).stride := by
      rw [mul]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
    have cop : Nat.Coprime 2 (if x.base%2 = 0 then 1 else f.mul) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      split
      · simp
      rw [Nat.gcd_rec,a];simp
    rw [travel,ih step,Nat.succ_add,Nat.pow_succ,Nat.mul_comm _ 2,e,
      Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),mul]
    exact ⟨(cop.pow_left _).dvd_of_dvd_mul_left,fun h => Nat.dvd_mul_left_of_dvd h _⟩

/-- Extending both paths to the last uniform-parity step loses no
    candidate. At the endpoint the same power of two divides both gains. -/
theorem no_link {d j : Nat} (a : f.mul%2 = 1) (c : f.add%2 = 1)
    (div : 2^d ∣ x.stride) (last : ¬ 2^(d+1) ∣ x.stride)
    (bound : x.stride < 2^(j+1)) (h : absent f x j (travel f d x)) :
    Coverage (fun z : Link => z.source = x ∧ 0 < z.smaller.stride ∧ z.check f) none := by
  rintro ⟨⟨u,i,v,k⟩,rfl,vp,ok⟩
  change 0 < v.stride at vp
  have info := of_decide_eq_true ok
  change 0 < v.base ∧ v.base < u.base ∧ v.stride ≤ u.stride ∧
    2^i ∣ u.stride ∧ 2^k ∣ v.stride ∧ travel f i u = travel f k v at info
  obtain ⟨pos,lt,le,left,right,eq⟩ := info
  change ¬ 2^(d+1) ∣ u.stride at last
  have le' : i ≤ d := by
    by_cases small : i ≤ d
    · exact small
    exact False.elim (last (Nat.dvd_trans (Nat.pow_dvd_pow _ (show d+1 ≤ i by omega)) left))
  have more := (width a left (d-i)).mpr (by rw [show i+(d-i) = d by omega];exact div)
  rw [eq] at more
  have wide := (width a right (d-i)).mp more
  have final : travel f d u = travel f (k+(d-i)) v := by
    rw [← show i+(d-i) = d by omega,travel_add,eq,travel_add k]
    simp only [show i+(d-i) = d by omega]
  exact excluded a c bound h ⟨⟨u,d,v,k+(d-i)⟩,rfl,rfl,vp,
    decide_eq_true ⟨pos,lt,le,div,wide,final⟩⟩

theorem irreducible {d j : Nat} {s : Nat} {xs : List Nat}
    (a : f.mul%2 = 1) (c : f.add%2 = 1)
    (div : 2^d ∣ s) (last : ¬ 2^(d+1) ∣ s) (bound : s < 2^(j+1))
    (ok : xs.all (fun n => absent f ⟨n,s⟩ j (travel f d ⟨n,s⟩))) :
    ∀ n ∈ xs, Coverage (fun z : Link =>
      z.source = ⟨n,s⟩ ∧ 0 < z.smaller.stride ∧ z.check f) none :=
  fun n mem => no_link a c div last bound (List.all_eq_true.mp ok n mem)

end Problema.Links
