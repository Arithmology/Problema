import Problema.Links
import Problema.Ranking

namespace Problema.Block
open Links

/-- A word is in execution order. Its affine form is valid only on its guard. -/
def matchesWord (f : Map) (x : Nat) : List Bool → Bool
  | [] => true
  | o :: w => (o == decide (x%2 = 1)) && matchesWord f (f.step x) w

structure Form where
  a : Nat
  b : Nat
  d : Nat
  deriving DecidableEq

def form (f : Map) : List Bool → Form
  | [] => ⟨1,0,1⟩
  | o :: w =>
    let g := form f w
    ⟨g.a * (if o then f.mul else 1), g.a * (if o then f.add else 0) + g.b*2, g.d*2⟩

def Proper (f : Map) := f.mul%2 = 1 ∧ f.add%2 = 1
instance (f : Map) : Decidable (Proper f) := by unfold Proper; infer_instance

variable {f : Map} {w : List Bool} {x : Nat}

theorem shape (p : Proper f) (w : List Bool) :
    (form f w).a % 2 = 1 ∧ (form f w).d = 2^w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons o w ih =>
    cases o <;> simp [form,Nat.mul_mod,p.1,ih.1,ih.2,Nat.pow_succ]

private theorem shift (f : Map) (x i : Nat) :
    f.walk (f.step x) i = f.walk x (i+1) := by
  induction i with
  | zero => rfl
  | succ i h => exact congrArg f.step h

theorem affine (p : Proper f) (h : matchesWord f x w) :
    (form f w).d * f.walk x w.length = (form f w).a*x + (form f w).b := by
  induction w generalizing x with
  | nil => simp [form,Map.walk]
  | cons o w ih =>
    simp only [matchesWord,Bool.and_eq_true,beq_iff_eq] at h
    have e : 2*f.step x = (if o then f.mul else 1)*x + (if o then f.add else 0) := by
      have u := h.1
      unfold Map.step
      cases o <;> simp at u ⊢
      · rw [ite_eq_left (by omega)];omega
      rw [u,ite_eq_right (by decide)]
      have z : (f.mul*x)%2 = 1 := by rw [Nat.mul_mod,p.1,u]
      have := p.2
      omega
    specialize ih h.2
    simp only [form,List.length_cons,← shift]
    rw [Nat.mul_right_comm,ih,Nat.add_mul,Nat.mul_assoc (form f w).a,
      Nat.mul_comm (f.step x) 2,e,Nat.mul_add,Nat.mul_assoc]
    omega

/-- k full copies of the same block, always starting from the same x. -/
def copies (f : Map) (w : List Bool) (x : Nat) : Nat → Prop
  | 0 => True
  | k+1 => matchesWord f x w ∧ copies f w (f.walk x w.length) k

def defect (g : Form) (x : Nat) := (g.a*x+g.b-g.d*x) + (g.d*x-(g.a*x+g.b))

private theorem scale (p : Proper f) (h : matchesWord f x w) :
    (form f w).d * defect (form f w) (f.walk x w.length) =
      (form f w).a * defect (form f w) x := by
  let g := form f w
  let y := f.walk x w.length
  have e : g.d*y = g.a*x+g.b := affine p h
  have u : g.d*(g.a*y+g.b) = g.a*(g.a*x+g.b) + g.d*g.b := by
    rw [Nat.mul_add,Nat.mul_left_comm,e]
  have v : g.d*(g.d*y) = g.a*(g.d*x)+g.d*g.b := by
    rw [e,Nat.mul_add,Nat.mul_left_comm]
  change g.d * defect g y = g.a * defect g x
  simp only [defect,Nat.mul_add _ (_-_) _,Nat.mul_sub,u,v]
  omega

private theorem add (f : Map) (x i j : Nat) :
    f.walk x (i+j)=f.walk (f.walk x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f.step ih

/-- A closed form for the residual after arbitrarily many guarded iterations. -/
theorem accelerate (p : Proper f) {k : Nat} (h : copies f w x k) :
    (form f w).d^k * defect (form f w) (f.walk x (k*w.length)) =
      (form f w).a^k * defect (form f w) x := by
  induction k generalizing x with
  | zero => simp [Map.walk]
  | succ k ih =>
    obtain ⟨m,r⟩ := h
    rw [Nat.succ_mul,Nat.add_comm (k*w.length),add,Nat.pow_succ,Nat.mul_right_comm,
      Nat.mul_comm _ (form f w).d,ih r,Nat.mul_left_comm,scale p m,
      Nat.pow_succ,Nat.mul_assoc]

/-- Number of factors of two in a nonzero residual. Zero denotes a
    separate fixed-point case and never participates in strict descent. -/
def rank (n : Nat) : Nat :=
  if n ≠ 0 ∧ n%2 = 0 then rank (n/2)+1 else 0
termination_by n
decreasing_by omega

private theorem odd_scale (a n : Nat) (u : a%2 = 1) : rank (a*n) = rank n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≠ 0 ∧ n%2 = 0
    · have v : a*n ≠ 0 ∧ (a*n)%2 = 0 := by
        exact ⟨Nat.mul_ne_zero (by omega) h.1,by rw [Nat.mul_mod,h.2];simp⟩
      have e : a*n/2 = a*(n/2) := by
        have b : 2*(n/2) = n := by omega
        have c : a*n = 2*(a*(n/2)) := by rw [Nat.mul_left_comm,b]
        omega
      rw [rank,ite_eq_left v,rank.eq_1 n,ite_eq_left h,e,ih _ (by omega)]
    have v : ¬ (a*n ≠ 0 ∧ (a*n)%2 = 0) := by
      rw [Nat.mul_mod,u,Nat.one_mul,Nat.mod_mod]
      intro t
      exact h ⟨fun z => t.1 (by rw [z,Nat.mul_zero]),t.2⟩
    rw [rank,ite_eq_right v,rank.eq_1 n,ite_eq_right h]

private theorem two_scale (d n : Nat) (u : n ≠ 0) : rank (2^d*n) = rank n + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm]
    have v := Nat.mul_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos d)) u
    rw [rank,ite_eq_left (by omega),show 2^d*n*2/2=2^d*n by omega,ih,Nat.add_assoc]

/-- An accepted block consumes exactly its length in rank. -/
theorem descent (p : Proper f) (h : matchesWord f x w) (u : defect (form f w) x ≠ 0) :
    defect (form f w) (f.walk x w.length) ≠ 0 ∧
    rank (defect (form f w) (f.walk x w.length)) + w.length =
      rank (defect (form f w) x) := by
  obtain ⟨a,d⟩ := shape p w
  have s := scale p h
  have v : defect (form f w) (f.walk x w.length) ≠ 0 := by
    intro z
    rw [z,Nat.mul_zero] at s
    exact Nat.mul_ne_zero (by omega) u s.symm
  have e := congrArg rank s
  rw [d,two_scale _ _ v,odd_scale _ _ a] at e
  exact ⟨v,e⟩

theorem bound (p : Proper f) {k : Nat} (h : copies f w x k) (u : defect (form f w) x ≠ 0) :
    k*w.length ≤ rank (defect (form f w) x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨m,r⟩ := h
    obtain ⟨v,e⟩ := descent p m u
    rw [Nat.succ_mul,← e]
    exact Nat.add_le_add_right (ih r v) _

theorem forever (p : Proper f) (nw : 0 < w.length) (x : Nat) :
    (∀ k, copies f w x k) ↔
      (form f w).a*x + (form f w).b = (form f w).d*x ∧ matchesWord f x w := by
  constructor
  · intro all
    refine ⟨?_,(all 1).1⟩
    apply Classical.byContradiction
    intro e
    have u : defect (form f w) x ≠ 0 := by unfold defect; omega
    have h := bound p (all (rank (defect (form f w) x) + 1)) u
    have := Nat.mul_le_mul_left (rank (defect (form f w) x) + 1) nw
    omega
  · rintro ⟨e,m⟩
    have eq := affine p m
    rw [e] at eq
    have z := (shape p w).2
    have a := Nat.eq_of_mul_eq_mul_left (by rw [z]; exact Nat.two_pow_pos _) eq
    intro k
    induction k with
    | zero => trivial
    | succ k ih => exact ⟨m,by rw [a];exact ih⟩


def relation (f : Map) (w : List Bool) (x y : Nat) :=
  matchesWord f x w ∧ y = f.walk x w.length

theorem ranked (p : Proper f) (nw : 0 < w.length) :
    Ranking.Strict (relation f w) (fun x => defect (form f w) x ≠ 0)
      (fun x => rank (defect (form f w) x)) := by
  rintro x y u ⟨m,rfl⟩
  obtain ⟨v,e⟩ := descent p m u
  exact ⟨v,by dsimp;omega⟩

theorem realized (p : Proper f) (nw : 0 < w.length) (x : Nat) :
    Ranking.Infinite (relation f w) x ↔ ∀ k, copies f w x k := by
  constructor
  · rintro ⟨path,rfl,h⟩
    suffices ∀ i k, copies f w (path i) k from this 0
    intro i k
    induction k generalizing i with
    | zero => trivial
    | succ k ih => exact ⟨(h i).1,by rw [← (h i).2];exact ih _⟩
  intro h
  obtain ⟨e,m⟩ := (forever p nw _).mp h
  have eq := affine p m
  rw [e] at eq
  have z := (shape p w).2
  exact ⟨fun _ => x,rfl,fun _ => ⟨m,
    (Nat.eq_of_mul_eq_mul_left (by rw [z]; exact Nat.two_pow_pos _) eq).symm⟩⟩


/-- After a verified return the finite stem and first lap cover all
    future visits, including the case of a zero-length stem. -/
theorem covers {a s d : Nat} (pos : 0 < d) (eq : f.walk a (s+d) = f.walk a s)
    (i : Nat) : ∃ j < s+d, f.walk a i = f.walk a j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < s+d
    · exact ⟨i,small,rfl⟩
    obtain ⟨j,l,h⟩ := ih (i-d) (by omega)
    refine ⟨j,l,?_⟩
    conv => lhs;rw [show i=s+d+(i-(s+d)) by omega,add,eq,← add]
    rw [show s+(i-(s+d))=i-d by omega,h]

theorem avoids {a s d : Nat} (pos : 0 < d) (eq : f.walk a (s+d) = f.walk a s)
    (miss : (List.range (s+d)).all (fun i => decide (f.walk a i ≠ 1))) :
    ∀ i, f.walk a i ≠ 1 := by
  intro i
  obtain ⟨j,l,e⟩ := covers pos eq i
  rw [e]
  exact of_decide_eq_true (List.all_eq_true.mp miss _ (List.mem_range.mpr l))


private theorem accepts (p : Proper f) (valid : (form f w).d ∣ (form f w).a*x+(form f w).b) :
    matchesWord f x w := by
  induction w generalizing x with
  | nil => rfl
  | cons o w ih =>
    let g := form f w
    let r := (if o then f.mul else 1)*x+(if o then f.add else 0)
    obtain ⟨y,e⟩ := valid
    have eq : g.a*r + g.b*2 = g.d*2*y := by
      unfold r g
      rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]
      exact e
    have u : g.a%2=1 := (shape p w).1
    have er : r%2=0 := by
      have t := congrArg (· % 2) eq
      rw [Nat.mul_right_comm g.d,Nat.add_mul_mod_self_right,Nat.mul_mod,u] at t
      simpa using t
    have parity : o = decide (x%2=1) := by
      cases o
      · simp at er ⊢
        simpa [r] using er
      unfold r at er
      change (f.mul*x+f.add)%2=0 at er
      rw [Nat.add_mod,Nat.mul_mod,p.1,p.2] at er
      simp;omega
    have step : r = f.step x*2 := by
      unfold r Map.step
      cases o <;> simp at parity er ⊢
      · rw [ite_eq_left (by omega)];omega
      rw [parity,ite_eq_right (by decide)]
      unfold r at er
      change (f.mul*x+f.add)%2=0 at er
      omega
    rw [matchesWord,Bool.and_eq_true,beq_iff_eq]
    refine ⟨parity,ih (x:=f.step x) ⟨y,?_⟩⟩
    rw [step,← Nat.mul_assoc,← Nat.add_mul,Nat.mul_right_comm g.d] at eq
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0<2) eq

private theorem enabled (p : Proper f) (ok : (form f w).d ∣ defect (form f w) x) :
    matchesWord f x w := by
  apply accepts p
  let g := form f w
  have t := Nat.dvd_mul_right g.d x
  by_cases e : g.d*x ≤ g.a*x+g.b
  · have eq : defect g x + g.d*x = g.a*x+g.b := by unfold defect;omega
    exact eq ▸ Nat.dvd_add ok t
  have eq : g.d*x - defect g x = g.a*x+g.b := by unfold defect;omega
  exact eq ▸ Nat.dvd_sub t ok

private theorem valuation (n d : Nat) (nz : n ≠ 0) (h : d ≤ rank n) : 2^d ∣ n := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [rank] at h
    split at h
    · obtain ⟨x,e⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨x,by rw [Nat.pow_succ,Nat.mul_right_comm];omega⟩
    omega

/-- Exact, including the zero residual. The rank is attained. -/
theorem capacity (p : Proper f) (x k : Nat) :
    copies f w x k ↔ defect (form f w) x = 0 ∨ k*w.length ≤ rank (defect (form f w) x) := by
  constructor
  · intro h
    by_cases z : defect (form f w) x = 0
    · exact .inl z
    exact .inr (bound p h z)
  intro h
  have dv : (form f w).d^k ∣ defect (form f w) x := by
    rw [(shape p w).2,← Nat.pow_mul,Nat.mul_comm]
    by_cases z : defect (form f w) x = 0
    · rw [z];simp
    exact valuation _ _ z (h.resolve_left z)
  clear h
  induction k generalizing x with
  | zero => trivial
  | succ k ih =>
    rw [Nat.pow_succ'] at dv
    have u := enabled p (Nat.dvd_trans (Nat.dvd_mul_right _ _) dv)
    refine ⟨u,ih _ ?_⟩
    apply Nat.dvd_of_mul_dvd_mul_left (show 0<(form f w).d from by
      rw [(shape p w).2];exact Nat.two_pow_pos _)
    rw [scale p u]
    exact Nat.dvd_mul_left_of_dvd dv _


/-- Replay the binary factorization rather than unrolling every copy. -/
theorem valuation_exact {n d u : Nat} (h : n = 2^d*u) (odd : u%2=1) :
    n ≠ 0 ∧ rank n = d := by
  have pos : u ≠ 0 := by omega
  rw [h,two_scale _ _ pos,rank,ite_eq_right (by omega),Nat.zero_add]
  exact ⟨Nat.mul_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos _)) pos,rfl⟩

end Problema.Block
