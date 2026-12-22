import Problema.History

namespace Problema.Completion
open Collatz (run trace slope factor odd jump lift trace_iff)
open Links (Reaches collatz_invariant)
open Profile (height ones)
open Delayed (restart fall)

-- Exponents used to complete a prescribed history by halvings.
def period (r : Nat) := 2*3^r

theorem cycle (r : Nat) :
    ∃ u, u%3=1 ∧ 2^period r=1+3^(r+1)*u := by
  induction r with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ r ih =>
    obtain ⟨u,h,e⟩ := ih
    let a := 3^r*u
    refine ⟨u*(1+3*(a+a*a)),?_,?_⟩
    · rw [Nat.mul_mod,h];omega
    have q : period (r+1) = period r*3 := by rw [period,period,Nat.pow_succ,Nat.mul_assoc]
    have z : 3^(r+1)*u = 3*a := by unfold a;rw [Nat.pow_succ',Nat.mul_assoc]
    rw [q,Nat.pow_mul,e,Nat.pow_succ 3 (r+1),z,Nat.pow_succ 3 r]
    unfold a
    grind

theorem periodic {y z e r : Nat} (h : 2^e*z%3^(r+1)=y%3^(r+1)) (t : Nat) :
    2^(e+period r*t)*z%3^(r+1)=y%3^(r+1) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    obtain ⟨u,_,eq⟩ := cycle r
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,eq,Nat.mul_right_comm _ _ z,
      Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ (3^(r+1)),Nat.add_mul_mod_self_left,ih]

private theorem advance (r e z : Nat) :
    let m := 3^(r+1)
    (2^(e+period r)*z/m)%3 =
      ((2^e*z/m)%3+(2^e*z)%3)%3 := by
  obtain ⟨u,h,eq⟩ := cycle r
  dsimp only
  rw [Nat.pow_add,eq,Nat.mul_right_comm _ _ z,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm _ (3^(r+1)),Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.add_mod, Nat.mul_mod (2^e*z) u,h,Nat.mul_one,Nat.mod_mod]

theorem cover (r y z : Nat) (hy : y%3 ≠ 0) (hz : z%3 ≠ 0) :
    ∃ e < period r, 2^e*z%3^(r+1)=y%3^(r+1) := by
  induction r with
  | zero =>
    change ∃ e < 2, 2^e*z%3=y%3
    by_cases h : z%3=y%3
    · exact ⟨0,by decide,by simpa⟩
    exact ⟨1,by decide,by rw [Nat.pow_one];omega⟩
  | succ r ih =>
    obtain ⟨e,lt,h⟩ := ih
    have size : period (r+1) = period r*3 := by rw [period,period,Nat.pow_succ,Nat.mul_assoc]
    have next (i : Nat) (b : i < period (r+1))
        (base : 2^i*z%3^(r+1)=y%3^(r+1))
        (digit : (2^i*z/3^(r+1))%3=(y/3^(r+1))%3) :
        ∃ e < period (r+1), 2^e*z%3^(r+1+1)=y%3^(r+1+1) := by
      exact ⟨i,b,by rw [Nat.pow_succ 3 (r+1),Nat.mod_mul,Nat.mod_mul (x:=y),base,digit]⟩
    have a1 := periodic h 1
    have a2 := periodic h 2
    rw [Nat.mul_one] at a1
    rw [Nat.mul_two,← Nat.add_assoc] at a2
    have down {x : Nat} (w : x%3^(r+1)=y%3^(r+1)) : x%3=y%3 := by
      rw [Nat.pow_succ] at w
      rw [← Nat.mod_mul_left_mod x (3^r) 3,← Nat.mod_mul_left_mod y (3^r) 3,w]
    have f := advance r e z
    have g := advance r (e+period r) z
    dsimp only at f g
    rw [down h] at f
    rw [down a1] at g
    by_cases c : 2^e*z/3^(r+1)%3=y/3^(r+1)%3
    · exact next e (by omega) h c
    by_cases d : 2^(e+period r)*z/3^(r+1)%3=y/3^(r+1)%3
    · exact next _ (by omega) a1 d
    exact next _ (by omega) a2 (by
      rw [g,f]
      rw [f] at d
      have three (u : Nat) : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
      rcases three y with k|k|k <;> rcases three (2^e*z/3^(r+1)) with j|j|j <;>
        simp only [k,j] at c d hy ⊢ <;> omega)


-- A binary prefix coupled to a residue modulo 3^m. The representative
-- need not be the least one, so a construction can carry a lower bound.
structure Class where
  a : Nat
  d : Nat
  m : Nat

def Class.y (c : Class) := run c.a c.d
def Class.power (c : Class) := height c.a c.d+c.m
def Class.good (c : Class) := decide (0<c.a ∧ c.y%3≠0 ∧ 0<c.power)
def Class.holds (c : Class) (n : Nat) :=
  c.a ≤ n ∧ n%2^c.d=c.a%2^c.d ∧ n%3^c.m=c.a%3^c.m
def Class.line (c : Class) (t : Nat) := c.a + 2^c.d*(3^c.m*t)

private theorem powers (w : List Bool) : slope w = 3^(ones w) := by
  induction w with
  | nil => rfl
  | cons h t ih =>
    change factor h * slope t = _
    rw [ih,ones];cases h <;> simp [factor,Nat.pow_succ,Nat.mul_comm]

theorem Class.image (c : Class) (t : Nat) :
    c.holds (c.line t) ∧ run (c.line t) c.d = c.y + 3^c.power*t := by
  unfold Class.holds Class.line
  refine ⟨⟨Nat.le_add_right _ _,Nat.add_mul_mod_self_left ..,?_⟩,?_⟩
  · rw [Nat.mul_left_comm,Nat.add_mul_mod_self_left]
  rw [(lift ..).2,powers,Class.power,height,Nat.pow_add,Nat.mul_assoc];rfl

theorem Class.address (c : Class) (n : Nat) :
    c.holds n ↔ ∃ t, n=c.line t := by
  constructor
  · rintro ⟨lo,u,v⟩
    have div {z : Nat} (e : n%z=c.a%z) : z ∣ n-c.a := by
      have := Nat.mod_add_div n z
      have := Nat.mod_add_div c.a z
      exact ⟨n/z-c.a/z,by rw [Nat.mul_sub];omega⟩
    obtain ⟨t,eq⟩ := ((Nat.Coprime.pow_left c.d (by decide : Nat.Coprime 2 3)).pow_right c.m
      ).mul_dvd_of_dvd_of_dvd (div u) (div v)
    exact ⟨t,by rw [Class.line,← Nat.mul_assoc];omega⟩
  rintro ⟨t,rfl⟩
  exact (c.image t).1

def Class.start (c : Class) (z e : Nat) := c.line ((2^e*z-c.y)/3^c.power)

-- There is exactly one start on the line for each admissible endpoint.
theorem Class.exact (c : Class) (z e n : Nat)
    (mode : 2^e*z%3^c.power=c.y%3^c.power) (large : c.y ≤ 2^e*z) :
    (c.holds n ∧ run n c.d=2^e*z) ↔ n=c.start z e := by
  have pos : 0<3^c.power := Nat.pow_pos (by decide)
  have ex : ∃ t, 2^e*z=c.y+3^c.power*t := by
    have := Nat.mod_add_div (2^e*z) (3^c.power)
    have := Nat.mod_add_div c.y (3^c.power)
    exact ⟨2^e*z/3^c.power-c.y/3^c.power,by rw [Nat.mul_sub];omega⟩
  obtain ⟨t,h⟩ := ex
  rw [Class.start,h,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pos]
  constructor
  · rintro ⟨m,hit⟩
    obtain ⟨u,rfl⟩ := (c.address _).mp m
    rw [(c.image u).2] at hit
    rw [Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel hit)]
  rintro rfl;exact c.image t

def Class.matches (c : Class) (z e n : Nat) :=
  c.holds n ∧ run n c.d=2^e*z ∧ run n (c.d+e)=z

theorem Class.finish (c : Class) (z e : Nat)
    (mode : 2^e*z%3^c.power=c.y%3^c.power) (large : c.y ≤ 2^e*z) :
    c.matches z e (c.start z e) := by
  obtain ⟨m,eq⟩ := (c.exact z e _ mode large).mpr rfl
  exact ⟨m,eq,by rw [restart,eq,(fall z e).1]⟩

theorem invariant {P : Nat → Prop} (inv : Links.Invariant Links.collatz P)
    {c : Class} {z n e : Nat} (h : c.matches z e n) : P n ↔ P z := by
  rw [← Fork.preserve inv n (c.d+e),h.2.2]

-- The checker uses only small moduli and a lower bound for the exponent.
structure Tail where
  z : Nat
  e : Nat
  step : Nat
  deriving DecidableEq

def Tail.check (s : Tail) (c : Class) (l : Nat) :=
  decide (0<s.z ∧ l ≤ s.e ∧ c.y ≤ 2^l*s.z ∧ s.step=period (c.power-1) ∧
    (Nat.powMod 2 s.e (3^c.power)*s.z)%3^c.power=c.y%3^c.power)

def Tail.atIndex (s : Tail) (t : Nat) := s.e+s.step*t

theorem Tail.sound {s : Tail} {c : Class} {l : Nat} (v : c.good) (ok : s.check c l) (t : Nat) :
    2^(s.atIndex t)*s.z%3^c.power=c.y%3^c.power ∧ c.y ≤ 2^(s.atIndex t)*s.z := by
  obtain ⟨_,_,p⟩ := of_decide_eq_true v
  obtain ⟨_,lo,h,q,g⟩ := of_decide_eq_true ok
  rw [Nat.powMod_def,Nat.mod_mul_mod] at g
  have pow : c.power = c.power-1+1 := by omega
  rw [pow] at g
  refine ⟨?_,Nat.le_trans h (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_trans lo (Nat.le_add_right _ _))))⟩
  unfold atIndex
  rw [q,pow]
  exact periodic g t

def reference (c : Class) (z e : Nat) : Meaning Nat (Nat → Prop) :=
  ⟨none,c.matches z e,.all⟩

def compiled (c : Class) (z e : Nat) : Meaning Nat (Nat → Prop) :=
  ⟨none,fun n => n=c.start z e,.all⟩

theorem Tail.release {s : Tail} {c : Class} {l : Nat}
    (v : c.good) (ok : s.check c l) (t : Nat) :
    Released (reference c s.z (s.atIndex t)) (compiled c s.z (s.atIndex t))
      (compiled c s.z (s.atIndex t)).problem (fun n => n=c.start s.z (s.atIndex t)) := by
  obtain ⟨mode,large⟩ := sound v ok t
  refine ⟨⟨rfl,?_,rfl,rfl⟩,trivial,fun _ => Iff.rfl⟩
  funext n
  apply propext
  constructor
  · exact fun h => (c.exact _ _ _ mode large).mp ⟨h.1,h.2.1⟩
  change n=c.start _ _ → _
  rintro rfl
  exact c.finish _ _ mode large

theorem Tail.support {s : Tail} {c : Class} {l : Nat}
    (v : c.good) (ok : s.check c l) (t : Nat) :
    Coverage (reference c s.z (s.atIndex t)).feasible (some (c.start s.z (s.atIndex t))) :=
  c.finish _ _ (sound v ok t).1 (sound v ok t).2

theorem normalize (x : Nat) (pos : 0<x) : ∃ j, run x j%3 ≠ 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases o : x%2=1
    · exact ⟨1,by simp [run,jump,odd,o];omega⟩
    obtain ⟨j,h⟩ := ih (x/2) (by omega) (by omega)
    exact ⟨1+j,by rw [restart];simpa [run,jump,odd,o] using h⟩

theorem Class.arbitrary {c : Class} (v : c.good) (z B : Nat) (hz : z%3≠0) :
    ∃ n ≥ B, ∃ e, c.matches z e n := by
  obtain ⟨_,u,p⟩ := of_decide_eq_true v
  obtain ⟨e,_,h⟩ := cover (c.power-1) c.y z u hz
  let t := c.y+3^c.power*B
  let E := e+period (c.power-1)*t
  have hm := periodic h t
  rw [show c.power-1+1=c.power by omega] at hm
  have big : t ≤ 2^E*z := by
    have ep : 0 < period (c.power-1) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have low : t ≤ E := Nat.le_trans (Nat.le_mul_of_pos_left _ ep) (Nat.le_add_left _ _)
    exact Nat.le_trans (Nat.le_trans low (Nat.le_of_lt Nat.lt_two_pow_self))
      (Nat.le_mul_of_pos_right _ (by omega))
  unfold t at big
  refine ⟨_,?_,E,c.finish z E hm (by omega)⟩
  have base : B ≤ (2^E*z-c.y)/3^c.power := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),Nat.mul_comm]
    omega
  exact Nat.le_trans base (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3) (n:=c.m)))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos c.d)) (Nat.le_add_left _ _)))

def Step (c : Class) (n x : Nat) := x<n ∧ ∃ j e, c.matches (run x j) e n

theorem Class.extend {c : Class} (v : c.good) (x B : Nat) (pos : 0<x) :
    ∃ n ≥ B, Step c n x := by
  obtain ⟨j,h⟩ := normalize x pos
  obtain ⟨n,b,e,k⟩ := Class.arbitrary v _ (B+x+1) h
  exact ⟨n,by omega,by omega,j,e,k⟩

theorem Step.transfer {P : Nat → Prop} (inv : Links.Invariant Links.collatz P)
    {c : Class} {n x : Nat} (h : Step c n x) : P n ↔ P x := by
  obtain ⟨_,j,e,k⟩ := h
  exact (invariant inv k).trans (Fork.preserve inv x j)

def Chain : List Class → Nat → Nat → Prop
  | [], n, x => n=x
  | c::cs, n, x => ∃ w, Step c n w ∧ Chain cs w x

theorem close {cs : List Class} (ok : cs.all Class.good) (x : Nat) (p : 0<x) :
    ∃ n ≥ x, Chain cs n x := by
  induction cs with
  | nil => exact ⟨x,Nat.le_refl _,rfl⟩
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨w,lo,k⟩ := ih ok.2
    obtain ⟨n,b,h⟩ := Class.extend ok.1 w x (by omega)
    exact ⟨n,b,w,h,k⟩

theorem Chain.transfer {P : Nat → Prop} (inv : Links.Invariant Links.collatz P)
    {cs : List Class} {n x : Nat} (h : Chain cs n x) : P n ↔ P x := by
  induction cs generalizing n with
  | nil => exact iff_of_eq (congrArg P (show n=x from h))
  | cons c cs ih =>
    obtain ⟨w,s,k⟩ := h
    exact (s.transfer inv).trans (ih k)

theorem Class.sufficient {c : Class} (v : c.good) (B : Nat) :
    (∀ x, 0<x → Reaches x) ↔ ∀ n ≥ B, c.holds n → Reaches n := by
  constructor
  · have := (of_decide_eq_true v).1
    exact fun h n _ a => h n (Nat.lt_of_lt_of_le this a.1)
  intro h x pos
  obtain ⟨n,b,s⟩ := Class.extend v x B pos
  apply (s.transfer collatz_invariant).mp
  obtain ⟨_,_,_,k⟩ := s
  exact h n b k.1

theorem Class.convergent {c : Class} (v : c.good) (B : Nat) :
    ∃ n ≥ B, c.holds n ∧ Reaches n := by
  obtain ⟨n,b,e,k⟩ := Class.arbitrary v 1 B (by decide)
  exact ⟨n,b,k.1,(invariant collatz_invariant k).mpr ⟨0,rfl⟩⟩

-- Any positive representative admits a good refinement, even if its
-- entire observed prefix was even or no ternary digits were requested.
theorem Class.refine (c : Class) (pos : 0<c.a) :
    ∃ b : Class, b.good ∧ ∀ n, b.holds n → c.holds n := by
  obtain ⟨j,h⟩ := normalize (run c.a c.d) (by
    rw [← Collatz.ordinary];exact Collatz.positive pos _)
  let b : Class := ⟨c.a,c.d+j,c.m+1⟩
  have y : b.y%3≠0 := by unfold Class.y;dsimp [b];rw [restart];exact h
  refine ⟨b,decide_eq_true ⟨pos,y,by simp [Class.power,b];omega⟩,?_⟩
  have sub (n a p d k : Nat) (eq : n%p^(d+k)=a%p^(d+k)) : n%p^d=a%p^d := by
    rw [Nat.pow_add] at eq
    rw [← Nat.mod_mul_right_mod n (p^d) (p^k),eq,Nat.mod_mul_right_mod]
  exact fun n hn => ⟨hn.1,sub n _ 2 c.d j hn.2.1,sub n _ 3 c.m 1 hn.2.2⟩

theorem universal (c : Class) (pos : 0<c.a) (B : Nat) :
    (∃ n ≥ B, c.holds n ∧ Reaches n) ∧
    ((∀ x, 0<x → Reaches x) ↔ ∀ n ≥ B, c.holds n → Reaches n) := by
  obtain ⟨b,ok,sub⟩ := c.refine pos
  obtain ⟨n,h,q,k⟩ := Class.convergent ok B
  exact ⟨⟨n,h,sub n q,k⟩,fun f x _ a => f x (Nat.lt_of_lt_of_le pos a.1),
    fun f => (Class.sufficient ok B).mpr fun x lo a => f x lo (sub x a)⟩

theorem Class.specification {c : Class} {w : List Bool} {b : Nat}
    (v : c.good) (word : (trace c.a c.d).reverse=w) (rem : c.a%3^c.m=b)
    (least : c.a ≤ 2^c.d*3^c.m) (n : Nat) :
    c.holds n ↔ 0<n ∧ (trace n c.d).reverse=w ∧ n%3^c.m=b := by
  subst w b
  rw [List.reverse_inj,trace_iff]
  constructor
  · exact fun h => ⟨Nat.lt_of_lt_of_le (of_decide_eq_true v).1 h.1,h.2⟩
  rintro ⟨hn,r,s⟩
  refine ⟨?_,r,s⟩
  by_cases lt : n<c.a
  · let f : Class := ⟨n,c.d,c.m⟩
    obtain ⟨t,eq⟩ := (f.address c.a).mp ⟨Nat.le_of_lt lt,r.symm,s.symm⟩
    change c.a=n+2^c.d*(3^c.m*t) at eq
    rw [← Nat.mul_assoc] at eq
    cases t with
    | zero => simp at eq;omega
    | succ t => rw [Nat.mul_succ] at eq;omega
  omega

theorem Tail.strict {s : Tail} {c : Class} {l : Nat}
    (v : c.good) (ok : s.check c l) {i j : Nat} (lt : i<j) :
    c.start s.z (s.atIndex i) < c.start s.z (s.atIndex j) := by
  have eq (k : Nat) := (c.finish _ _ (sound v ok k).1 (sound v ok k).2).2.1
  obtain ⟨z,_,_,step,_⟩ := of_decide_eq_true ok
  have sp : 0<s.step := step.symm ▸ (show 0<period (c.power-1) from
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have diff := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1<2)
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt sp) s.e)) z
  change 2^(s.atIndex i)*s.z < 2^(s.atIndex j)*s.z at diff
  rw [← eq,← eq] at diff
  unfold Class.start at *
  rw [(c.image _).2,(c.image _).2] at diff
  have d := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left diff)
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left d (Nat.pow_pos (by decide))) (Nat.two_pow_pos _)) _

end Problema.Completion
