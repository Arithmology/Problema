import Problema.Fork

namespace Problema.History
open Collatz (run)
open Problema.Delayed (restart rise fall)

-- Raising any number congruent to 9 mod 16 to 2^r gives 1 + 8·2^r·odd.
private theorem power (b : Nat) (hb : b%16=9) (r : Nat) :
    ∃ u, u%2=1 ∧ b^(2^r)=1+8*(2^r*u) := by
  induction r with
  | zero =>
    refine ⟨2*(b/16)+1,by omega,?_⟩
    rw [Nat.pow_zero,Nat.pow_one,Nat.one_mul];omega
  | succ r ih =>
    obtain ⟨u,hu,e⟩ := ih
    let a := 2^r*u
    refine ⟨u*(1+4*a),?_,?_⟩
    · rw [Nat.mul_mod,hu];omega
    rw [Nat.pow_succ,Nat.pow_mul,e,Nat.mul_right_comm (2^r) 2,
      ← Nat.mul_assoc (2^r) u]
    change (1+8*a)^2=1+8*(a*(1+4*a)*2)
    rw [Nat.pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,
      Nat.mul_add a,Nat.mul_one,Nat.mul_assoc 8 a,Nat.mul_left_comm a 8,
      Nat.mul_left_comm a 4]
    omega

def after (m q t : Nat) := (9^(m+q*t)-1)/8
def climb (k : Nat) := 2^k-1

private theorem residue (j : Nat) : 9^j%8=1 := by rw [Nat.pow_mod];simp

theorem exit (m q t : Nat) :
    let k := 2*(m+q*t)
    run (climb k) k=3^k-1 ∧ run (climb k) (k+3)=after m q t := by
  intro k
  have one : climb k + 1 = 2^k*1 := by
    rw [Nat.mul_one];exact Nat.sub_add_cancel (Nat.two_pow_pos k)
  have e := (rise _ _ _ one).1
  rw [Nat.mul_one] at e
  have base := Nat.eq_sub_of_add_eq e
  have h : 3^k-1 = 2^3*after m q t := by
    unfold k after
    rw [Nat.pow_mul]
    change 9^(m+q*t)-1=8*((9^(m+q*t)-1)/8)
    have := residue (m+q*t)
    omega
  exact ⟨base,by rw [restart,base,h,(fall _ _).1]⟩

-- Increasing the parameter by 2^r changes precisely the next decision
-- among the first r+1. Later decisions are unconstrained by this claim.
def Splits (f : Nat → Nat) :=
  ∀ t r, ∃ u, u%2=1 ∧ f (t+2^r)=f t+2^r*u

theorem splits (m q : Nat) (hq : q%2=1) : Splits (after m q) := by
  have hb : 9^q%16=9 := by
    rw [show q=2*(q/2)+1 by omega,Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod]
    simp
  intro t r
  obtain ⟨u,hu,e⟩ := power _ hb r
  let a := 9^(m+q*t)
  have ha : a%8=1 := residue _
  refine ⟨a*u,by rw [Nat.mul_mod,hu];omega,?_⟩
  unfold after
  rw [Nat.mul_add q,← Nat.add_assoc,Nat.pow_add 9 (m+q*t),Nat.pow_mul 9 q]
  change (a*(9^q)^(2^r)-1)/8=(a-1)/8+2^r*(a*u)
  rw [e,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a 8,Nat.mul_left_comm a (2^r)]
  have pos : 1 ≤ a := Nat.pow_pos (by decide : 0<9)
  rw [Nat.add_comm a, Nat.add_sub_assoc pos, Nat.add_comm _ (a-1),Nat.add_mul_div_left _ _ (by decide : 0<8)]


variable {f : Nat → Nat}

theorem linear (a b : Nat) (o : a%2=1) : Splits (fun x => a*x+b) := by
  intro t r
  exact ⟨a,o,by dsimp only;rw [Nat.mul_add,Nat.mul_comm a (2^r),Nat.add_right_comm]⟩

theorem Splits.period (h : Splits f) (x r : Nat) :
    f x % 2^r = f (x%2^r) % 2^r := by
  have eq (k : Nat) : f (x%2^r+2^r*k) % 2^r = f (x%2^r) % 2^r := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨_,_,e⟩ := h (x%2^r+2^r*k) r
      rw [Nat.mul_succ,← Nat.add_assoc,e,Nat.add_mul_mod_self_left,ih]
  simpa only [Nat.mod_add_div] using eq (x/2^r)

private theorem nextMod {m x y : Nat} (a : x%m=y%m) (b : x%(m*2)≠y%(m*2)) :
    x%(m*2)=y%(m*2)+m ∨ y%(m*2)=x%(m*2)+m := by
  rw [Nat.mod_mul,Nat.mod_mul (x:=y),a] at b ⊢
  have xh : x/m%2=0 ∨ x/m%2=1 := by omega
  have yh : y/m%2=0 ∨ y/m%2=1 := by omega
  rcases xh with u|u <;> rcases yh with v|v <;> rw [u,v] at b ⊢ <;> simp_all

private theorem turn (h : Splits f) (t r : Nat) :
    f (t+2^r)%(2^r*2) ≠ f t%(2^r*2) := by
  obtain ⟨u,o,e⟩ := h t r
  rw [e,Nat.mod_mul,Nat.mod_mul (x:=f t),Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  intro eq
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r) (Nat.add_left_cancel eq)
  omega

theorem Splits.reflect (h : Splits f) (r x y : Nat) :
    f x%2^r=f y%2^r ↔ x%2^r=y%2^r := by
  refine ⟨?_,fun e => by rw [h.period x r,h.period y r,e]⟩
  induction r with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    intro e
    have low := ih (by
      have d := Nat.pow_dvd_pow 2 (Nat.le_succ r)
      rw [← Nat.mod_mod_of_dvd (f x) d,← Nat.mod_mod_of_dvd (f y) d,e])
    rw [h.period x _,h.period y _,Nat.pow_succ] at e
    rw [Nat.pow_succ]
    apply Classical.byContradiction
    intro ne
    rcases nextMod low ne with z|z
    · rw [z] at e;exact turn h _ r e
    rw [z] at e;exact turn h _ r e.symm

theorem Splits.onto (h : Splits f) (r y : Nat) : ∃ x, f x%2^r=y%2^r := by
  induction r with
  | zero => exact ⟨0,by simp [Nat.mod_one]⟩
  | succ r ih =>
    obtain ⟨x,e⟩ := ih
    rw [Nat.pow_succ]
    by_cases c : f x%(2^r*2)=y%(2^r*2)
    · exact ⟨x,c⟩
    refine ⟨x+2^r,?_⟩
    have eq : f (x+2^r)%2^r=f x%2^r := (h.reflect ..).mpr (by simp)
    have lim (n : Nat) := Nat.mod_lt n (Nat.mul_pos (Nat.two_pow_pos r) (by decide : 0<2))
    have := lim (f x)
    have := lim y
    have := lim (f (x+2^r))
    rcases nextMod e c with l|l <;> rcases nextMod eq (turn h x r) with u|u <;> omega


-- A lift preserves the number of specified bits. A read fixes the low
-- bit and passes the quotient to the next stage.
inductive Op where
  | scale (a b : Nat)
  | tower (m q : Nat)

def Op.eval : Op → Nat → Nat
  | .scale a b, x => a*x+b
  | .tower m q, x =>
    let k := 2*(m+q*x)
    run (climb k) (k+3)

def Op.valid : Op → Bool
  | .scale a _ => decide (a%2=1)
  | .tower _ q => decide (q%2=1)

theorem Op.lifts {u : Op} (v : u.valid) : Splits u.eval := by
  cases u with
  | scale a b => exact linear a b (of_decide_eq_true v)
  | tower m q =>
    have e : (Op.tower m q).eval = after m q := funext fun x => (exit m q x).2
    rw [e];exact splits _ _ (of_decide_eq_true v)

def Op.small : Op → Nat → Nat → Nat
  | .scale a b, d, x => (a*x+b)%2^d
  | .tower m q, d, x => Nat.powMod 9 (m+q*x) (8*2^d)/8

theorem Op.exact (u : Op) (x d : Nat) : u.small d x = u.eval x%2^d := by
  cases u with
  | scale => rfl
  | tower m q =>
    simp only [small,eval,(exit m q x).2,after,Nat.powMod_def,Nat.mod_mul_right_div_self]
    have pos : 0 < 9^(m+q*x) := Nat.pow_pos (by decide)
    have a := residue (m+q*x)
    rw [show (9^(m+q*x)-1)/8=9^(m+q*x)/8 by omega]

inductive Stage where
  | lift (u : Op)
  | read (b : Bool)

abbrev Plan := List Stage

def valid (p : Plan) := p.all fun s => match s with
  | .lift u => u.valid
  | .read _ => true

def width : Plan → Nat
  | [] => 0
  | .lift _ :: p => width p
  | .read _ :: p => width p+1

def accept : Plan → Nat → Prop
  | [], _ => True
  | .lift u :: p, x => accept p (u.eval x)
  | .read b :: p, x => x%2=b.toNat ∧ accept p (x/2)

def output : Plan → Nat → Nat
  | [], x => x
  | .lift u :: p, x => output p (u.eval x)
  | .read _ :: p, x => output p (x/2)

theorem compose (p q : Plan) (x : Nat) :
    accept (p++q) x ↔ accept p x ∧ accept q (output p x) := by
  induction p generalizing x with
  | nil => simp [accept,output]
  | cons s p ih => cases s <;> simp [accept,output,ih,and_assoc]

private theorem splitMod (d x y : Nat) :
    x%2^(d+1)=y%2^(d+1) ↔ x%2=y%2 ∧ x/2%2^d=y/2%2^d := by
  rw [Nat.pow_succ',Nat.mod_mul,Nat.mod_mul (x:=y)]
  omega

-- Each inverse image is complete. Further observations on the final state
-- refine exactly the remaining parameter bits.
theorem inverse {p : Plan} (ok : valid p) (x y d : Nat) (hx : accept p x) :
    (accept p y ∧ output p x%2^d=output p y%2^d) ↔ x%2^(width p+d)=y%2^(width p+d) := by
  induction p generalizing x y with
  | nil => simp [output,accept,width]
  | cons s p ih =>
    cases s with
    | lift u =>
      simp only [valid,List.all_cons,Bool.and_eq_true] at ok
      rw [accept,output,output,width,ih ok.2 _ _ hx, (Op.lifts ok.1).reflect]
    | read b =>
      simp only [valid,List.all_cons,Bool.and_eq_true] at ok
      rw [accept] at hx
      rw [accept,output,output,width,Nat.succ_add,splitMod,and_assoc,ih ok.2 _ _ hx.2,hx.1]
      simp only [eq_comm]

theorem complete {p : Plan} (ok : valid p) (x y : Nat) (hx : accept p x) :
    accept p y ↔ y%2^width p=x%2^width p := by
  simpa only [Nat.pow_zero,Nat.mod_one,and_true,Nat.add_zero,eq_comm] using inverse ok x y 0 hx

theorem existsInput {p : Plan} (ok : valid p) : ∃ x, accept p x := by
  induction p with
  | nil => exact ⟨0,trivial⟩
  | cons s p ih =>
    simp only [valid,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨x,hx⟩ := ih ok.2
    cases s with
    | lift u =>
      obtain ⟨y,e⟩ := (Op.lifts ok.1).onto (width p) x
      exact ⟨y,(complete ok.2 x _ hx).mpr e⟩
    | read b =>
      refine ⟨b.toNat+2*x,?_⟩
      rw [accept,show (b.toNat+2*x)/2=x by cases b <;> simp <;> omega]
      exact ⟨by cases b <;> simp,hx⟩

def check : Plan → Nat → Bool
  | [], _ => true
  | .lift u :: p, x => check p (u.small (width p) x)
  | .read b :: p, x => decide (x%2=b.toNat) && check p (x/2)

theorem check_iff {p : Plan} (ok : valid p) (x : Nat) : check p x ↔ accept p x := by
  induction p generalizing x with
  | nil => simp [check,accept]
  | cons s p ih =>
    simp only [valid,List.all_cons,Bool.and_eq_true] at ok
    cases s with
    | read b => simp [check,accept,ih ok.2]
    | lift u =>
      obtain ⟨y,hy⟩ := existsInput ok.2
      rw [check,ih ok.2,accept,complete ok.2 y _ hy,complete ok.2 y (u.eval x) hy,Op.exact,Nat.mod_mod]


def repeatPlan (p : Plan) (n : Nat) := (List.replicate n p).flatten

theorem repeated {p : Plan} (ok : valid p) (n : Nat) :
    valid (repeatPlan p n) ∧ width (repeatPlan p n) = width p*n := by
  have add (a b : Plan) : width (a++b)=width a+width b := by
    induction a with
    | nil => simp [width]
    | cons s a ih => cases s <;> simp [width,ih,Nat.add_right_comm]
  induction n with
  | zero => exact ⟨rfl,by simp [repeatPlan,width]⟩
  | succ n ih =>
    rw [show repeatPlan p (n+1)=p++repeatPlan p n by simp [repeatPlan,List.replicate_succ]]
    refine ⟨?_,by rw [add,ih.2,Nat.mul_succ,Nat.add_comm]⟩
    simp only [valid,List.all_append,Bool.and_eq_true]
    exact ⟨ok,ih.1⟩

theorem unbounded {p : Plan} (ok : valid p) (n : Nat) :
    ∃ a < 2^(width p*n), ∀ x, accept (repeatPlan p n) x ↔ x%2^(width p*n)=a := by
  obtain ⟨v,e⟩ := repeated ok n
  obtain ⟨x,h⟩ := existsInput v
  rw [← e]
  exact ⟨_,Nat.mod_lt x (Nat.two_pow_pos _),fun t => complete v x t h⟩

-- Chronological parity words are compiled to guard/quotient and odd affine steps.
def route : List Bool → Plan
  | [] => []
  | false::w => .read false :: route w
  | true::w => .read true :: .lift (.scale 3 2) :: route w

theorem route_exact (w : List Bool) (x : Nat) (p : Plan) :
    accept (route w++p) x ↔
      (Collatz.trace x w.length).reverse=w ∧ accept p (run x w.length) := by
  have shift (n i : Nat) :
      Collatz.trace n (i+1)=Collatz.trace (Collatz.jump n) i ++ [Collatz.odd n] := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Collatz.trace,ih,Collatz.trace,show run n (i+1)=run (Collatz.jump n) i by rw [Nat.add_comm i 1,restart];rfl]
      rfl
  induction w generalizing x with
  | nil => simp [route,Collatz.trace,run]
  | cons b w ih =>
    rw [List.length_cons,shift,List.reverse_append,Nat.add_comm w.length,restart]
    simp only [List.reverse_cons,List.reverse_nil,run]
    cases b
    · simp only [route,List.cons_append,accept,Bool.toNat_false,ih,Collatz.odd,
        Collatz.jump,decide_eq_true_eq]
      by_cases h : x%2=1 <;> simp [h,show x%2=0 ↔ x%2≠1 by omega]
    simp only [route,List.cons_append,accept,Bool.toNat_true,Op.eval,ih,
      Collatz.odd,decide_eq_true_eq,Collatz.jump]
    by_cases h : x%2=1
    · simp [h,show (3*x+1)/2=3*(x/2)+2 by omega]
    simp [h]

def reference (p : Plan) : Meaning Nat (Nat → Prop) := ⟨none,accept p,.all⟩
def compiled (a m : Nat) : Meaning Nat (Nat → Prop) := ⟨none,fun x => x%m=a,.all⟩

theorem release {p : Plan} {a m : Nat} (ok : valid p) (matchInput : check p a)
    (period : m=2^width p) (lo : a<m) :
    Released (reference p) (compiled a m) (compiled a m).problem (fun x => x%m=a) := by
  subst m
  have c := (check_iff ok _).mp matchInput
  refine ⟨⟨rfl,?_,rfl,rfl⟩,trivial,fun _ => Iff.rfl⟩
  funext x
  exact propext (by simpa only [reference,compiled,Nat.mod_eq_of_lt lo] using complete ok a x c)

theorem support {p : Plan} {a : Nat} (ok : valid p) (h : check p a) :
    Coverage (reference p).feasible (some a) := (check_iff ok _).mp h

end Problema.History
