import Problema.Delayed
import Problema.Relation

namespace Problema.Fork
open Collatz Links Delayed Profile

-- Check a whole affine line of k odd updates and e halvings using just
-- its intercept and slope. Divisibility recovers the intermediate guards.
def segment (y z : Line) (k e : Nat) := decide (
  2^k*(2^e*z.base+1)=3^k*(y.base+1) ∧
  2^k*(2^e*z.stride)=3^k*y.stride)

theorem block {y z : Line} {k e : Nat} (h : segment y z k e) (t : Nat) :
    let a := y.atK t
    let b := z.atK t
    run a (k+e)=b ∧ height a (k+e)=k ∧
    (∀ i ≤ k, a ≤ run a i) ∧ (∀ i, k ≤ i → i < k+e → 2*b ≤ run a i) := by
  obtain ⟨l,r⟩ := of_decide_eq_true h
  have eq : 2^k*(2^e*z.atK t+1)=3^k*(y.atK t+1) := by
    unfold Line.atK
    rw [Nat.mul_add (2^e),Nat.add_right_comm (2^e*z.base), Nat.mul_add (2^k),l,
      Nat.add_right_comm y.base,Nat.mul_add (3^k) (y.base+1)]
    rw [← Nat.mul_assoc (2^e),← Nat.mul_assoc (2^k) _ t,r,Nat.mul_assoc (3^k) y.stride]
  have div : 2^k ∣ y.atK t+1 :=
    ((Nat.Coprime.pow_left k (by decide : Nat.Coprime 2 3)).pow_right k).dvd_of_dvd_mul_left
      ⟨_,eq.symm⟩
  obtain ⟨u,hu⟩ := div
  rw [hu,Nat.mul_left_comm (3^k)] at eq
  obtain ⟨up,ones,climb⟩ := rise _ _ _ hu
  have down : run (y.atK t) k=2^e*z.atK t :=
    Nat.add_right_cancel (up.trans (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq).symm)
  obtain ⟨endp,zeros,lower⟩ := fall (z.atK t) e
  refine ⟨by rw [restart,down,endp],by rw [height_add,down,zeros,ones,Nat.add_zero],climb,?_⟩
  intro i lo hi
  rw [show i=k+(i-k) by omega,restart,down]
  exact lower _ (by omega)

theorem walk_eq (n d : Nat) : Links.collatz.walk n d = run n d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Map.walk,ih,run]
    simp only [Map.step,Links.collatz,jump,odd,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega

theorem preserve {P : Nat → Prop} (inv : Invariant Links.collatz P) (n i : Nat) :
    P (run n i) ↔ P n := by
  rw [← walk_eq]
  induction i with
  | zero => rfl
  | succ i ih => rw [Map.walk,inv,ih]

structure Parent where
  start : Line
  junction : Line
  prior : Line
  rise : Nat
  fall : Nat

def Parent.depth (p : Parent) (d : Nat) := d+(p.rise+p.fall)

def Parent.check (p : Parent) (a d s b minimum : Nat) := decide (
  1 < p.start.base ∧ 0 < p.start.stride ∧ minimum ≤ p.rise ∧
  p.start.base%2^d=a%2^d ∧ p.start.base%s=b ∧
  p.start.stride=2^(p.depth d)*s ∧
  segment (travel Links.collatz d p.start) p.junction p.rise p.fall ∧
  p.start.base ≤ p.junction.base ∧ p.start.stride ≤ p.junction.stride ∧
  2*p.junction.base=3*p.prior.base+1 ∧ 2*p.junction.stride=3*p.prior.stride ∧
  p.prior.base < p.start.base ∧ p.prior.stride ≤ p.start.stride ∧ p.junction.stride%2=1)

def Shared (a d s b depth h n z w : Nat) :=
  1 < n ∧ n%2^d=a%2^d ∧ n%s=b ∧ run n depth=z ∧ height n depth=h ∧
  (∀ i ≤ depth, n ≤ run n i) ∧ 0<w ∧ w<n ∧ jump w=z

variable {p : Parent} {a d s b minimum : Nat}

theorem shared (ok : Delayed.safe a d) (v : p.check a d s b minimum) (t : Nat) :
    Shared a d s b (p.depth d) (height a d+p.rise)
      (p.start.atK t) (p.junction.atK t) (p.prior.atK t) := by
  obtain ⟨big,_,_,m,q,width,h,u,l,x,y,lo,le,_⟩ := of_decide_eq_true v
  have div : 2^d ∣ p.start.stride := by
    rw [width,Parent.depth,Nat.pow_add,Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
  have ea : p.start.atK t%2^d=a%2^d := by
    obtain ⟨j,hj⟩ := div
    rw [Line.atK,hj,Nat.mul_assoc,Nat.add_mul_mod_self_left,m]
  have eb : p.start.atK t%s=b := by
    rw [Line.atK,width,Nat.mul_assoc,Nat.mul_left_comm,Nat.add_mul_mod_self_left,q]
  obtain ⟨endp,hgt,climb,last⟩ := block h t
  rw [travel_exact div,walk_eq] at endp hgt climb last
  have bounds := stable ok ea
  have link : 2*p.junction.atK t=3*p.prior.atK t+1 := by
    unfold Line.atK; rw [Nat.mul_add,x,← Nat.mul_assoc,y,Nat.mul_assoc,Nat.mul_add];omega
  have high : p.start.atK t ≤ p.junction.atK t := Nat.add_le_add u (Nat.mul_le_mul_right _ l)
  have above : 1<p.start.atK t := Nat.lt_of_lt_of_le big (Nat.le_add_right _ _)
  refine ⟨above,ea,eb,?_,?_,?_,by omega,Nat.add_lt_add_of_lt_of_le lo
    (Nat.mul_le_mul_right _ le),?_⟩
  · rw [Parent.depth,restart,endp]
  · rw [Parent.depth,height_add,hgt,height,(trace_iff ..).mpr ea];rfl
  · intro i hi
    by_cases small : i ≤ d
    · exact bounds i small
    unfold Parent.depth at hi
    rw [show i=d+(i-d) by omega,restart]
    by_cases j : i-d ≤ p.rise
    · exact Nat.le_trans (bounds d (Nat.le_refl d)) (climb _ j)
    by_cases e : i-d=p.rise+p.fall
    · rw [e,endp];exact high
    exact Nat.le_trans (by omega : p.start.atK t ≤ 2*p.junction.atK t)
      (last _ (by omega) (by omega))
  simp only [jump,odd,decide_eq_true_eq];split <;> omega

theorem transfer {P : Nat → Prop} (inv : Invariant Links.collatz P)
    (ok : Delayed.safe a d) (v : p.check a d s b minimum) (t : Nat) :
    0 < p.prior.atK t ∧ p.prior.atK t < p.start.atK t ∧
      (P (p.start.atK t) ↔ P (p.prior.atK t)) := by
  obtain ⟨_,_,_,e,_,_,lo,lt,j⟩ := shared ok v t
  refine ⟨lo,lt,?_⟩
  rw [← preserve inv (p.start.atK t) (p.depth d),e,← j]
  exact preserve inv _ 1


theorem boundary (ok : Delayed.safe a d) (v : p.check a d s b minimum) (t : Nat) :
    run (p.start.atK t) (p.depth d+1) < p.start.atK t ↔ t%2=p.junction.base%2 := by
  obtain ⟨_,_,_,e,_,h,_,lt,j⟩ := shared ok v t
  have above := h _ (Nat.le_refl _)
  rw [e] at above
  obtain ⟨_,_,_,_,_,_,_,_,_,x,y,_,_,o⟩ := of_decide_eq_true v
  have parity : p.junction.atK t%2=0 ↔ t%2=p.junction.base%2 := by
    rw [Line.atK,Nat.add_mod,Nat.mul_mod,o];omega
  have hi : 2*p.junction.atK t=3*p.prior.atK t+1 := by
    unfold Line.atK;rw [Nat.mul_add,x,← Nat.mul_assoc,y,Nat.mul_assoc,Nat.mul_add];omega
  rw [run,e,← parity]
  simp only [jump,odd,decide_eq_true_eq];split <;> omega

private theorem divides {x y m : Nat} (h : x%m=y%m) : m ∣ x-y := by
  have := Nat.mod_add_div x m
  have := Nat.mod_add_div y m
  exact ⟨x/m-y/m, by rw [Nat.mul_sub];omega⟩

-- The transfer has a fixed time even though the delays on the same line
-- cannot be bounded. No hypothesis about eventual convergence is used.
theorem arbitrary (ok : Delayed.safe a d) (v : p.check a d s b minimum)
    (os : s%2=1) (cop : Nat.Coprime 2 s) (extra cutoff : Nat) :
    ∃ t, let n := p.start.atK t
         let w := p.prior.atK t
         cutoff ≤ n ∧ 0<w ∧ w<n ∧ run n (p.depth d) = jump w ∧
         (Reaches n ↔ Reaches w) ∧ (∀ i ≤ p.depth d+extra, n ≤ run n i) ∧
         ∃ j ≤ 2*(p.depth d+extra)+1, run n j < n := by
  obtain ⟨x,hi,_,u,r,_,hold,l⟩ := continueFrom os p.start.base (p.depth d)
    p.start.base extra (cutoff+p.start.base)
  obtain ⟨_,_,_,_,_,width,_⟩ := of_decide_eq_true v
  obtain ⟨t,h⟩ := (cop.pow_left _).mul_dvd_of_dvd_of_dvd (divides u) (divides r)
  have ex : x = p.start.atK t := by rw [Line.atK,width];omega
  rw [ex] at hi hold l
  obtain ⟨_,_,_,e,_,safe,lo,lt,j⟩ := shared ok v t
  exact ⟨t,Nat.le_trans (Nat.le_add_right _ _) hi,lo,lt,e.trans j.symm,
    (transfer collatz_invariant ok v t).2.2,hold safe,l⟩

structure Branch where
  index : Line
  rise : Nat
  fall : Nat
  last : Line

def select (x i : Line) : Line := ⟨x.atK i.base,x.stride*i.stride⟩

-- Keep every bit of the parent index except the least significant one.
theorem neighbors {l r : Line}
    (h : l.stride=2 ∧ l.base<2 ∧ r.base%2 ≠ l.base ∧ r.stride%2=0) (u : Nat) :
    let t := r.atK u/2
    l.atK t/2 = t ∧ l.atK t%2 ≠ r.atK u%2 := by
  obtain ⟨s,b,k,m⟩ := h
  have mod : r.atK u % 2 = r.base % 2 := by
    rw [Line.atK,Nat.add_mod,Nat.mul_mod,m];simp
  change (l.base+l.stride*(r.atK u/2))/2 = _ ∧ (l.base+l.stride*(r.atK u/2))%2 ≠ _
  rw [s];omega

theorem selected (x i : Line) (t : Nat) : (select x i).atK t = x.atK (i.atK t) := by
  unfold select Line.atK;simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

def Branch.check (c : Branch) (p : Parent) := decide (
  c.index.stride = 2^(c.rise+c.fall) ∧ 0 < c.fall ∧
  segment (select p.junction c.index) c.last c.rise c.fall ∧
  c.last.base < (select p.start c.index).base ∧ c.last.stride ≤ (select p.start c.index).stride ∧
  (select p.start c.index).base ≤ 2*c.last.base ∧ (select p.start c.index).stride ≤ 2*c.last.stride)

def Branch.time (c : Branch) (p : Parent) (d : Nat) := p.depth d+(c.rise+c.fall)

theorem first {c : Branch} (ok : Delayed.safe a d) (v : p.check a d s b minimum)
    (good : c.check p) (t : Nat) :
    First (p.start.atK (c.index.atK t)) (c.time p d)
      (c.time p d+(height a d+p.rise+c.rise)) (c.last.atK t) := by
  obtain ⟨_,_,seg,m,n,o,q⟩ := of_decide_eq_true good
  let x := p.start.atK (c.index.atK t)
  have less : c.last.atK t < x := by
    unfold x;rw [← selected]; exact Nat.add_lt_add_of_lt_of_le m (Nat.mul_le_mul_right _ n)
  have prev : x ≤ 2*c.last.atK t := by
    unfold x;rw [← selected]
    change _ ≤ 2*(c.last.base+c.last.stride*t)
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact Nat.add_le_add o (Nat.mul_le_mul_right _ q)
  obtain ⟨pos,_,_,e,g,early,_⟩ := shared ok v (c.index.atK t)
  obtain ⟨endp,h,climb,fall⟩ := block seg t
  rw [selected,← e] at endp h climb fall
  have before : ∀ i < c.time p d, x ≤ run x i := by
    intro i hi
    by_cases small : i ≤ p.depth d
    · exact early i small
    rw [show i=p.depth d+(i-p.depth d) by omega,restart]
    by_cases j : i-p.depth d ≤ c.rise
    · exact Nat.le_trans (early _ (Nat.le_refl _)) (climb _ j)
    unfold Branch.time at hi
    exact Nat.le_trans prev (fall _ (by omega) (by omega))
  have finish : run x (c.time p d) = c.last.atK t := by
    rw [Branch.time,restart]; exact endp
  have count : height x (c.time p d)=height a d+p.rise+c.rise := by
    unfold x;rw [Branch.time,height_add,h,g]
  have ord := (ordinary x _).trans finish
  have earlyOrd := earlier x _ before
  rw [elapsed,count] at ord earlyOrd
  exact ⟨before,finish,earlyOrd,ord,by rw [← ord]; exact positive (by unfold x;omega) _,less⟩


def side (a d s b i n : Nat) :=
  1<n ∧ n%2^d=a%2^d ∧ n%s=b ∧ ∃ w, 0<w ∧ w<n ∧ run n i=jump w

def design (agree : Nat → Nat → Nat → Prop) (a d s b minimum gap : Nat) :
    Meaning (Nat × Nat) (Nat × Nat) :=
  ⟨none, fun (x,y) => ∃ i j u v r t,
    d+minimum ≤ i ∧ i+1+gap < j ∧ side a d s b i x ∧ side a d s b i y ∧
    agree x y i ∧ odd (run x i)=false ∧ odd (run y i)=true ∧
    First x (i+1) u r ∧ First y j v t, .one⟩

def reference := design (fun x y i => trace x i=trace y i)
def compiled := design (fun x y i => x%2^i=y%2^i)

theorem faithful (gap : Nat) :
    Faithful (reference a d s b minimum gap) (compiled a d s b minimum gap)
      (compiled a d s b minimum gap).problem := by
  have eq : (fun x y i => trace x i=trace y i) = (fun x y i => x%2^i=y%2^i) := by
    funext x y i; exact propext (trace_iff x y i)
  unfold reference compiled;rw [eq];exact ⟨rfl,rfl,rfl,rfl⟩

private theorem agrees (p : Parent) (d : Nat) (t : Nat)
    (e : p.start.stride=2^(p.depth d)*s) :
    p.start.atK t%2^(p.depth d)=p.start.base%2^(p.depth d) := by
  rw [Line.atK,e,Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem member (ok : Delayed.safe a d) (v : p.check a d s b minimum) (t : Nat) :
    side a d s b (p.depth d) (p.start.atK t) := by
  obtain ⟨big,u,r,e,_,_,lo,lt,j⟩ := shared ok v t
  exact ⟨big,u,r,_,lo,lt,e.trans j.symm⟩

theorem paired {l r : Branch} {gap : Nat}
    (ok : Delayed.safe a d) (v : p.check a d s b minimum)
    (lc : l.check p) (rc : r.check p)
    (timing : l.rise+l.fall=1 ∧ 1+gap<r.rise+r.fall)
    (split : (p.junction.atK l.index.base)%2=0 ∧ (p.junction.atK r.index.base)%2=1)
    (t u : Nat) :
    (compiled a d s b minimum gap).problem.valid
      (p.start.atK (l.index.atK t),p.start.atK (r.index.atK u)) := by
  obtain ⟨_,_,min,_,_,width,_⟩ := of_decide_eq_true v
  have left := first ok v lc t
  have right := first ok v rc u
  have same (c : Branch) (w : c.check p) (z : Nat) :
      run (p.start.atK (c.index.atK z)) (p.depth d)%2=p.junction.atK c.index.base%2 := by
    obtain ⟨_,_,_,e,_⟩ := shared ok v (c.index.atK z)
    obtain ⟨m,lt,_⟩ := of_decide_eq_true w
    have div : 2 ∣ c.index.stride := by
      rw [m]
      simpa using Nat.pow_dvd_pow 2 (show 1 ≤ c.rise+c.fall by omega)
    obtain ⟨j,h⟩ := div
    rw [e]
    unfold Line.atK
    rw [h,Nat.mul_assoc,Nat.mul_add,← Nat.add_assoc,
      Nat.mul_left_comm p.junction.stride 2,Nat.add_mul_mod_self_left]
  rw [Branch.time,timing.1] at left
  refine ⟨p.depth d,r.time p d,_,_,_,_,?_,?_,member ok v _,member ok v _,
    (agrees p d _ width).trans (agrees p d _ width).symm,?_,?_,left,right⟩
  · unfold Parent.depth;omega
  · unfold Branch.time;omega
  · simp [odd,same l lc t,split.1]
  · exact decide_eq_true ((same r rc u).trans split.2)

end Problema.Fork
