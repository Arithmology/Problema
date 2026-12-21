import Problema.Block
import Problema.Delayed

/- Public problem contracts. The reference predicates use the original
   transition, parity and congruence questions. -/
namespace Problema.Orbit
open Ranking Block Delayed Collatz Profile Links

def decision (p : Prop) : Meaning Bool Bool :=
  ⟨none, fun b => (b = true ↔ p), .unique⟩

theorem decide_coherent (p : Prop) : (decision p).problem.coherent := by
  change ∃ b : Bool, (b = true ↔ p) ∧ ∀ z : Bool, (z = true ↔ p) → z=b
  by_cases h : p
  · exact ⟨true,iff_of_true rfl h,fun _ e => e.mpr h⟩
  exact ⟨false,iff_of_false (by decide) h,by intro z e;cases z <;> simp_all⟩

theorem translate {p q : Prop} (e : p ↔ q) :
    Faithful (decision p) (decision q) (decision q).problem := by
  rw [propext e]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Direct interpretation of a withdrawal followed by a deposit. -/
def move (es : List Edge) (x y : State) :=
  ∃ e ∈ es, e.src=x.1 ∧ e.dst=y.1 ∧ e.take ≤ x.2 ∧ y.2=x.2-e.take+e.give

def divergent (r : State → State → Prop) (s : Nat) := ∃ n, Infinite r (s,n)

theorem graph (es : List Edge) (s : Nat) :
    Faithful (decision (divergent (move es) s)) (decision (divergent (Step es) s))
      (decision (divergent (Step es) s)).problem := by
  have eq : move es = Step es := by
    funext x y
    apply propext
    constructor
    · rintro ⟨e,m,l,r,u,v⟩
      exact ⟨e,m,x.2-e.take,Prod.ext l.symm (by simp;omega),Prod.ext r.symm (by simp;omega)⟩
    rintro ⟨e,m,n,rfl,rfl⟩
    exact ⟨e,m,rfl,rfl,by simp,by simp [Nat.add_comm]⟩
  apply translate
  rw [eq]

def starts (p : Nat → Prop) : Meaning Nat (Nat → Prop) :=
  ⟨some (fun n => 0<n),p,.all⟩

theorem pattern {f : Map} {w : List Bool} (p : Proper f) (nw : 0 < w.length) :
    Faithful (starts (fun x => ∀ k, copies f w x k))
      (starts (Infinite (relation f w))) (starts (Infinite (relation f w))).problem := by
  refine ⟨rfl,?_,rfl,rfl⟩
  funext x
  exact propext (realized p nw x).symm

/-- Count odd steps in the suffix itself. The compiled condition uses
    the cumulative count relative to the prefix representative. -/
def delayedStart (a d s b k : Nat) : Meaning Nat Nat :=
  ⟨none,fun x => 1<x ∧ x%2^d=a%2^d ∧ x%s=b%s ∧ height (run x d) k=k ∧
    (∀ i ≤ d+k, x ≤ run x i) ∧ ∃ i ≤ 2*(d+k)+1, run x i < x,.one⟩

def compiled (a d s b k : Nat) : Meaning Nat Nat :=
  ⟨none,Delays a d s b k,.one⟩

theorem delay (a d s b k : Nat) :
    Faithful (delayedStart a d s b k) (compiled a d s b k)
      (compiled a d s b k).problem := by
  refine ⟨rfl,?_,rfl,rfl⟩
  funext x
  apply propext
  by_cases p : x%2^d=a%2^d
  · have eq : height x d=height a d := congrArg ones ((trace_iff ..).mpr p)
    simp [delayedStart,compiled,Delays,height_add x d k,eq]
  simp [delayedStart,compiled,Delays,p]

theorem selected {r : Series} {a d s b k e : Nat} (ok : safe a d)
    (valid : r.check a d s b k e) (time : e ≤ d+k+1) (t : Nat) :
    (compiled a d s b k).problem.valid (r.start+r.stride*t) := by
  obtain ⟨p,q,h,f⟩ := Series.correct ok valid t
  unfold Series.check at valid
  have z := of_decide_eq_true valid
  refine ⟨by omega,p,q,h,fun i l => f.1 i (by omega), d+k+e,by omega,?_⟩
  rw [f.2.1]
  exact f.2.2.2.2.2

def separate (f : Map) (x count : Nat) :=
  (List.range count).Pairwise fun i j => f.walk x i ≠ f.walk x j

theorem window (f : Map) (x count : Nat) :
    Faithful (decision (separate f x count)) (decision (((List.range count).map (f.walk x)).Nodup))
      (decision (((List.range count).map (f.walk x)).Nodup)).problem :=
  translate List.pairwise_map.symm

end Problema.Orbit
