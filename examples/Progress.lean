import Problema.Progress
import Problema.Completion

namespace ProgressExample
open Problema Progress

-- A decision before the continuation is known.
open Direction
def prices : Prices 2 1 := fun a i =>
  if a.val = 2 then 4 else if a.val = i.val then 1 else 20

def tests : Fin 3 → Test 1 Bool
  | 0 => ⟨fun _ => false,0⟩
  | 1 => ⟨fun i => i == 1,1⟩
  | _ => ⟨fun i => i == 1,4⟩

def old (i : Fin 2) := if i.val = 0 then 9 else 12
def new (i : Fin 2) := if i.val = 0 then 6 else 7
def exactly (u : Nat) : Costs := (· = u)

theorem minimum (u) : Distance (exactly u) u :=
  distance_iff.mpr ⟨rfl,fun ⟨_,e,lt⟩ => (Nat.ne_of_lt lt) e⟩

theorem bounds (rest : Fin 2 → Costs)
    (possible : ∃ n, Via (fun i => exactly (old i)) rest n) :
    ∃ x y, Distance (Via (fun i => exactly (old i)) rest) x ∧
      Distance (Via (fun i => exactly (new i)) rest) y ∧
      3 ≤ (x : Int) - y ∧ (x : Int) - y ≤ 5 := by
  have a := fun i => minimum (old i)
  have b := fun i => minimum (new i)
  obtain ⟨x,y,hx,hy,_⟩ := ((guarantee_iff a b).mpr (Int.le_refl _) rest).realized possible
  exact ⟨x,y,hx,hy,interval a b hx hy⟩

-- One checked submission per class, plus its private proof cost. The
-- second method submits one class and pays one more for universal transfer.
def separate (xs : List Nat) (work : Nat → Costs) : Costs := fun n =>
  ∃ pay : Nat → Nat, (∀ i ∈ xs, work i (pay i)) ∧ n = xs.length + (xs.map pay).sum

def single (xs : List Nat) (work : Nat → Costs) : Costs := fun n =>
  ∃ i ∈ xs, ∃ k, work i k ∧ n = k + 2

private theorem affordable (xs : List Nat) (pay : Nat → Nat) (ne : xs ≠ []) :
    ∃ i ∈ xs, xs.length * pay i ≤ (xs.map pay).sum := by
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp (List.min_mem (show xs.map pay ≠ [] by simp [ne]))
  have bound (ys : List Nat) (sub : ∀ j ∈ ys, j ∈ xs) :
      ys.length * pay i ≤ (ys.map pay).sum := by
    induction ys with
    | nil => simp
    | cons j ys ih =>
      have le : pay i ≤ pay j := by
        rw [eq]
        exact List.min_le_of_mem (List.mem_map.mpr ⟨j,sub j (by simp),rfl⟩)
      have := ih fun k hk => sub k (List.mem_cons_of_mem _ hk)
      simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
      omega
  exact ⟨i,hi,bound xs fun _ h => h⟩

theorem factor {xs : List Nat} (ne : xs ≠ []) (work : Nat → Costs)
    {n} (h : separate xs work n) :
    ∃ m, single xs work m ∧ xs.length * (m-1) ≤ n := by
  obtain ⟨pay,ok,rfl⟩ := h
  obtain ⟨i,hi,le⟩ := affordable xs pay ne
  exact ⟨pay i+2,⟨i,hi,pay i,ok i hi,rfl⟩,by rw [show pay i+2-1=pay i+1 by omega,Nat.mul_succ]; omega⟩

theorem saving {xs : List Nat} (count : xs.length = 16) (work : Nat → Costs) :
    Saves (separate xs work) (single xs work) 14 := by
  intro n hn
  obtain ⟨m,hm,le⟩ := factor (by intro h; simp [h] at count) work hn
  rw [count] at le
  refine ⟨m,hm,?_⟩
  obtain ⟨_,_,_,_,rfl⟩ := hm
  omega

open Links (Reaches)
def conjecture := ∀ n, 0 < n → Reaches n
def resolves (i d : Nat) := ∀ t, Reaches (i + 2^d*t)

theorem sufficient (i d : Nat) (pos : 0 < i) : conjecture ↔ resolves i d := by
  let c : Completion.Class := ⟨i,d,0⟩
  rw [show conjecture ↔ ∀ n ≥ 0, c.holds n → Reaches n from
    (Completion.universal c pos 0).2]
  simp [Completion.Class.address,Completion.Class.line,c,resolves]

theorem release {xs : List Nat} {work : Nat → Costs} {n d : Nat}
    (pos : ∀ i ∈ xs, 0 < i)
    (sound : ∀ i ∈ xs, ∀ k, work i k → resolves i d)
    (done : single xs work n) : Certified (Ask.prove conjecture) () := by
  obtain ⟨i,hi,k,hk,_⟩ := done
  have proof := (sufficient i d (pos i hi)).mpr (sound i hi k hk)
  exact ⟨proof,proof⟩

-- An exact comparison for an unbounded family, even if neither side finishes.
open Collatz (run jump odd)
open Delayed (restart fall)

def x (t : Nat) := 16*t+3
def y (t : Nat) := 1024*t+227
def hit (v : Nat) : Costs := fun k => run v k = 1

private theorem four (t) :
    run (x t) 4 = 9*t+2 ∧ ∀ j < 4, 1 < run (x t) j := by
  have a : run (x t) 1 = 24*t+5 := by
    simp [run,x,jump,odd,show (16*t+3)%2=1 by omega]; omega
  have b : run (x t) 2 = 36*t+8 := by
    rw [run,a]; simp [jump,odd,show (24*t+5)%2=1 by omega]; omega
  have c : run (x t) 3 = 18*t+4 := by
    rw [run,b]; simp [jump,odd,show (36*t+8)%2=0 by omega]; omega
  constructor
  · rw [run,c]; simp [jump,odd,show (18*t+4)%2=0 by omega]; omega
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [run,x]; omega
  all_goals omega

private theorem advance {v d z : Nat} (eq : run v d = z) (early : ∀ j < d, 1 < run v j) :
    Saves (hit v) (hit z) d ∧ Saves (hit z) (hit v) (-(d : Int)) := by
  constructor
  · intro j h
    have le := Nat.le_of_not_gt fun lt => Nat.ne_of_gt (early j lt) h
    refine ⟨j-d,?_,by omega⟩
    rwa [hit,← eq,← restart,Nat.add_sub_of_le le]
  · intro j h
    exact ⟨d+j,by rwa [hit,restart,eq],by omega⟩

theorem six (t) : Saves (hit (y t)) (hit (x t)) 6 ∧ Saves (hit (x t)) (hit (y t)) (-6) := by
  have a := advance (four t).1 (four t).2
  have b := four (64*t+14)
  rw [show x (64*t+14) = y t by unfold x y; omega,
    show 9*(64*t+14)+2 = 2^6*(9*t+2) by omega] at b
  have c := advance b.1 b.2
  have d := advance (fall (9*t+2) 6).1 fun j hj => by
    have := (fall (9*t+2) 6).2.2 j hj
    omega
  exact ⟨(c.1.trans d.1).trans a.2,(a.1.trans d.2).trans c.2⟩

end ProgressExample
