import Problema
open Problema.Links

namespace Control

def five : Map := ⟨5,1⟩
def Success (n : Nat) := ∃ i, five.walk n i = 1

private theorem stable : Invariant five Success := by
  intro n
  have shift (i : Nat) : five.walk (five.step n) i = five.walk n (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Map.walk,ih];rfl
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i+1,(shift i).symm.trans e⟩
  rintro ⟨_|i,e⟩
  · change n = 1 at e
    subst n
    exact ⟨4,rfl⟩
  exact ⟨i,(shift i).trans e⟩

theorem least : ¬ Success 5 ∧ ∀ n, 0 < n → n < 5 → Success n := by
  let trap : List Nat := [5,13,33,83,208,104,52,26]
  have stays : trap.all (fun n => decide (five.step n ∈ trap)) := by decide
  have inside (i : Nat) : five.walk 5 i ∈ trap := by
    induction i with
    | zero => decide
    | succ i ih => exact of_decide_eq_true (List.all_eq_true.mp stays _ ih)
  constructor
  · rintro ⟨i,h⟩
    have := inside i
    rw [h] at this
    exact (by decide : 1 ∉ trap) this
  intro n lo hi
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨4,rfl⟩
  exact ⟨2,rfl⟩

-- Whatever the search strategy and resolution, it must retain 5.
theorem preserves {t : Tree} {s : Nat} (h : Report five 2 1 s t) :
    Pending s t.todo 5 := by
  apply (h.remainder _).mpr
  refine ⟨by decide,fun removed => least.1 ?_⟩
  exact method h.lemmas stable 5 (by decide) removed least.2

-- A join with itself would make every conclusion circular.
theorem self {m : Map} {l : Line} (i j : Nat) :
    ¬ (Link.mk l i l j).check m := by
  intro h
  have := Link.generalize h 0
  exact Nat.lt_irrefl _ this.2.1

-- Two independent filters, including a reverse step with no forward
-- progress on the source. Their composition has period six.
def evenRule : Page collatz 2 ⟨2,2⟩ 0 :=
  ⟨.via ⟨⟨2,2⟩,1,⟨1,1⟩,0⟩,rfl,rfl⟩

def twos : Page collatz 2 ⟨2,1⟩ 1 :=
  Page.two (l := ⟨2,1⟩) evenRule
    (show Page collatz 2 ⟨3,2⟩ 1 from ⟨.keep 3,rfl,rfl⟩)

def threes : Page collatz 3 ⟨2,1⟩ 2 :=
  Page.three (l := ⟨2,1⟩)
    (show Page collatz 3 ⟨2,3⟩ 0 from ⟨.via ⟨⟨2,3⟩,0,⟨1,2⟩,1⟩,rfl,rfl⟩)
    (show Page collatz 3 ⟨3,3⟩ 1 from ⟨.keep 3,rfl,rfl⟩)
    (show Page collatz 3 ⟨4,3⟩ 1 from ⟨.keep 4,rfl,rfl⟩)

theorem combined : (∀ n, 0 < n → Reaches n) ↔
    ∀ n, twos.Left n → threes.Left n → Reaches n := twos.collatz threes

theorem limit (start : Nat) (xs : List Nat) (nd : xs.Nodup)
    (ok : ∀ n ∈ xs, start ≤ n ∧ n < start+6 ∧ twos.Left n ∧ threes.Left n) :
    xs.length ≤ 2 := twos.bound threes (by decide) start xs nd ok

-- The surviving share of an odd-period page multiplies the old
-- density bound. Here the share is 2/3 for every positive precision d.
theorem stronger (d start : Nat) (xs : List Nat) (nd : xs.Nodup)
    (live : ∀ n ∈ xs, start ≤ n ∧ n < start+3*2^(82*d) ∧ threes.Left n ∧ Survives d n) :
    xs.length*10^d ≤ 2*2^(82*d) := threes.precision_bound rfl d start xs nd live

theorem simultaneous : (∀ n, 0 < n → Reaches n) ↔
    ∀ n, threes.Left n → (∀ d, 0 < d → Survives d n) → Reaches n :=
  threes.scales (fun d => 0 < d) (fun _ h => h)

end Control
