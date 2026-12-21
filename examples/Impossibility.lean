import Problema.Family

/- Five balanced columns. The ten editable demands are indexed by the
   unordered pairs of distinct columns. Rows may repeat. -/
namespace Impossibility
open Problema

abbrev Column := Fin 5
abbrev Pair := Fin 10
abbrev Row := Column → Bool
abbrev Table := List Row

def ends (i : Pair) : Column × Column :=
  #v[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)][i]

theorem allPairs : ∀ a b : Column, a < b ↔ ∃ i, ends i = (a,b) := by decide

def balanced (t : Table) :=
  t.length = 26 ∧ ∀ j : Column, t.countP (fun row => row j) = 13

def separates (i : Pair) (r : Row) := r (ends i).1 != r (ends i).2
def distance (t : Table) (i : Pair) := t.countP (separates i)

def fits (keep : Pair → Prop) (t : Table) :=
  balanced t ∧ ∀ i, keep i → distance t i = 16

def total (f : Pair → Nat) :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9

private theorem total_add (f g : Pair → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  dsimp only [total]
  omega

-- Check the one-row inequality for all 32 possibilities.
theorem rowBound (r : Row) : total (fun i => (separates i r).toNat) ≤ 6 := by
  have check : ∀ a b c d e : Bool,
      total (fun i => (separates i (fun j => #v[a,b,c,d,e][j])).toNat) ≤ 6 := by decide
  have eq : (fun j : Column => #v[r 0,r 1,r 2,r 3,r 4][j]) = r := by
    funext j
    have cases5 : ∀ i : Column, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases cases5 j with h|h|h|h|h <;> subst j <;> rfl
  exact eq ▸ check (r 0) (r 1) (r 2) (r 3) (r 4)

theorem capacity (t : Table) : total (distance t) ≤ 6 * t.length := by
  induction t with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    have eq : distance (r::rs) = fun i => distance rs i + (separates i r).toNat := by
      funext i
      simp only [distance,List.countP_cons]
      cases separates i r <;> simp
    rw [eq,total_add,List.length_cons,Nat.mul_succ]
    exact Nat.add_le_add ih (rowBound r)

theorem impossible : Coverage (fits (fun _ => True)) none := by
  rintro ⟨t,⟨size,_⟩,ok⟩
  have cap := capacity t
  rw [size,show distance t = fun _ => 16 from funext (fun i => ok i trivial)] at cap
  exact absurd cap (by decide)

-- Each pair gives a row with two ones. The complements give the other ten.
def both (rows : Table) : Table := rows ++ rows.map (fun r j => !(r j))

def common := both (List.ofFn fun i : Pair => fun j : Column =>
  j == (ends i).1 || j == (ends i).2)

-- For the chosen pair use both columns and one of the three others,
-- then complement. These six rows keep the chosen columns equal.
def extra (i : Pair) : Table :=
  let (a,b) := ends i
  both (((List.finRange 5).filter (fun j => j != a && j != b)).map
    (fun k j => j == a || j == b || j == k))

def repair (i : Pair) : Table := common ++ extra i

set_option maxHeartbeats 2000000 in
theorem repaired : ∀ i, balanced (repair i) ∧
    ∀ j, distance (repair i) j = if j = i then 12 else 16 := by
  unfold balanced
  decide

-- Each answer recovers one bit of the retained set, even after several deletions.
theorem observes (keep : Pair → Prop) (i : Pair) : fits keep (repair i) ↔ ¬ keep i := by
  constructor
  · intro h hi
    have := h.2 i hi
    simp [(repaired i).2] at this
  · intro hi
    refine ⟨(repaired i).1,fun j hj => ?_⟩
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [(repaired i).2,ne]

theorem essential (keep : Pair → Prop) : Coverage (fits keep) none ↔ ∀ i, keep i := by
  constructor
  · exact fun no i => Classical.byContradiction fun hi => no ⟨_,(observes keep i).mpr hi⟩
  · rintro all ⟨t,bal,h⟩
    exact impossible ⟨t,bal,fun i _ => h i (all i)⟩

-- The editable list records deleted demands. An empty list cannot work.
def deletes (w : List Pair × Table) := fits (fun j => j ∉ w.1) w.2

theorem oneDeletion (i : Pair) :
    Certified (Ask.optimize deletes (fun w => w.1.length)) ([i],repair i) := by
  have h : deletes ([i],repair i) ∧ ∀ w, deletes w → ([i].length : Int) ≤ w.1.length := by
    constructor
    · exact (observes (· ∉ [i]) i).mpr (by simp)
    · rintro ⟨_|⟨j,js⟩,t⟩ ok
      · exact (impossible ⟨t,ok.1,fun k _ => ok.2 k (by simp)⟩).elim
      · simp; omega
  exact ⟨⟨_,h⟩,h⟩

-- The realizing table determines its ten new targets. Charge the sum
-- of absolute changes, including any increases, with column totals fixed.
def changeCost (t : Table) : Nat :=
  total fun i => (16 - distance t i) + (distance t i - 16)

theorem lower (t : Table) (h : balanced t) : 4 ≤ changeCost t := by
  have cap := capacity t
  rw [h.1] at cap
  let delta := fun i => (16 - distance t i) + (distance t i - 16)
  have pay : 160 ≤ total (fun i => distance t i + delta i) := by
    have single (i) : 16 ≤ distance t i + delta i := by unfold delta; omega
    change total (fun _ => 16) ≤ _
    dsimp only [total]
    repeat' first | apply Nat.add_le_add | exact single _
  rw [total_add] at pay
  change 4 ≤ total delta
  omega

theorem fourUnits (i : Pair) : changeCost (repair i) = 4 ∧
    Certified (Ask.optimize balanced (fun t => changeCost t)) (repair i) := by
  have cost : changeCost (repair i) = 4 := by
    unfold changeCost
    rw [funext (repaired i).2]
    exact (by decide : ∀ k : Pair, total (fun j =>
      (16 - (if j = k then 12 else 16)) + ((if j = k then 12 else 16) - 16)) = 4) i
  have best : balanced (repair i) ∧
      ∀ t, balanced t → (changeCost (repair i) : Int) ≤ changeCost t :=
    ⟨(repaired i).1,fun t ht => Int.ofNat_le.mpr (cost.symm ▸ lower t ht)⟩
  exact ⟨cost,⟨⟨_,best⟩,best⟩⟩

-- The original rejects every table. A test must expose every proper relaxation.
def identifies (tests : List Table) :=
  (∀ t ∈ tests, balanced t) ∧
  ∀ keep : Pair → Prop, (∃ i, ¬ keep i) → ∃ t ∈ tests, fits keep t

theorem test_iff (is : List Pair) : identifies (is.map repair) ↔ ∀ i, i ∈ is := by
  constructor
  · intro h i
    obtain ⟨t,mt,ok⟩ := h.2 (· ≠ i) ⟨i,by simp⟩
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mt
    have e : j = i := Classical.byContradiction ((observes _ _).mp ok)
    exact e ▸ mj
  · intro all
    constructor
    · intro t mt
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mt
      exact (repaired i).1
    · rintro keep ⟨i,hi⟩
      exact ⟨_,List.mem_map.mpr ⟨i,all i,rfl⟩,(observes keep i).mpr hi⟩

theorem tenTests : Certified (Ask.optimize identifies (fun ts => ts.length))
    ((List.finRange 10).map repair) := by
  -- Any test of a single deletion must fail precisely the deleted demand.
  let label := fun t => Classical.epsilon (fun i => distance t i ≠ 16)
  have best : ∀ ts, identifies ts → 10 ≤ ts.length := by
    intro ts h
    have sub : List.finRange 10 ⊆ ts.map label := by
      intro i _
      obtain ⟨t,mt,bal,ok⟩ := h.2 (· ≠ i) ⟨i,by simp⟩
      have bad : ∃ j, distance t j ≠ 16 := by
        apply Classical.byContradiction
        exact fun no => impossible ⟨t,bal,fun j _ => Classical.byContradiction fun ne => no ⟨j,ne⟩⟩
      exact List.mem_map.mpr ⟨t,mt,Classical.byContradiction fun ne =>
        Classical.epsilon_spec bad (ok (label t) ne)⟩
    simpa using (List.nodup_finRange _).length_le_of_subset sub
  let tests := (List.finRange 10).map repair
  have win : identifies tests ∧ ∀ ts, identifies ts → (tests.length : Int) ≤ ts.length :=
    ⟨(test_iff _).mpr List.mem_finRange,fun ts h => Int.ofNat_le.mpr (by simpa [tests] using best ts h)⟩
  exact ⟨⟨_,win⟩,win⟩

end Impossibility
