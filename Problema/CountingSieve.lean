import Problema.Standard
import Problema.Counting

namespace Problema.Counting

/- A sieve for any finite population. The only required oracle counts
   objects missing every group in a list. No independence or disjointness
   of groups is assumed. -/

variable {X G : Type}

def sieve (mass : List G → Nat) : List G → List G → Nat → Nat
  | blocked, [], t => if t = 0 then mass blocked else 0
  | blocked, g::gs, t =>
    if t > gs.length + 1 then 0 else
    sieve mass (g::blocked) gs t +
      match t with
      | 0 => 0
      | k+1 => sieve mass blocked gs k - sieve mass (g::blocked) gs k

def exactHits (p : X → Prop) (hit : X → G → Bool)
    (blocked groups : List G) (t : Nat) (x : X) :=
  (p x ∧ ∀ g ∈ blocked, hit x g = false) ∧ groups.countP (hit x) = t

/-- Inclusion-exclusion for exactly t hits. Split off misses of g.
    Among objects with one fewer hit on the remaining groups, remove
    those missing g. This difference is always a subset subtraction. -/
theorem inclusion_exclusion (p : X → Prop) (hit : X → G → Bool) (mass : List G → Nat)
    (oracle : ∀ bs, Size (fun x => p x ∧ ∀ g ∈ bs, hit x g = false) (mass bs))
    (blocked groups : List G) (t : Nat) :
    Size (exactHits p hit blocked groups t) (sieve mass blocked groups t) := by
  induction groups generalizing blocked t with
  | nil =>
    rw [sieve]
    split
    · rename_i h
      exact (oracle _).congr fun x => by simp [exactHits,h]
    · rename_i h
      exact empty fun x => by simp [exactHits,Ne.symm h]
  | cons g gs ih =>
    rw [sieve.eq_def]; dsimp only
    split
    · rename_i h
      apply empty
      rintro x ⟨_,eq⟩
      have le := List.countP_le_length (l := g::gs) (p := hit x)
      rw [eq,List.length_cons] at le
      omega
    · cases t with
      | zero =>
        apply (ih (g::blocked) 0).congr
        intro x
        cases e : hit x g <;> simp [exactHits,e]
      | succ k =>
        have yes := (ih blocked k).sub (ih (g::blocked) k)
          (fun x h => ⟨⟨h.1.1,fun b hb => h.1.2 b (by simp [hb])⟩,h.2⟩)
        refine ((ih (g::blocked) (k+1)).add yes ?_).congr ?_
        · rintro x ⟨_,a⟩ ⟨⟨_,b⟩,_⟩
          omega
        · intro x
          cases e : hit x g <;> simp [exactHits,e] <;> grind

inductive Mode where
  | words
  | injections
  deriving DecidableEq

def Mode.admits (d : Mode) (w : List Nat) := d = .injections → w.Nodup

def selection (d : Mode) (letters : Nat → Prop) (k : Nat) (w : List Nat) :=
  w.length = k ∧ (∀ x ∈ w, letters x) ∧ d.admits w

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => n * falling (n-1) k

def Mode.total (d : Mode) (n k : Nat) :=
  match d with
  | .words => n^k
  | .injections => falling n k

theorem selection_size (d : Mode) (letters : Nat → Prop) (n k : Nat) (s : Size letters n) :
    Size (selection d letters k) (d.total n k) := by
  induction k generalizing n letters with
  | zero =>
    rw [show d.total n 0 = 1 by cases d <;> rfl]
    apply single []
    intro w
    cases w <;> simp [selection,Mode.admits]
  | succ k ih =>
    let tail := fun x y => letters y ∧ (d = .injections → y ≠ x)
    let rest := if d = .injections then n-1 else n
    have size (x) (hx : letters x) : Size (tail x) rest := by
      cases d with
      | words => simpa [tail,rest]
      | injections =>
        have one : Size (fun y => y = x) 1 := single x fun _ => Iff.rfl
        simpa [tail,rest] using s.sub one (by rintro _ rfl; exact hx)
    have total : d.total n (k+1) = n * d.total rest k := by
      cases d <;> simp [Mode.total,falling,rest,Nat.pow_succ,Nat.mul_comm]
    rw [total]
    let group := fun x w => ∃ v, selection d (tail x) k v ∧ x::v = w
    have each (x) (hx : letters x) : Size (group x) (d.total rest k) :=
      (ih _ _ (size x hx)).image (List.cons x) List.tail (by simp) fun _ => Iff.rfl
    refine (uniform s group each ?_).congr ?_
    · rintro x y w ⟨a,_,rfl⟩ ⟨b,_,h⟩
      exact (List.cons.inj h).1.symm
    · intro w
      cases w with
      | nil => simp [group,selection]
      | cons x v =>
        simp only [group,List.cons.injEq,selection,List.length_cons,Nat.succ.injEq,
          List.forall_mem_cons,Mode.admits,List.nodup_cons,tail]
        grind

/-- Count distinct excluded letters in the alphabet, without iterating
    through the alphabet itself. -/
def removed (m : Nat) : List Nat → Nat
  | [] => 0
  | x::xs =>
    if x < m ∧ x ∉ xs then removed m xs + 1 else removed m xs

theorem removed_size (m : Nat) (xs : List Nat) :
    Size (fun x => x < m ∧ x ∈ xs) (removed m xs) := by
  induction xs with
  | nil => exact empty fun _ => by simp
  | cons x xs ih =>
    rw [removed]
    split
    · rename_i h
      have one : Size (fun y => y = x) 1 := single x fun _ => Iff.rfl
      refine (ih.add one ?_).congr ?_
      · rintro y hy rfl
        exact h.2 hy.2
      · intro y
        simp only [List.mem_cons]
        grind
    · apply ih.congr
      intro y
      simp only [List.mem_cons]
      grind

abbrev Groups := List (List Nat)
def hit (w g : List Nat) := w.any fun x => decide (x ∈ g)
def population (d : Mode) (m k : Nat) := selection d (· < m) k
def available (d : Mode) (m k : Nat) (bs : Groups) :=
  d.total (m - removed m bs.flatten) k

theorem available_size (d : Mode) (m k : Nat) (bs : Groups) :
    Size (fun w => population d m k w ∧ ∀ g ∈ bs, hit w g = false) (available d m k bs) := by
  have full : Size (· < m) m :=
    ⟨List.range m, List.nodup_range, fun _ => List.mem_range, List.length_range⟩
  have reduced := full.sub (removed_size m bs.flatten) (fun _ h => h.1)
  apply (selection_size d _ _ k reduced).congr
  intro w
  simp only [selection,population,hit,List.any_eq_false,decide_eq_true_eq,List.mem_flatten]
  grind

/-- Direct Cartesian enumeration for the reference semantics only. -/
def tuples (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range m).flatMap fun x => (tuples m k).map (List.cons x)

theorem tuples_distinct (m k : Nat) : (tuples m k).Nodup := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      exact List.pairwise_map.mpr (ih.imp fun ne h => ne (List.cons.inj h).2)
    · apply List.nodup_range.imp
      intro x y ne a ha b hb
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact fun h => ne (List.cons.inj h).1

theorem tuples_mem (m k : Nat) (w : List Nat) :
    w ∈ tuples m k ↔ w.length = k ∧ ∀ x ∈ w, x < m := by
  induction k generalizing w with
  | zero => cases w <;> simp [tuples]
  | succ k ih =>
    cases w <;> simp [tuples,ih] <;> grind

def enumeratedHits (d : Mode) (m k : Nat) (gs : Groups) (t : Nat) :=
  ((tuples m k).filter fun w =>
    decide ((d = .injections → w.Nodup) ∧ gs.countP (hit w) = t)).length

def countHits (d : Mode) (m k : Nat) (gs : Groups) (t : Nat) :=
  sieve (available d m k) [] gs t

theorem count_exact (d : Mode) (m k : Nat) (gs : Groups) (t : Nat) :
    enumeratedHits d m k gs t = countHits d m k gs t := by
  obtain ⟨ws,nd,mem,len⟩ := inclusion_exclusion _ _ _ (available_size d m k) [] gs t
  unfold enumeratedHits countHits
  rw [← len]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((tuples_distinct _ _).sublist List.filter_sublist) nd).mpr
  intro w
  simp [mem,tuples_mem,exactHits,population,selection,Mode.admits,and_assoc]
  grind

structure Query where
  mode : Mode
  length : Nat
  hits : Option Rat

abbrev Labels := List (List (Option Rat))

def natural (v : Option Rat) : Option Nat := do
  let r ← v
  if r.den = 1 ∧ 0 ≤ r.num then some r.num.toNat else none

def answers (count : Mode → Nat → Nat → Groups → Nat → Nat)
    (alphabet : Option Rat) (labels : Labels) (qs : List Query) : List (Option Rat) :=
  match natural alphabet, labels.mapM (List.mapM natural) with
  | some m, some gs =>
    qs.map fun q => (natural q.hits).map fun t => (count q.mode m q.length gs t : Rat)
  | _, _ => []

def reading := answers enumeratedHits
def solve := answers countHits

theorem exact (alphabet : Option Rat) (labels : Labels) (qs : List Query) :
    reading alphabet labels qs = solve alphabet labels qs := by
  have eq : enumeratedHits = countHits := by
    funext d m k gs t
    exact count_exact d m k gs t
  rw [reading,solve,eq]

end Problema.Counting

namespace Problema.Standard.Counts

structure Input where
  alphabet : Option Rat
  labels : Counting.Labels
  queries : List Counting.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (Counting.reading i.alphabet i.labels i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Counting.solve i.alphabet i.labels i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Counting.exact i.alphabet i.labels i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Counts
