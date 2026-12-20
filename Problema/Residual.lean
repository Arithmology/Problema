import Problema.Reformulation

namespace Problema.Counting
open Sets

def bitsEq : (m : Nat) → DecidableEq (Logic.Bits m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m+1 =>
    let _ := bitsEq m
    inferInstanceAs (DecidableEq (Bool × Logic.Bits m))

variable {X Y : Type} {p : X → Prop} {q : Y → Prop} {n : Nat}

/-- A candidate table is exhaustive only if every row is feasible, there are
    no duplicates, and its length equals the independently proved count. -/
def table (card : (Ask.count q).valid (some n)) (xs : List Y)
    (len : xs.length = n) (nd : xs.Nodup) (test : Y → Bool)
    (read : (fun y => test y = true) = q) (check : xs.all test = true) : Domain Y where
  holds := q
  values := xs
  distinct := nd
  mem y := by
    have ok : ∀ y ∈ xs, q y := by rw [← read]; exact List.all_eq_true.mp check
    refine ⟨ok y,fun h => ?_⟩
    apply Classical.byContradiction
    intro absent
    have d := List.nodup_cons.mpr ⟨absent,nd⟩
    obtain ⟨f,_,spec⟩ := card
    have sub : y :: xs ⊆ List.ofFn f := by
      intro z hz
      apply List.mem_ofFn.mpr
      apply (spec z).mp
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact ok z hz
    have := d.length_le_of_subset sub
    simp [len] at this
    omega

/-- Transport a checked reduced table without changing multiplicities. -/
def lift (b : Reduction p q) (d : Domain Y) (eq : d.holds = q) : Domain X where
  holds := p
  values := d.values.map b.inverse
  mem x := by
    simp only [List.mem_map,d.mem,eq]
    exact ⟨by rintro ⟨y,h,rfl⟩; exact b.back y h, fun h => ⟨_,b.send x h,b.left x h⟩⟩
  distinct := by
    apply List.pairwise_map.mpr
    apply d.distinct.imp_of_mem
    intro x y hx hy ne e
    have a := (d.mem x).mp hx
    have c := (d.mem y).mp hy
    rw [eq] at a c
    apply ne
    rw [← b.right _ a, e, b.right _ c]

/-- Keep the maps executable even when their type transports use proofs. -/
def link (s t : Schema) (a : Plan (Values s) (Values t))
    {p : Logic.Bits (layout s).width → Prop} {q : Logic.Bits (layout t).width → Prop}
    (src : (fun b => a.test ((layout s).decode b) = true) = p)
    (dst : (fun b => a.reduced ((layout t).decode b) = true) = q) : Reduction p q where
  forward b := (layout t).encode (a.link.forward ((layout s).decode b))
  inverse b := (layout s).encode (a.link.inverse ((layout t).decode b))
  exact := by subst p q; exact (transfer s t a rfl rfl).exact
  right := by subst p q; exact (transfer s t a rfl rfl).right

theorem best (d : Domain X) (cost : X → Int) (x : X) (h : d.holds x)
    (bound : d.values.all (fun y => decide (cost x ≤ cost y)) = true) :
    (Ask.optimize d.holds cost).valid x :=
  ⟨h, fun y hy => of_decide_eq_true (List.all_eq_true.mp bound y ((d.mem y).mpr hy))⟩

end Problema.Counting
