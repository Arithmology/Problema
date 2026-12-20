import Problema.IntegerFamily
import Problema.Arithmetic

namespace Problema

def quadratic (a b c x : Int) := a*x*x + b*x + c = 0

namespace Quadratic

def disc (a b c : Int) := b*b - 4*a*c

/-- Linear when the leading coefficient vanishes, otherwise two affine
    equations with a checked square-root certificate. -/
def reduced (a b c k x : Int) : Prop :=
  if a = 0 then b*x + c = 0
  else k*k = b*b - 4*a*c ∧ (2*a*x+b = k ∨ 2*a*x+b = -k)

theorem replay (a b c k : Int) (h : square (disc a b c) = roots (disc a b c) k) :
    quadratic a b c = reduced a b c k := by
  funext x
  by_cases ha : a = 0
  · simp [quadratic, reduced, ha]
  · simp only [quadratic, reduced, ite_eq_right ha, Arithmetic.completeSquare a b c x ha]
    exact congrFun h (2*a*x+b)

-- The two rounded candidates can coincide. Filter them with the original
-- equation to reject both inexact division and nonsquare discriminants.
private def pair (u v : Int) : Domain Int :=
  if h : u = v then Domain.ofList [u] (by simp)
  else Domain.ofList [u,v] (by simp [h])

private theorem pair_spec (u v x : Int) : (pair u v).holds x ↔ x = u ∨ x = v := by
  unfold pair
  split <;> simp_all [Domain.ofList]

private def atRoot (a b c t : Int) : Int :=
  if a = 0 then -c / b else (t-b) / (2*a)

private def checked (a b c u v : Int) :=
  (pair u v).restrict (fun x => decide (a*x*x + b*x + c = 0))

def finite (a b c : Int) : Domain Int :=
  let k := IntSpace.root (disc a b c)
  checked a b c (atRoot a b c k) (atRoot a b c (-k))

private theorem finite_exact (a b c : Int) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    quadratic a b c = (finite a b c).holds := by
  funext x
  apply propext
  simp only [finite, checked, Domain.restrict, pair_spec, decide_eq_true_eq]
  refine ⟨fun hx => ⟨?_,hx⟩,fun ht => ht.2⟩
  have eq := hx
  rw [replay a b c _ (IntSpace.root_spec _)] at eq
  by_cases ha : a = 0
  · simp only [reduced, ite_eq_left ha] at eq
    have hb : b ≠ 0 := by
      intro hb
      simp [hb] at eq
      exact h ⟨ha,hb,eq⟩
    left
    simp only [atRoot, ite_eq_left ha]
    rw [show -c = b*x by omega, Int.mul_ediv_cancel_left x hb]
  · have hn : 2*a ≠ 0 := by omega
    have inv (t : Int) (e : 2*a*x+b = t) : x = atRoot a b c t := by
      simp only [atRoot, ite_eq_right ha]
      rw [show t-b = 2*a*x by omega, Int.mul_ediv_cancel_left x hn]
    simp only [reduced, ite_eq_right ha] at eq
    exact eq.2.imp (inv _) (inv _)

def space (a b c : Int) : IntSpace :=
  if a = 0 ∧ b = 0 ∧ c = 0 then .whole
  else
    let k := IntSpace.root (disc a b c)
    let u := atRoot a b c k
    let v := atRoot a b c (-k)
    .bounded (finite a b c) (min u v) (max u v) (by
      intro x hx
      have := (pair_spec u v x).mp hx.1
      omega)

theorem exact (a b c : Int) : quadratic a b c = (space a b c).holds := by
  unfold space
  split
  · rename_i h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [quadratic,IntSpace.holds,funext_iff]
  · exact finite_exact _ _ _ (by assumption)

/-- Nonvacuous upper bounds reduce to a check on at most two values.
    The zero polynomial has no upper bound. -/
theorem upper (a b c z : Int) :
    ((∃ x, quadratic a b c x) ∧ (∀ x, quadratic a b c x → x ≤ z)) ↔
    ¬ (a = 0 ∧ b = 0 ∧ c = 0) ∧ (finite a b c).values ≠ [] ∧
      (finite a b c).values.all (fun x => decide (x ≤ z)) = true := by
  by_cases h : a = 0 ∧ b = 0 ∧ c = 0
  · obtain ⟨rfl,rfl,rfl⟩ := h
    simp [quadratic]
    exact ⟨z+1,by omega⟩
  rw [finite_exact _ _ _ h, List.all_eq_true]
  simp only [h, not_false_eq_true, true_and, decide_eq_true_eq, ← Domain.mem]
  exact and_congr_left' ⟨by rintro ⟨x,hx⟩ e; simp [e] at hx, List.exists_mem_of_ne_nil _⟩

end Quadratic
end Problema
