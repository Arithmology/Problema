import Problema.Core

namespace Problema

/-- An independent nonlinear backend. k is an untrusted floor-root certificate. -/
def square (n x : Int) := x * x = n

def roots (n k x : Int) := k * k = n ∧ (x = k ∨ x = -k)

theorem square_replay (n k : Int)
    (h : (n < 0 ∧ k = 0) ∨ (0 ≤ k ∧ k * k ≤ n ∧ n < (k+1) * (k+1))) :
    square n = roots n k := by
  funext x
  apply propext
  constructor
  · intro hx
    unfold square at hx
    have nonneg : 0 ≤ x * x := by rw [← Int.natAbs_mul_self]; omega
    obtain ⟨hl,hu⟩ | ⟨hk,hl,hu⟩ := h
    · omega
    have isolate (y : Int) (hy : 0 ≤ y) (hh : y*y = n) : y = k := by
      by_cases hlt : y < k
      · have := Int.mul_self_lt_mul_self hy hlt
        omega
      by_cases hgt : k+1 ≤ y
      · have := Int.mul_self_le_mul_self (by omega : 0 ≤ k+1) hgt
        omega
      omega
    by_cases hpos : 0 ≤ x
    · have he := isolate x hpos hx
      exact ⟨he ▸ hx, Or.inl he⟩
    · have hh : -x * -x = n := by rwa [Int.neg_mul_neg]
      have he := isolate (-x) (by omega) hh
      exact ⟨by rwa [← he], Or.inr (by omega)⟩
  · rintro ⟨hh,rfl | rfl⟩
    · exact hh
    · exact (Int.neg_mul_neg _ _).trans hh

end Problema
