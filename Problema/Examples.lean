import Problema.Core
import Problema.Limits

/- These examples use no integer-language solver or generator. -/
namespace Problema.Examples

/-- The parameter controls a whole family of two-coordinate construction tasks. -/
def split (n : Nat) (xy : Nat × Nat) := xy.1 + xy.2 = n

theorem construct (n k : Nat) (h : k ≤ n) :
    Certified (Ask.one (split n)) (k, n - k) := by
  have good : split n (k, n - k) := by simp [split]; omega
  exact ⟨⟨_,good⟩,good⟩

/-- Minimize the larger part. A local feasible pair would not suffice. -/
def balance (n : Nat) := Ask.optimize (split n) (fun xy => ↑(max xy.1 xy.2))

theorem balanced (n : Nat) :
    Certified (balance n) (n/2, n - n/2) := by
  have good : (balance n).valid (n/2, n - n/2) := by
    refine ⟨?_, ?_⟩
    · simp [split]; omega
    · rintro ⟨x,y⟩ h
      simp [split] at *
      omega
  exact ⟨⟨_,good⟩,good⟩

/-- Pointwise validity does not establish a promised uniqueness property. -/
theorem nonunique (n : Nat) (h : n > 0) : ¬ (Ask.unique (split n)).coherent := by
  rintro ⟨w,_,u⟩
  have l := u (n,0) (by simp [split])
  have r := u (0,n) (by simp [split])
  have he := congrArg Prod.fst (l.trans r.symm)
  simp at he
  omega

/-- A contradictory context gives vacuous validity but can never be released. -/
def impossible : Model Nat Unit :=
  ⟨fun n => n < 0, fun _ => True, fun _ _ => False⟩

theorem no_vacuous_release : impossible.spec.valid () ∧ ¬ Certified impossible.spec () := by
  constructor
  · intro w hw
    exact (Nat.not_lt_zero w hw).elim
  · intro h
    obtain ⟨w,hw⟩ := h.coherence.1
    exact Nat.not_lt_zero w hw

/-- A private draw of one hidden bit cannot settle a public question about both. -/
def hidden : Model Bool Bool := ⟨fun _ => True, fun _ => True, fun w a => a = w⟩

theorem no_seed_leak : hidden.spec.coherent ∧ ∀ b, ¬ hidden.spec.valid b := by
  refine ⟨⟨⟨true,trivial⟩, fun _ _ => trivial⟩, ?_⟩
  intro b h
  exact Bool.false_ne_true ((h false trivial).symm.trans (h true trivial))

/-- The answer can itself be a proof. This proof problem is about an undecidable family. -/
def limitProblem : Problem (∀ R, ¬ Limits.Recognized R
    (fun e => (Ask.all (Limits.stages R e)).valid (fun x => x = 0))) :=
  ⟨True, fun _ => True⟩

theorem diagonal_answer : Certified limitProblem Limits.validity_limit :=
  ⟨trivial,trivial⟩

end Problema.Examples
