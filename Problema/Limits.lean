import Problema.Core

namespace Problema.Limits

/-- R e x t means that program e halts on x at step t.
    No particular machine encoding or uniqueness of halting times is needed. -/
abbrev Runs := Nat → Nat → Nat → Prop

variable (R : Runs)

def halts (e x : Nat) := ∃ t, R e x t

/-- A permanent zero and one positive index for every halting time on self-input. -/
def stages (e : Nat) : Nat → Prop
  | 0 => True
  | t + 1 => R e e t

theorem unique_iff (e : Nat) :
    (Ask.unique (stages R e)).coherent ↔ ¬ halts R e e := by
  constructor
  · rintro ⟨w, _, u⟩ ⟨t, ht⟩
    have h₀ := u 0 trivial
    have h₁ := u (t+1) ht
    omega
  · intro hn
    refine ⟨0, trivial, ?_⟩
    rintro (_ | t) h
    · rfl
    · exact (hn ⟨t,h⟩).elim

theorem all_iff (e : Nat) :
    (Ask.all (stages R e)).valid (fun x => x = 0) ↔ ¬ halts R e e := by
  constructor
  · rintro h ⟨t, ht⟩
    have := (h (t+1)).mpr ht
    omega
  · intro hn
    rintro (_ | t)
    · exact iff_of_true rfl trivial
    · exact iff_of_false (Nat.succ_ne_zero _) (fun h => hn ⟨t,h⟩)

/-- The only computational premise is that a recognizer has an index.
    A total decider also recognizes its yes-instances by looping on "no". -/
def Recognized (p : Nat → Prop) : Prop := ∃ d, ∀ e, halts R d e ↔ p e

theorem diagonal {p : Nat → Prop} (hp : ∀ e, p e ↔ ¬ halts R e e) :
    ¬ Recognized R p := by
  rintro ⟨d,h⟩
  have bad := (h d).trans (hp d)
  have hn : ¬ halts R d d := fun x => bad.mp x x
  exact hn (bad.mpr hn)

theorem coherence_limit :
    ¬ Recognized R (fun e => (Ask.unique (stages R e)).coherent) :=
  diagonal R (unique_iff R)

theorem validity_limit :
    ¬ Recognized R (fun e => (Ask.all (stages R e)).valid (fun x => x = 0)) :=
  diagonal R (all_iff R)

/-- For finite certificates, search enumerates the yes-instances. If its machine is in R,
    no sound checker can also have a certificate for every true non-halting claim. -/
theorem certificate_limit (accept : Nat → Nat → Prop)
    (enumerable : Recognized R (fun e => ∃ c, accept e c))
    (sound : ∀ e c, accept e c → ¬ halts R e e) :
    ¬ (∀ e, ¬ halts R e e → ∃ c, accept e c) := by
  intro complete
  apply diagonal R (p := fun e => ∃ c, accept e c) _ enumerable
  intro e
  exact ⟨fun ⟨c,h⟩ => sound e c h, complete e⟩

end Problema.Limits
