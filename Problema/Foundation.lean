import Problema.Core

/- Separate the *types* of Lean's three mathematical axioms from their inhabitants.
   The translations and their inverses must work without assuming any of the three. -/
namespace Problema.Foundation

universe u

abbrev PropextLaw := type_of% (@propext)
abbrev QuotientLaw := type_of% (@Quot.sound.{u})
abbrev ChoiceLaw := type_of% (@Classical.choice.{u})

/-- Mutually entailing propositions must be interchangeable in every predicate. -/
def extensionality : Problem Unit :=
  Ask.prove (∀ p q : Prop, (p → q) → (q → p) → ∀ test : Prop → Prop, test p → test q)

theorem propext_iff : PropextLaw ↔ Certified extensionality () := by
  constructor
  · intro law
    have answer : extensionality.valid () :=
      fun p q pq qp test hp => (law ⟨pq, qp⟩) ▸ hp
    exact ⟨answer, answer⟩
  · intro answer p q h
    exact answer.validity p q h.mp h.mpr (fun z => p = z) rfl

/-- No observation of a quotient can distinguish related representatives.
    The input relation need not be an equivalence relation. -/
def quotient : Problem Unit :=
  Ask.prove (∀ (α : Sort u) (r : α → α → Prop) (x y : α), r x y →
    ∀ test : Quot r → Prop, test (Quot.mk r x) → test (Quot.mk r y))

theorem quotient_iff : QuotientLaw.{u} ↔ Certified quotient.{u} () := by
  constructor
  · intro law
    have answer : quotient.{u}.valid () :=
      fun α r x y h test hx => (law h) ▸ hx
    exact ⟨answer, answer⟩
  · intro answer α r x y h
    exact answer.validity α r x y h (fun z => Quot.mk r x = z) rfl

/-- Give any element of α. The answer's type checks membership. -/
def choice (α : Sort u) : Problem α := ⟨Nonempty α, fun _ => True⟩

/-- Retain the actual data. A mere existence proof would lose the chosen value. -/
structure Pick (α : Sort u) where
  value : α
  proof : Certified (choice α) value

abbrev Selector := (α : Sort u) → Nonempty α → Pick α

def encode (law : ChoiceLaw.{u}) : Selector.{u} :=
  fun _ h => ⟨law h, h, trivial⟩

def decode (s : Selector.{u}) : ChoiceLaw.{u} :=
  fun {α} h => (s α h).value

theorem decode_encode (law : ChoiceLaw.{u}) : @decode (encode @law) = @law := rfl
theorem encode_decode (s : Selector.{u}) : encode (@decode s) = s := rfl

/-- Use the actual Lean constants only to exhibit certified instances. -/
theorem lean_propext : Certified extensionality () := propext_iff.mp @propext

theorem lean_quotient : Certified quotient.{u} () := quotient_iff.mp @Quot.sound.{u}

theorem lean_choice (α : Sort u) (h : Nonempty α) :
    Certified (choice α) (Classical.choice h) :=
  (encode @Classical.choice.{u} α h).proof

end Problema.Foundation
