/- A problem is a contract. The two judgments share a specification, never a secret seed. -/
namespace Problema

universe u v

structure Problem (A : Sort u) where
  coherent : Prop
  valid : A → Prop

/-- Unresolved is a state of evidence, never a third logical truth value. -/
inductive Judgment (claim : Prop) where
  | verified (proof : claim)
  | refuted (proof : ¬ claim)
  | unknown

theorem no_conflict {claim : Prop} (yes : claim) (no : ¬ claim) : False := no yes

/-- Two separately checkable proofs. The second does not assume the first. -/
structure Certified {A : Sort u} (p : Problem A) (a : A) : Prop where
  coherence : p.coherent
  validity : p.valid a

def Problem.accepts {A : Sort u} (p : Problem A) (a : A) : Prop :=
  p.coherent ∧ p.valid a

theorem certificate_iff {A : Sort u} {p : Problem A} {a : A} :
    Certified p a ↔ p.accepts a :=
  ⟨fun h => ⟨h.coherence, h.validity⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A visible statement may leave several interpretations of its givens open. -/
structure Model (W : Sort u) (A : Sort v) where
  given : W → Prop
  promise : W → Prop
  correct : W → A → Prop

def Model.spec {W : Sort u} {A : Sort v} (m : Model W A) : Problem A :=
  ⟨(∃ w, m.given w) ∧ (∀ w, m.given w → m.promise w),
   fun a => ∀ w, m.given w → m.correct w a⟩

theorem release_sound {W : Sort u} {A : Sort v} {m : Model W A} {a : A}
    (h : Certified m.spec a) :
    (∃ w, m.given w) ∧ (∀ w, m.given w → m.promise w ∧ m.correct w a) :=
  ⟨h.coherence.1, fun w hw => ⟨h.coherence.2 w hw, h.validity w hw⟩⟩

/-- Every Lean-definable pair of obligations embeds in a one-world model. -/
theorem represent {A : Sort u} (c : Prop) (r : A → Prop) :
    ∃ m : Model Unit A, (m.spec.coherent ↔ c) ∧ (∀ a, m.spec.valid a ↔ r a) := by
  refine ⟨⟨fun _ => True, fun _ => c, fun _ => r⟩, ?_⟩
  simp [Model.spec]

/-- A verified change of answer representation preserves the whole contract. -/
def Problem.via {A : Sort u} {B : Sort v} (p : Problem A) (decode : B → A) : Problem B :=
  ⟨p.coherent, fun b => p.valid (decode b)⟩

theorem via_iff {A : Sort u} {B : Sort v} (p : Problem A) (f : B → A) (b : B) :
    Certified (p.via f) b ↔ Certified p (f b) :=
  ⟨fun h => ⟨h.coherence, h.validity⟩, fun h => ⟨h.coherence, h.validity⟩⟩

/-- Two independent problems may be published as a single joint problem. -/
def Problem.both {A : Type u} {B : Type v} (p : Problem A) (q : Problem B) : Problem (A × B) :=
  ⟨p.coherent ∧ q.coherent, fun ab => p.valid ab.1 ∧ q.valid ab.2⟩

theorem both_iff {A : Type u} {B : Type v} (p : Problem A) (q : Problem B) (a : A) (b : B) :
    Certified (p.both q) (a,b) ↔ Certified p a ∧ Certified q b :=
  ⟨fun h => ⟨⟨h.coherence.1, h.validity.1⟩, ⟨h.coherence.2, h.validity.2⟩⟩,
   fun h => ⟨⟨h.1.coherence, h.2.coherence⟩, ⟨h.1.validity, h.2.validity⟩⟩⟩

/-- At fixed answer type and candidate, all four judgment pairs occur. -/
theorem independent (c v : Prop) :
    ∃ p : Problem Unit, (p.coherent ↔ c) ∧ (p.valid () ↔ v) :=
  ⟨⟨c, fun _ => v⟩, Iff.rfl, Iff.rfl⟩

/-- A single Boolean cannot report coherence and joint acceptance, even if the
    response type has just one value. This counts outcomes, not syntax tokens. -/
theorem one_bit_impossible (encode : Problem Unit → Bool) (c a : Bool → Prop)
    (hc : ∀ p, c (encode p) ↔ p.coherent)
    (ha : ∀ p, a (encode p) ↔ p.accepts ()) : False := by
  let p : Problem Unit := ⟨False, fun _ => False⟩
  let q : Problem Unit := ⟨True, fun _ => False⟩
  let r : Problem Unit := ⟨True, fun _ => True⟩
  have pq : encode p ≠ encode q := by
    intro he
    have := (hc q).mpr trivial
    rw [← he] at this
    exact (hc p).mp this
  have pr : encode p ≠ encode r := by
    intro he
    have := (hc r).mpr trivial
    rw [← he] at this
    exact (hc p).mp this
  have qr : encode q ≠ encode r := by
    intro he
    have := (ha r).mpr ⟨trivial,trivial⟩
    rw [← he] at this
    exact ((ha q).mp this).2
  revert pq pr qr
  cases encode p <;> cases encode q <;> cases encode r <;> simp

namespace Ask

variable {A : Type u}

def one (p : A → Prop) : Problem A := ⟨∃ x, p x, p⟩
def unique (p : A → Prop) : Problem A := ⟨∃ x, p x ∧ ∀ y, p y → y = x, p⟩
def all (p : A → Prop) : Problem (A → Prop) := ⟨True, fun s => ∀ x, s x ↔ p x⟩
def optimize (p : A → Prop) (cost : A → Int) : Problem A :=
  one (fun x => p x ∧ ∀ y, p y → cost x ≤ cost y)
def prove (claim : Prop) : Problem Unit := ⟨claim, fun _ => claim⟩

/-- Exact cardinalities use an explicit enumeration with no repeated indices.
    Infinity requires an injection of the naturals into the solution set. -/
def count (p : A → Prop) : Problem (Option Nat) :=
  ⟨True, fun n => match n with
    | none => ∃ f : Nat → A, Function.Injective f ∧ ∀ i, p (f i)
    | some k => ∃ f : Fin k → A, Function.Injective f ∧ ∀ x, p x ↔ ∃ i, f i = x⟩

inductive Shape where
  | empty | singleton | boundedMany | unbounded
  deriving Repr

def classify (p : Int → Prop) : Problem Shape :=
  ⟨True, fun s => match s with
    | .empty => ¬ ∃ x, p x
    | .singleton => (unique p).coherent
    | .boundedMany => (∃ x y, p x ∧ p y ∧ x ≠ y) ∧
        ∃ lo hi, ∀ x, p x → lo ≤ x ∧ x ≤ hi
    | .unbounded => ∀ lo hi : Int, ∃ x, p x ∧ (x < lo ∨ hi < x)⟩

theorem all_exact {p s : A → Prop} (h : Certified (all p) s) :
    (∀ x, s x → p x) ∧ (∀ x, p x → s x) :=
  ⟨fun x => (h.validity x).mp, fun x => (h.validity x).mpr⟩

theorem unique_agree {p : A → Prop} {x y : A}
    (hx : Certified (unique p) x) (hy : Certified (unique p) y) : x = y := by
  obtain ⟨a, _, h⟩ := hx.coherence
  exact (h x hx.validity).trans (h y hy.validity).symm

end Ask
end Problema
