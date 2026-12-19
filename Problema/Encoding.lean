import Problema.Logic

namespace Problema.Logic

/-- An exact code for a scoped type. No unused bit patterns, and the
    decoder is a left inverse on the admitted source values. -/
structure Code (X : Type) (n : Nat) where
  scope : X → Prop
  up : X → Bits n
  down : Bits n → X
  left : ∀ x, scope x → down (up x) = x
  right : ∀ y, up (down y) = y
  inside : ∀ y, scope (down y)

namespace Code
variable {X Y : Type} {n : Nat}

def link (c : Code X n) (p : X → Prop) (q : Bits n → Prop)
    (test : ∀ y, p (c.down y) ↔ q y) :
    Reduction (fun x => c.scope x ∧ p x) q where
  forward := c.up
  inverse := c.down
  exact x := by
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨(test _).mp (by rwa [c.left x h]), c.left x h⟩
    · rintro ⟨h, hx⟩
      exact hx ▸ And.intro (c.inside _) ((test _).mpr h)
  right y _ := c.right y

theorem select [DecidableEq X] (x : Bool) (a b : X) (ne : a ≠ b) :
    decide ((bif x then b else a) = b) = x := by
  cases x <;> simp [ne]

def last [DecidableEq X] (a b : X) (ne : a ≠ b) : Code X 1 where
  scope x := x ∈ [a,b]
  up x := (decide (x = b), ())
  down y := bif y.1 then b else a
  left x h := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [ne]
  right := by
    rintro ⟨bit, y⟩
    change Unit at y
    cases y
    exact Prod.ext (select bit a b ne) rfl
  inside := by
    rintro ⟨bit, _⟩
    cases bit <;> simp

def prepend [DecidableEq X] (a b : X) (ne : a ≠ b) (c : Code Y n) :
    Code (X × Y) (n+1) where
  scope x := x.1 ∈ [a,b] ∧ c.scope x.2
  up x := (decide (x.1 = b), c.up x.2)
  down y := ((bif y.1 then b else a), c.down y.2)
  left := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact Prod.ext ((last a b ne).left x hx) (c.left y hy)
  right := by
    rintro ⟨bit, y⟩
    exact Prod.ext (select bit a b ne) (c.right y)
  inside := by
    rintro ⟨bit, y⟩
    exact ⟨(last a b ne).inside (bit, ()), c.inside y⟩

end Code
end Problema.Logic
