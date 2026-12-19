import Problema.IntegerFamily

namespace Problema

variable {X Y Z A B : Type} {p : X → Prop} {q : Y → Prop} {r : Z → Prop}

namespace Decision

variable {s : Problem A} {t : Problem B}

/-- Preserve refutations as well as positive certificates. -/
def map (d : Decision s) (f : A → B) (back : t.coherent → s.coherent)
    (send : ∀ a, Certified s a → Certified t (f a)) : Decision t :=
  match d with
  | ⟨none, h⟩ => ⟨none, show ¬ t.coherent from fun ht => h (back ht)⟩
  | ⟨some a, h⟩ => ⟨some (f a), send a h⟩

/-- Keep the computational field reducible even across propositional equality. -/
def relabel {u : Problem A} (h : s = u) (d : Decision s) : Decision u :=
  ⟨d.value, by subst u; exact d.checked⟩

theorem coherent (d : Decision s) (h : d.value.isSome = true) : s.coherent := by
  obtain ⟨_ | a, hd⟩ := d
  · contradiction
  · exact (show Certified s a from hd).coherence

theorem yes (d : Decision s) (a : A) (h : d.value = some a) : Certified s a := by
  have ok := d.checked
  rw [h] at ok
  exact ok

theorem no (d : Decision s) (h : d.value = none) : ¬ s.coherent := by
  have ok := d.checked
  rw [h] at ok
  exact ok

theorem tied {f : X → Int} (d : Decision (Ask.optimize p f)) (x y : X)
    (h : d.value = some x) (hy : p y) (eq : f y = f x) :
    (Ask.optimize p f).valid y :=
  ⟨hy, fun z hz => eq.symm ▸ (d.yes x h).validity.2 z hz⟩

def constant (d : Decision (Ask.one p)) : Decision (Ask.optimize p (fun _ => 0)) :=
  d.map id (fun ⟨x,hx,_⟩ => ⟨x,hx⟩) fun x h =>
    let ok : (Ask.optimize p (fun _ => 0)).valid x :=
      ⟨h.validity, fun _ _ => Int.le_refl _⟩
    ⟨⟨x,ok⟩,ok⟩

def shape (d : Decision (Ask.count p)) : Decision (classifySize p) :=
  d.map cardinalShape (fun _ => trivial) fun c h => ⟨trivial,c,h.validity,rfl⟩

end Decision

/-- A bijection on feasible assignments. Neither ambient type needs to be finite. -/
structure Reduction (p : X → Prop) (q : Y → Prop) where
  forward : X → Y
  inverse : Y → X
  exact : ∀ x, p x ↔ q (forward x) ∧ inverse (forward x) = x
  right : ∀ y, q y → forward (inverse y) = y

namespace Reduction

variable (b : Reduction p q)

theorem send (x : X) (h : p x) : q (b.forward x) := ((b.exact x).mp h).1

theorem left (x : X) (h : p x) : b.inverse (b.forward x) = x := ((b.exact x).mp h).2

theorem back (y : Y) (h : q y) : p (b.inverse y) :=
  (b.exact _).mpr (by rw [b.right y h]; exact ⟨h,rfl⟩)

def symm : Reduction q p where
  forward := b.inverse
  inverse := b.forward
  exact y := by
    constructor
    · exact fun h => ⟨b.back y h, b.right y h⟩
    · rintro ⟨h, hy⟩
      exact hy ▸ b.send _ h
  right := b.left

def comp (c : Reduction q r) : Reduction p r where
  forward x := c.forward (b.forward x)
  inverse z := b.inverse (c.inverse z)
  exact x := by
    constructor
    · intro h
      exact ⟨c.send _ (b.send _ h), by rw [c.left _ (b.send _ h), b.left x h]⟩
    · rintro ⟨h, hx⟩
      exact hx ▸ b.back _ (c.back _ h)
  right z h := by rw [b.right _ (c.back z h), c.right z h]

def one (d : Decision (Ask.one p)) : Decision (Ask.one q) :=
  d.map b.forward (fun ⟨y,h⟩ => ⟨_,b.back y h⟩) fun x h =>
    let ok := b.send x h.validity
    ⟨⟨_,ok⟩,ok⟩

include b in
theorem unique_iff : (Ask.unique p).coherent ↔ (Ask.unique q).coherent := by
  constructor
  · rintro ⟨x,h,u⟩
    refine ⟨_, b.send x h, fun y hy => ?_⟩
    rw [← u _ (b.back y hy), b.right y hy]
  · rintro ⟨y,h,u⟩
    refine ⟨_, b.back y h, fun x hx => ?_⟩
    rw [← u _ (b.send x hx), b.left x hx]

def unique (d : Decision (Ask.unique p)) : Decision (Ask.unique q) :=
  d.map b.forward b.unique_iff.mpr fun x h =>
    ⟨b.unique_iff.mp h.coherence, b.send x h.validity⟩

def image (s : X → Prop) (f : X → Y) (y : Y) := ∃ x, s x ∧ f x = y

theorem image_exact : (Ask.all q).valid (image p b.forward) := by
  intro y
  constructor
  · rintro ⟨x,h,rfl⟩
    exact b.send x h
  · exact fun h => ⟨_, b.back y h, b.right y h⟩

def all : Decision (Ask.all q) :=
  ⟨some (image p b.forward), show Certified (Ask.all q) _ from ⟨trivial,b.image_exact⟩⟩

include b in
theorem transferCount (c : Option Nat) (h : (Ask.count p).valid c) : (Ask.count q).valid c := by
  have inj : ∀ {I : Type} (s : I → X), Function.Injective s → (∀ i, p (s i)) →
      Function.Injective (fun i => b.forward (s i)) := by
    intro I s hs ok i j eq
    apply hs
    have he : b.inverse (b.forward (s i)) = b.inverse (b.forward (s j)) :=
      congrArg b.inverse eq
    rwa [b.left _ (ok i), b.left _ (ok j)] at he
  cases c with
  | none =>
    obtain ⟨s,hs,ok⟩ := h
    exact ⟨_, inj s hs ok, fun i => b.send _ (ok i)⟩
  | some n =>
    obtain ⟨s,hs,spec⟩ := h
    have ok := fun i => (spec (s i)).mpr ⟨i,rfl⟩
    refine ⟨_, inj s hs ok, fun y => ⟨?_,?_⟩⟩
    · intro hy
      obtain ⟨i,hi⟩ := (spec _).mp (b.back y hy)
      exact ⟨i, (congrArg b.forward hi).trans (b.right y hy)⟩
    · rintro ⟨i,rfl⟩
      exact b.send _ (ok i)

include b in
theorem count_iff (c : Option Nat) : (Ask.count p).valid c ↔ (Ask.count q).valid c :=
  ⟨b.transferCount c, b.symm.transferCount c⟩

def count (d : Decision (Ask.count p)) : Decision (Ask.count q) :=
  d.map id (fun _ => trivial) fun c h => ⟨trivial,b.transferCount c h.validity⟩

/-- The order equivalence includes ties and rules out reversing a minimization. -/
def optimum (cost : Y → Int) (f : X → Int)
    (order : ∀ x z, cost (b.forward x) ≤ cost (b.forward z) ↔ f x ≤ f z)
    (d : Decision (Ask.optimize p f)) : Decision (Ask.optimize q cost) := by
  refine d.map b.forward ?_ ?_
  · rintro ⟨y,hy,best⟩
    refine ⟨_, b.back y hy, fun z hz => (order _ _).mp ?_⟩
    rw [b.right _ hy]
    exact best _ (b.send _ hz)
  · intro x h
    have ok : (Ask.optimize q cost).valid (b.forward x) := by
      refine ⟨b.send _ h.validity.1, fun y hy => ?_⟩
      have le := (order _ _).mpr (h.validity.2 _ (b.back y hy))
      rwa [b.right _ hy] at le
    exact ⟨⟨_,ok⟩,ok⟩

end Reduction

namespace Expr

def choose (e : Expr) : Decision (Ask.one e.holds) :=
  Decision.relabel (by rw [IntSpace.band_exact e]) (IntSpace.band e.norm).choose

def single (e : Expr) : Decision (Ask.unique e.holds) :=
  Decision.relabel (by rw [IntSpace.band_exact e]) (IntSpace.band e.norm).single

def count (e : Expr) : Decision (Ask.count e.holds) :=
  Decision.relabel (by rw [IntSpace.band_exact e]) (IntSpace.band e.norm).cardinality

def minimum (e : Expr) : Decision (Ask.optimize e.holds id) :=
  Decision.relabel (by rw [IntSpace.band_exact e]) (IntSpace.band e.norm).minimum

def maximum (e : Expr) : Decision (Ask.optimize e.holds (fun x => -x)) :=
  Decision.relabel (by rw [IntSpace.band_exact e]) (IntSpace.band e.norm).maximum

theorem image_band {e : Expr} (b : Reduction e.holds q) (s : Band) (f : Int → Y)
    (h : e.norm = s) (hf : b.forward = f) : (Ask.all q).valid (Reduction.image s.has f) := by
  rw [← hf, ← Expr.replay e s h]
  exact b.image_exact

/-- Search for a violation on the whole line, including an unbounded interval. -/
def checkBound (e : Expr) (a c : Int) : Decidable (∀ k, e.holds k → a * k ≤ c) :=
  match (e.meet (.le (-a) (-c-1))).choose with
  | ⟨some k, h⟩ => isFalse (by
      have hk : e.holds k ∧ -a * k ≤ -c-1 :=
        (show Certified (Ask.one (e.meet (.le (-a) (-c-1))).holds) k from h).validity
      intro he
      have le := he _ hk.1
      rw [Int.neg_mul] at hk
      omega)
  | ⟨none, h⟩ => isTrue (by
      intro k hk
      apply Classical.byContradiction
      intro hc
      apply (show ¬ ∃ j, e.holds j ∧ -a * j ≤ -c-1 from h)
      exact ⟨k,hk,by rw [Int.neg_mul]; omega⟩)

def checkBoth {e : Expr} {s t : Int → Prop}
    (l : Decidable (∀ k, e.holds k → s k)) (r : Decidable (∀ k, e.holds k → t k)) :
    Decidable (∀ k, e.holds k → s k ∧ t k) :=
  match l, r with
  | isTrue hl, isTrue hr => isTrue (fun k h => ⟨hl k h, hr k h⟩)
  | isFalse hl, _ => isFalse (fun h => hl fun k hk => (h k hk).1)
  | _, isFalse hr => isFalse (fun h => hr fun k hk => (h k hk).2)

def universal {e : Expr} (b : Reduction e.holds q) (claim : Y → Prop) {test : Int → Prop}
    (check : Decidable (∀ k, e.holds k → test k))
    (spec : ∀ k, test k ↔ claim (b.forward k)) :
    Decision (Ask.prove (∀ y, q y → claim y)) :=
  match check with
  | isFalse h => ⟨none, show ¬ (∀ y, q y → claim y) from
      fun ha => h fun k hk => (spec k).mpr (ha _ (b.send k hk))⟩
  | isTrue h => ⟨some (), by
      have ok : ∀ y, q y → claim y := by
        intro y hy
        have hc := (spec _).mp (h _ (b.back y hy))
        rwa [b.right _ hy] at hc
      exact (show Certified (Ask.prove _) () from ⟨ok,ok⟩)⟩

end Expr
end Problema
