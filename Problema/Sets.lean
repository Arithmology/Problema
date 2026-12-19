import Problema.Logic

namespace Problema.Sets

/-- Bind a literal in the independent reading to its declared position. -/
def locate {X : Type} (xs : List X) (x : X) (i : Fin xs.length)
    (_ : xs[i] = x) := i

/-- A set is a one-column relation. Each axis is finite, possibly empty. -/
abbrev Grid (m n : Nat) := Fin m → Fin n → Bool
abbrev Schema := List (Nat × Nat)

def Values : Schema → Type
  | [] => Unit
  | (m,n)::s => Grid m n × Values s

/-- Exact, variable-width serialization. There are no unused bit patterns. -/
structure Codec (X : Type) where
  width : Nat
  encode : X → Logic.Bits width
  decode : Logic.Bits width → X
  left : ∀ x, decode (encode x) = x
  right : ∀ b, encode (decode b) = b

namespace Codec
variable {X Y : Type}

def bit (c : Codec Y) : Codec (Bool × Y) where
  width := c.width + 1
  encode x := (x.1, c.encode x.2)
  decode b := (b.1, c.decode b.2)
  left x := Prod.ext rfl (c.left x.2)
  right b := Prod.ext rfl (c.right b.2)

def vector (f : {Y : Type} → Codec Y → Codec (X × Y)) (c : Codec Y) :
    (n : Nat) → Codec ((Fin n → X) × Y)
  | 0 => {
      width := c.width
      encode x := c.encode x.2
      decode b := (Fin.elim0, c.decode b)
      left x := Prod.ext (funext fun i => Fin.elim0 i) (c.left x.2)
      right b := c.right b }
  | n+1 =>
    let t := f (vector f c n)
    { width := t.width
      encode x := t.encode (x.1 0, (fun i => x.1 i.succ), x.2)
      decode b := (Fin.cases (t.decode b).1 (t.decode b).2.1, (t.decode b).2.2)
      left x := by
        rw [t.left]
        refine Prod.ext ?_ rfl
        funext i
        cases i using Fin.cases <;> rfl
      right b := by
        have h : (Fin.cases (t.decode b).1 (t.decode b).2.1 0,
            (fun i => Fin.cases (t.decode b).1 (t.decode b).2.1 i.succ),
            (t.decode b).2.2) = t.decode b := by
          refine Prod.ext rfl ?_
          refine Prod.ext ?_ rfl
          funext i
          rfl
        rw [h, t.right] }

def link (c : Codec X) (p : X → Prop) :
    Reduction p (fun b => p (c.decode b)) where
  forward := c.encode
  inverse := c.decode
  exact x := by simp [c.left]
  right b _ := c.right b

def domain (c : Codec X) : Domain X where
  holds _ := True
  values := (Logic.space c.width (Logic.const true)).values.map c.decode
  mem x := by
    rw [List.mem_map]
    exact ⟨fun _ => trivial, fun _ => ⟨c.encode x, (Logic.space _ _).mem _ |>.mpr rfl, c.left x⟩⟩
  distinct := by
    refine List.Pairwise.map _ ?_ (Logic.space _ _).distinct
    intro a b ne eq
    apply ne
    simpa only [c.right] using congrArg c.encode eq

end Codec

def layout : (s : Schema) → Codec (Values s)
  | [] => ⟨0, id, id, fun _ => rfl, fun _ => rfl⟩
  | (m,n)::s => Codec.vector (fun c => Codec.vector Codec.bit c n) (layout s) m

/-- Counting codes and counting set assignments give the same answer,
    even for zero-dimensional schemas. -/
theorem count_iff (s : Schema) (p : Values s → Prop) (n : Option Nat) :
    (Ask.count p).valid n ↔ (Ask.count (fun b => p ((layout s).decode b))).valid n :=
  ((layout s).link p).count_iff n

variable {m n k : Nat}

def every : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | _+1, f => bif f 0 then every (fun i => f i.succ) else false

def someOf : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _+1, f => bif f 0 then true else someOf (fun i => f i.succ)

theorem every_iff (f : Fin n → Bool) : every f = true ↔ ∀ i, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Fin.forall_fin_succ]
    cases f 0 <;> simp [ih]

theorem some_iff (f : Fin n → Bool) : someOf f = true ↔ ∃ i, f i = true := by
  induction n with
  | zero => simp [someOf]
  | succ n ih =>
    rw [someOf, Fin.exists_fin_succ]
    cases f 0 <;> simp [ih]

def union (a b : Grid m n) : Grid m n := fun i j => bif a i j then true else b i j
def inter (a b : Grid m n) : Grid m n := fun i j => bif a i j then b i j else false
def compl (a : Grid m n) : Grid m n := fun i j => bif a i j then false else true
def diff (a b : Grid m n) := inter a (compl b)
def product (a : Grid m 1) (b : Grid n 1) : Grid m n :=
  fun i j => bif a i 0 then b j 0 else false
def inverse (a : Grid m n) : Grid n m := fun i j => a j i
def row (a : Grid m n) (i : Fin m) : Grid n 1 := fun j _ => a i j
def project (a : Grid m n) : Grid m 1 := fun i _ => someOf (a i)
def compose (a : Grid m n) (b : Grid n k) : Grid m k :=
  fun i j => someOf (fun t => bif a i t then b t j else false)

theorem project_iff (a : Grid m n) (i : Fin m) :
    project a i 0 = true ↔ ∃ j, a i j = true := some_iff _

theorem compose_iff (a : Grid m n) (b : Grid n k) (i : Fin m) (j : Fin k) :
    compose a b i j = true ↔ ∃ t, a i t = true ∧ b t j = true := by
  rw [compose, some_iff]
  apply exists_congr
  intro t
  cases a i t <;> simp

def subset (a b : Grid m n) : Bool :=
  every fun i => every fun j => bif a i j then b i j else true
def disjoint (a b : Grid m n) : Bool :=
  every fun i => every fun j => bif a i j then (bif b i j then false else true) else true
def equal (a b : Grid m n) : Bool :=
  every fun i => every fun j => bif a i j then b i j else (bif b i j then false else true)

theorem equal_iff (a b : Grid m n) : equal a b = true ↔ a = b := by
  simp only [equal, every_iff, funext_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  cases a i j <;> cases b i j <;> decide

theorem subset_iff (a b : Grid m n) :
    subset a b = true ↔ ∀ i j, a i j = true → b i j = true := by
  simp only [subset, every_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  cases a i j <;> simp

theorem disjoint_iff (a b : Grid m n) :
    disjoint a b = true ↔ ∀ i j, ¬ (a i j = true ∧ b i j = true) := by
  simp only [disjoint, every_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  cases a i j <;> cases b i j <;> decide

def entries (a : Grid m n) : List Bool :=
  (List.ofFn a).flatMap fun f => List.ofFn f

def size (a : Grid m n) : Nat := (entries a).count true

/-- An accumulated count avoids duplicating the remaining variables.
    The circuit can share every suffix at the same accumulated count. -/
def checkSize (test : Nat → Bool) : List Bool → Nat → Bool
  | [], t => test t
  | b::bs, t => bif b then checkSize test bs (t+1) else checkSize test bs t

theorem checkSize_eq (test : Nat → Bool) (xs : List Bool) (t : Nat) :
    checkSize test xs t = test (t + xs.count true) := by
  induction xs generalizing t with
  | nil => simp [checkSize]
  | cons b bs ih =>
    cases b <;> simp [checkSize, ih]
    congr 1
    omega

theorem cardinality (a : Grid m n) (test : Nat → Bool) :
    checkSize test (entries a) 0 = test (size a) := by
  simp [checkSize_eq, size]

def dot : List Bool → List Int → Int
  | [], _ => 0
  | b::bs, ws => (bif b then ws.headD 0 else 0) + dot bs ws.tail

theorem unit_weights (xs : List Bool) :
    dot xs (List.replicate xs.length 1) = Int.ofNat (xs.count true) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [dot, List.replicate_succ, ih] <;> omega

def define (s : Schema) (m n : Nat) (p : Values s → Bool) (f : Values s → Grid m n) :
    Reduction (fun x => p ((layout s).decode x) = true)
      (fun y => let z := (layout ((m,n)::s)).decode y
                (bif p z.2 then equal z.1 (f z.2) else false) = true) :=
  let q := fun z : Grid m n × Values s =>
    (bif p z.2 then equal z.1 (f z.2) else false) = true
  let extend : Reduction (fun x => p x = true) q :=
    { forward := fun x => (f x,x)
      inverse := Prod.snd
      exact := by intro x; simp [q, equal_iff]
      right := by
        rintro ⟨a,x⟩ h
        change (bif p x then equal a (f x) else false) = true at h
        cases p x <;> simp_all [equal_iff] }
  (((layout s).link (fun x => p x = true)).symm.comp extend).comp
    ((layout ((m,n)::s)).link q)

end Problema.Sets
