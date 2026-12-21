import Problema.Composition

/- Ordered Boolean decisions. A compact proof may share both residual functions
   and their cardinality lemmas. Every skipped variable still has two values. -/
namespace Problema.Logic

def Bits : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Bits n

abbrev Env := Nat → Bool
abbrev Test := Env → Bool

def blank : Env := fun _ => false
def put (e : Env) (i : Nat) (b : Bool) : Env := fun j => if i = j then b else e j
def fill : (n : Nat) → Bits n → Env → Env
  | 0, _, e => e
  | n+1, x, e => fill n x.2 (put e n x.1)

theorem untouched (n : Nat) (x : Bits n) (e : Env) (i : Nat) (h : n ≤ i) :
    fill n x e i = e i := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [fill, ih _ _ (by omega)]
    simp [put, show n ≠ i by omega]

def const (b : Bool) : Test := fun _ => b
def mux (p a b : Test) : Test := fun e => bif p e then a e else b e
def fork (i : Nat) (l h : Test) : Test := fun e => bif e i then h e else l e

variable {i n : Nat} {p a b r l h : Test}

theorem skip (i : Nat) (p : Test) : p = fork i p p := by
  funext e
  unfold fork
  cases e i <;> rfl

theorem distribute {p₀ p₁ a₀ a₁ b₀ b₁ : Test}
    (hp : p = fork i p₀ p₁) (ha : a = fork i a₀ a₁) (hb : b = fork i b₀ b₁)
    (lo : mux p₀ a₀ b₀ = l) (hi : mux p₁ a₁ b₁ = h) (hr : r = fork i l h) :
    mux p a b = r := by
  rw [hp, ha, hb, hr, ← lo, ← hi]
  funext e
  simp only [fork, mux]
  cases e i <;> rfl

-- Use these rules at shared nodes so elaboration never needs to reduce
-- an entire branch merely to select it.
theorem selectFalse (a b : Test) : mux (const false) a b = b := rfl
theorem selectTrue (a b : Test) : mux (const true) a b = a := rfl

/-- An ordered bit test already is a single decision node. -/
theorem selectBit (i : Nat) (a b : Test) :
    mux (fork i (const false) (const true)) a b = fork i b a := by
  funext e
  unfold mux fork const
  cases e i <;> rfl

theorem same (p a : Test) : mux p a a = a := by
  funext e
  unfold mux
  cases p e <;> rfl

theorem identity (p : Test) : mux p (const true) (const false) = p := by
  funext e
  unfold mux
  cases p e <;> rfl

theorem combine {p' a' b' : Test} (hp : p = p') (ha : a = a') (hb : b = b')
    (step : mux p' a' b' = r) : mux p a b = r := by rw [hp, ha, hb, step]

/-- The total semantics expands Shannon decisions. Sharing is optional in
    the executable proof producer and never an assumption of this type. -/
inductive Tree : Nat → Type
  | leaf (value : Bool) : Tree 0
  | branch {n : Nat} (lo hi : Tree n) : Tree (n+1)

def compile : (n : Nat) → Test → Env → Tree n
  | 0, f, e => .leaf (f e)
  | n+1, f, e => .branch (compile n f (put e n false)) (compile n f (put e n true))

def Tree.eval : {n : Nat} → Tree n → Bits n → Bool
  | _, .leaf v, _ => v
  | _, .branch lo hi, x => bif x.1 then hi.eval x.2 else lo.eval x.2

def Tree.size : {n : Nat} → Tree n → Nat
  | _, .leaf v => if v then 1 else 0
  | _, .branch lo hi => lo.size + hi.size

theorem compiled (n : Nat) (p : Test) (e : Env) (x : Bits n) :
    (compile n p e).eval x = p (fill n x e) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, y⟩ := x
    cases b <;> exact ih _ _

theorem size_congr {f g : Test} (n : Nat) (e : Env)
    (eq : ∀ x, f (fill n x e) = g (fill n x e)) :
    (compile n f e).size = (compile n g e).size := by
  induction n generalizing e with
  | zero => simp [compile, show f e = g e from eq ()]
  | succ n ih =>
    simp only [compile, Tree.size]
    rw [ih (put e n false) (fun x => eq (false,x)), ih (put e n true) (fun x => eq (true,x))]

def Tree.rows : {n : Nat} → Tree n → List (Bits n)
  | _, .leaf v => if v then [()] else []
  | _, .branch lo hi => lo.rows.map (Prod.mk false) ++ hi.rows.map (Prod.mk true)

theorem Tree.length (d : Tree n) : d.rows.length = d.size := by
  induction d with
  | leaf v => cases v <;> rfl
  | branch l h il ih => simp [rows, Bits, size, il, ih]

theorem Tree.member (d : Tree n) (x : Bits n) : x ∈ d.rows ↔ d.eval x = true := by
  induction d with
  | leaf v =>
    cases v
    · exact iff_of_false (List.not_mem_nil) Bool.false_ne_true
    · exact iff_of_true (List.mem_singleton.mpr (Subsingleton.elim (α := Unit) _ _)) rfl
  | branch l h il ih =>
    obtain ⟨b, y⟩ := x
    rw [rows]
    change (b,y) ∈ (l.rows.map (Prod.mk false) ++ h.rows.map (Prod.mk true) : List (Bool × _)) ↔ _
    cases b <;> simp [eval, List.mem_map, il, ih]

theorem Tree.distinct (d : Tree n) : d.rows.Nodup := by
  induction d with
  | leaf v => cases v <;> simp [rows, Bits]
  | branch l h il ih =>
    rw [rows]
    apply List.pairwise_append.mpr
    refine ⟨List.Pairwise.map _ (fun _ _ hn eq => hn (congrArg Prod.snd eq)) il,
      List.Pairwise.map _ (fun _ _ hn eq => hn (congrArg Prod.snd eq)) ih, ?_⟩
    intro x hx y hy eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact Bool.false_ne_true (congrArg Prod.fst eq)

def holds (n : Nat) (f : Test) (x : Bits n) := f (fill n x blank) = true

def space (n : Nat) (f : Test) : Domain (Bits n) where
  holds := holds n f
  values := (compile n f blank).rows
  mem x := (Tree.member _ x).trans (by rw [compiled]; rfl)
  distinct := Tree.distinct _

def Tally (n : Nat) (f : Test) (k : Nat) := ∀ e, (compile n f e).size = k

theorem total {k : Nat} (ok : Tally n p k) : (space n p).values.length = k :=
  (Tree.length _).trans (ok blank)

theorem low (x : Bits n) (e : Env) :
    fork n l h (fill n x (put e n false)) = l (fill n x (put e n false)) := by
  unfold fork
  rw [untouched _ _ _ n (Nat.le_refl n)]
  simp [put]

theorem high (x : Bits n) (e : Env) :
    fork n l h (fill n x (put e n true)) = h (fill n x (put e n true)) := by
  unfold fork
  rw [untouched _ _ _ n (Nat.le_refl n)]
  simp [put]

theorem split {j k : Nat} (eq : p = fork n l h) (lo : Tally n l j) (hi : Tally n h k) :
    Tally (n+1) p (j+k) := by
  intro e
  simp only [compile, Tree.size, eq]
  rw [size_congr n _ (fun x => low (l := l) (h := h) x e),
      size_congr n _ (fun x => high (l := l) (h := h) x e), lo, hi]

theorem zero : Tally 0 (const false) 0 := fun _ => rfl
theorem unit : Tally 0 (const true) 1 := fun _ => rfl

theorem bit (i : Nat) : (fun e : Env => e i) = fork i (const false) (const true) :=
  (identity (fun e => e i)).symm

theorem empty (ok : Tally n p 0) : ¬ (Ask.one (holds n p)).coherent :=
  (space n p).empty (List.eq_nil_of_length_eq_zero (total ok))

theorem implies (ok : Tally n (mux p (mux a (const false) (const true)) (const false)) 0) :
    ∀ x, holds n p x → holds n a x := by
  intro x hx
  unfold holds at *
  cases he : a (fill n x blank) with
  | true => rfl
  | false =>
    apply False.elim
    apply empty ok
    exact ⟨x, by simp [holds, mux, const, hx, he]⟩

/-- Additive costs use the same order as the assignment. -/
def score : (n : Nat) → List Int → Bits n → Int
  | 0, _, _ => 0
  | n+1, w, x => (bif x.1 then w.headD 0 else 0) + score n w.tail x.2

def signed (neg : Bool) (x : Int) := bif neg then -x else x

def Bound (n : Nat) (p : Test) (w : List Int) (neg : Bool) (z : Int) :=
  ∀ x e, p (fill n x e) = true → z ≤ signed neg (score n w x)

variable {w : List Int} {neg : Bool} {z u v : Int}

theorem bottom (w : List Int) (neg : Bool) : Bound 0 (const true) w neg 0 := by
  intro x e _
  cases neg <;> simp [score, signed]

theorem impossible (n : Nat) (w : List Int) (neg : Bool) (z : Int) :
    Bound n (const false) w neg z := by
  intro x e hx
  exact False.elim (Bool.false_ne_true hx)

theorem bound (eq : p = fork n l h)
    (lo : Bound n l w.tail neg u) (hi : Bound n h w.tail neg v)
    (left : z ≤ u) (right : z ≤ signed neg (w.headD 0) + v) :
    Bound (n+1) p w neg z := by
  rintro ⟨b,y⟩ e he
  rw [eq] at he
  change fork n l h (fill n y (put e n b)) = true at he
  cases b
  · rw [low] at he
    have := lo y _ he
    simp [score]
    exact Int.le_trans left this
  · rw [high] at he
    have := hi y _ he
    simp [score]
    cases neg <;> simp [signed] at * <;> omega

theorem optimum (ok : Bound n p w neg z) (x : Bits n) (hx : holds n p x)
    (attains : signed neg (score n w x) = z) :
    (Ask.optimize (holds n p) (fun y => signed neg (score n w y))).valid x := by
  refine ⟨hx, fun y hy => ?_⟩
  change signed neg (score n w x) ≤ signed neg (score n w y)
  rw [attains]
  exact ok y blank hy

theorem notSingle {k : Nat} (ok : Tally n p k) (ne : k ≠ 1) :
    ¬ (Ask.unique (holds n p)).coherent :=
  fun hc => ne ((total ok).symm.trans ((space n p).unique_iff.mp hc))

theorem shape {k : Nat} (ok : Tally n p k) (s : Ask.Shape)
    (eq : cardinalShape (some k) = s) : (classifySize (holds n p)).valid s :=
  ⟨some k, (space n p).count k (total ok), eq⟩

theorem all {q : Test} (n : Nat) (eq : p = q) :
    (Ask.all (holds n p)).valid (holds n q) := by
  subst q
  exact fun _ => Iff.rfl

/-- A helper bit is completely determined. Extension and projection preserve
    every model in both directions, including the empty and singleton cases. -/
def define {X : Type} (p f : X → Bool) :
    Reduction (fun x => p x = true)
      (fun y : Bool × X =>
        (bif p y.2 then (bif y.1 then f y.2 else (bif f y.2 then false else true))
         else false) = true) where
  forward x := (f x, x)
  inverse := Prod.snd
  exact x := by cases p x <;> cases f x <;> simp
  right := by
    rintro ⟨b, x⟩ h
    cases b <;> cases hp : p x <;> cases hf : f x <;> simp_all

/-- Reassociation of the top-level conjunction is checked against the
    original gates. Scheduling may change their order, never their meaning. -/
def conjunction : List Test → Test
  | [] => const true
  | [p] => p
  | p :: q :: ps => mux p (conjunction (q :: ps)) (const false)

private theorem conjunction_cons (x : Test) (xs : List Test) :
    conjunction (x :: xs) = mux x (conjunction xs) (const false) := by
  cases xs with
  | nil => exact (identity x).symm
  | cons => rfl

-- Every selection removes its gate from the remainder. Even a bad
-- selection can only pull out a neutral gate, never drop a constraint.
private def pull : Nat → List Test → Test × List Test
  | _, [] => (const true, [])
  | 0, x :: xs => (x,xs)
  | k+1, x :: xs => let t := pull k xs; (t.1,x :: t.2)

private theorem pull_eq (xs : List Test) (i : Nat) :
    conjunction xs = mux (pull i xs).1 (conjunction (pull i xs).2) (const false) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => exact conjunction_cons x xs
    | succ k =>
      change conjunction (x :: xs) =
        mux (pull k xs).1 (conjunction (x :: (pull k xs).2)) (const false)
      rw [conjunction_cons, ih k, conjunction_cons]
      funext e
      unfold mux
      cases x e <;> cases (pull k xs).1 e <;> rfl

def arrange (xs : List Test) : List Nat → List Test
  | [] => xs
  | i :: is => let t := pull i xs; t.1 :: arrange t.2 is

theorem schedule (xs : List Test) (order : List Nat) :
    conjunction xs = conjunction (arrange xs order) := by
  induction order generalizing xs with
  | nil => rfl
  | cons i is ih =>
    change conjunction xs = conjunction ((pull i xs).1 :: arrange (pull i xs).2 is)
    rw [conjunction_cons, ← ih, pull_eq xs i]

/-- A coordinate change is checked on all assignments, including both
    inverse laws. Enumeration and optimization still refer to the public bits. -/
structure Order (n : Nat) where
  forward : Bits n → Bits n
  inverse : Bits n → Bits n
  left : ∀ x, inverse (forward x) = x
  right : ∀ y, forward (inverse y) = y

private def readBits : (m : Nat) → Env → Bits m
  | 0, _ => ()
  | m+1, e => (e m, readBits m e)

private theorem read_fill (m : Nat) (x : Bits m) (e : Env) :
    readBits m (fill m x e) = x := by
  induction m generalizing e with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ m ih =>
    rw [readBits,fill,untouched _ _ _ _ (Nat.le_refl m),ih]
    simp [put]
    rfl

private theorem fill_eq (m : Nat) (x : Bits m) (e e' : Env)
    (same : ∀ i, m ≤ i → e i = e' i) : fill m x e = fill m x e' := by
  induction m generalizing e e' with
  | zero => exact funext fun i => same i (Nat.zero_le i)
  | succ m ih =>
    rw [fill,fill]
    apply ih
    intro i hi
    by_cases h : m = i
    · simp [put,h]
    · simp [put,h,same i (by omega)]

def Order.rename (o : Order n) (p : Test) : Test :=
  fun e => p (fill n (o.inverse (readBits n e)) e)

theorem Order.agree (o : Order n) (eq : o.rename p = r) (x : Bits n) (e : Env) :
    p (fill n x e) = r (fill n (o.forward x) e) := by
  rw [← eq,rename,read_fill,o.left]
  exact congrArg p (fill_eq n x _ _ fun i hi => (untouched _ _ _ i hi).symm)

theorem Order.tally (o : Order n) {k : Nat}
    (eq : ∀ x e, p (fill n x e) = r (fill n (o.forward x) e))
    (ok : Tally n r k) : Tally n p k := by
  intro e
  let a := compile n p e
  let b := compile n r e
  have inj : Function.Injective o.forward :=
    fun {x y} h => (o.left x).symm.trans ((congrArg o.inverse h).trans (o.left y))
  have perm : (a.rows.map o.forward).Perm b.rows := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.map o.forward (fun _ _ h e => h (inj e)) a.distinct) b.distinct).mpr
    intro y
    rw [List.mem_map,Tree.member]
    simp only [a,b,Tree.member,compiled,eq]
    constructor
    · rintro ⟨x,h,rfl⟩; exact h
    · intro h
      exact ⟨o.inverse y,by rw [o.right]; exact h,o.right _⟩
  have h := perm.length_eq
  rw [List.length_map,Tree.length,Tree.length] at h
  exact h.trans (ok e)

theorem Order.bound (o : Order n) (w' : List Int)
    (eq : ∀ x e, p (fill n x e) = r (fill n (o.forward x) e))
    (cost : ∀ x, score n w x = score n w' (o.forward x))
    (ok : Bound n r w' neg z) : Bound n p w neg z := by
  intro x e h
  rw [cost]
  exact ok _ e ((eq x e).symm ▸ h)

end Problema.Logic
