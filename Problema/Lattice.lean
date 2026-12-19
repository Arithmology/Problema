import Problema.Reduction

/- Construct an affine retraction onto the integer solutions of a system of
   equations. There is no rank hypothesis, size limit or supplied pivot. -/
namespace Problema.Lattice

abbrev Row (n : Nat) := Fin n → Int

variable {n : Nat}

-- Materialize intermediate rows once. Returning a function at each pivot
-- would recompute the preceding eliminations for every coordinate access.
def row (v : Vector Int n) : Row n := fun i => v[i.val]

theorem row_ofFn (x : Row n) : row (Vector.ofFn x) = x := by
  funext i
  simp [row]

def zero : Row n := fun _ => 0
def blend (x y z : Row n) (k : Int) : Row n := fun i => x i + k * (y i - z i)

/-- Affinity expressed without a choice of origin or a matrix library. -/
def Affine (f : Row n → Int) : Prop :=
  ∀ x y z k, f (blend x y z k) = f x + k * (f y - f z)

structure Form (n : Nat) where
  eval : Row n → Int
  law : Affine eval

instance : CoeFun (Form n) (fun _ => Row n → Int) := ⟨Form.eval⟩

namespace Form

def const (a : Int) : Form n := ⟨fun _ => a, by intro x y z k; simp⟩
def var (i : Fin n) : Form n := ⟨fun x => x i, fun _ _ _ _ => rfl⟩
def add (f g : Form n) : Form n :=
  ⟨fun x => f x + g x, by intro x y z k; dsimp only; rw [f.law, g.law]; grind⟩
def scale (a : Int) (f : Form n) : Form n :=
  ⟨fun x => a * f x, by intro x y z k; dsimp only; rw [f.law]; grind⟩
def sub (f g : Form n) : Form n :=
  ⟨fun x => f x - g x, by intro x y z k; dsimp only; rw [f.law, g.law]; grind⟩

variable (f : Form n)

def delta (x : Row n) := f x - f zero

theorem delta_blend (x y : Row n) (k : Int) :
    f.delta (blend x y zero k) = f.delta x + k * f.delta y := by
  unfold delta
  rw [f.law]
  omega

/-- Combine two directions into one whose displacement divides both. -/
def join (x y : Row n) : Vector Int n :=
  let a := f.delta x
  let b := f.delta y
  let r := Nat.extendedGcd a.natAbs b.natAbs
  Vector.ofFn (blend (blend zero x zero (r.coeffA * a.sign)) y zero (r.coeffB * b.sign))

theorem join_dvd (x y : Row n) :
    f.delta (row (f.join x y)) ∣ f.delta x ∧ f.delta (row (f.join x y)) ∣ f.delta y := by
  have eq : f.delta (row (f.join x y)) =
      (Nat.gcd (f.delta x).natAbs (f.delta y).natAbs : Int) := by
    unfold join
    rw [row_ofFn, delta_blend, delta_blend, Int.mul_assoc, Int.mul_assoc,
        Int.sign_mul_self, Int.sign_mul_self, Nat.extendedGcd_bezout]
    rw [show f.delta zero = 0 by simp [delta], Int.zero_add]
    rw [Int.mul_comm _ (↑(f.delta x).natAbs), Int.mul_comm _ (↑(f.delta y).natAbs)]
  rw [eq, ← Int.dvd_natAbs, ← Int.dvd_natAbs (b := f.delta y)]
  exact ⟨Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _),
         Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)⟩

def unit (i : Fin n) : Row n := fun j => if i = j then 1 else 0

def direction : List (Fin n) → Vector Int n
  | [] => Vector.ofFn zero
  | i :: is =>
    let tail := direction is
    f.join (unit i) (row tail)

theorem spans (is : List (Fin n)) (x : Row n) (h : ∀ i, i ∉ is → x i = 0) :
    f.delta (row (f.direction is)) ∣ f.delta x := by
  induction is generalizing x with
  | nil =>
    have : x = zero := funext fun i => h i (by simp)
    rw [this, direction, row_ofFn]
    exact Int.dvd_refl _
  | cons i is ih =>
    let y : Row n := fun j => if i = j then 0 else x j
    have hy : ∀ j, j ∉ is → y j = 0 := by
      intro j hj
      unfold y
      split
      · rfl
      next ne => exact h j (by simp [Ne.symm ne, hj])
    have eq : blend y (unit i) zero (x i) = x := by
      funext j
      by_cases he : i = j <;> simp [blend, unit, zero, y, he]
    obtain ⟨hl, hr⟩ := f.join_dvd (unit i) (row (f.direction is))
    rw [direction, ← eq, delta_blend]
    exact Int.dvd_add (Int.dvd_trans hr (ih y hy)) (Int.dvd_mul_of_dvd_right hl)

def pivot := f.direction (List.finRange n)

theorem divides (x : Row n) : f.delta (row f.pivot) ∣ f.delta x :=
  f.spans _ x fun i hi => False.elim (hi (List.mem_finRange i))

end Form

def Flat (v : Row n → Row n) :=
  ∀ x y z k, v (blend x y z k) = blend (v x) (v y) (v z) k

structure Projection (p : Row n → Prop) where
  table : Row n → Vector Int n
  flat : Flat (fun x => row (table x))
  sound : ∀ x, p (row (table x))
  fix : ∀ x, p x → row (table x) = x

abbrev Projection.run {q : Row n → Prop} (r : Projection q) (x : Row n) :=
  row (r.table x)

inductive Fiber (p : Row n → Prop) where
  | empty (h : ¬ ∃ x, p x)
  | plane (r : Projection p)

variable {p : Row n → Prop}

def Projection.pull (r : Projection p) (e : Form n) : Form n :=
  ⟨fun x => let t := r.table x; e (row t), by
    intro x y z k
    dsimp only
    exact (congrArg e.eval (r.flat x y z k)).trans (e.law _ _ _ _)⟩

theorem Form.quotient (f : Form n) (g : Int) (h : ∀ x, g ∣ f x) :
    Affine (fun x => f x / g) := by
  intro x y z k
  dsimp only
  rw [f.law, Int.add_ediv_of_dvd_left (h x), Int.mul_ediv_assoc _ (Int.dvd_sub (h y) (h z))]
  rw [Int.sub_eq_add_neg, Int.add_ediv_of_dvd_left (h y), Int.neg_ediv_of_dvd (h z),
      Int.sub_eq_add_neg]

/-- Project onto one additional equation using a single exact division.
    Caching the two fixed endpoints avoids nesting calls to the prior map. -/
def Projection.constrain (r : Projection p) (e : Form n) :
    Fiber (fun x => p x ∧ e x = 0) :=
  let f := r.pull e
  let w := row f.pivot
  let g := f.delta w
  if h : g ∣ f zero then
    have divides (x) : g ∣ f x := by
      have hh := Int.dvd_add (f.divides x) h
      simpa only [g, w, Form.delta, Int.sub_add_cancel] using hh
    let a := r.table zero
    let b := r.table w
    let v := fun x =>
      let t := r.table x
      Vector.ofFn (blend (row t) (row a) (row b) (e (row t) / g))
    have formula (x) : row (v x) = r.run (blend x zero w (f x / g)) := by
      unfold v
      rw [row_ofFn]
      exact (r.flat x zero w _).symm
    .plane ⟨v, by
      intro x y z k
      simp only [formula]
      unfold Projection.run; rw [← r.flat]
      apply congrArg r.run
      have hq := f.quotient g divides x y z k
      dsimp only at hq
      rw [hq]
      funext i
      simp only [blend]
      grind, by
      intro x
      rw [formula]
      refine ⟨r.sound _, ?_⟩
      change f (blend x zero w (f x / g)) = 0
      rw [f.law, show f zero - f w = -g by unfold g Form.delta; omega,
          Int.mul_neg, Int.ediv_mul_cancel (divides x)]
      omega, by
      rintro x ⟨hx, he⟩
      simp only [v, row_ofFn, r.fix x hx, he, Int.zero_ediv]
      funext i
      simp [blend]⟩
  else .empty (by
    rintro ⟨x, hx, he⟩
    have hd := f.divides x
    have eq : f x = 0 := by change e (r.run x) = 0; unfold Projection.run; rwa [r.fix _ hx]
    apply h
    simpa only [g, w, Form.delta, eq, Int.zero_sub, Int.dvd_neg] using hd)

/-- The input equations are read independently as a conjunction. -/
def equations (es : List (Form n)) (x : Row n) := ∀ e ∈ es, e x = 0

def project : (es : List (Form n)) → Fiber (equations es)
  | [] => .plane ⟨Vector.ofFn, by intro x y z k; simp only [row_ofFn],
      by simp [equations], fun x _ => row_ofFn x⟩
  | e :: es => by
    have eq : equations (e :: es) = fun x => equations es x ∧ e x = 0 := by
      funext x
      simp [equations, and_comm]
    rw [eq]
    match project es with
    | .empty h => exact .empty fun ⟨x, hx, _⟩ => h ⟨x, hx⟩
    | .plane r => exact r.constrain e

/-- Geometric scope test on the equations alone. Any varying coordinate
    distinguishes all solutions. Empty and one-point sets are included. -/
def Thin (p : Row n → Prop) : Prop :=
  ∀ i : Fin n, (∃ x y, p x ∧ p y ∧ x i ≠ y i) →
    ∀ x y, p x → p y → x i = y i → x = y

def path (a b : Row n) (k : Int) := blend a b a k

structure Line (p : Row n → Prop) where
  a : Row n
  b : Row n
  region : Expr
  link : Reduction region.holds p
  points : link.forward = path a b

theorem Line.thin (s : Line p) : Thin p := by
  intro i hv x y hx hy he
  have on (z) (hz : p z) : path s.a s.b (s.link.inverse z) = z := by
    rw [← s.points, s.link.right z hz]
  have ne : s.b i - s.a i ≠ 0 := by
    rintro eq
    obtain ⟨u,v,hu,hv',diff⟩ := hv
    apply diff
    rw [← on u hu, ← on v hv']
    simp [path, blend, eq]
  have h := he
  rw [← on x hx, ← on y hy] at h
  simp only [path, blend] at h
  have hh := Int.add_left_cancel h
  have hi := Int.eq_of_mul_eq_mul_left ne
    ((Int.mul_comm _ _).trans (hh.trans (Int.mul_comm _ _)))
  exact (on x hx).symm.trans ((congrArg (path s.a s.b) hi).trans (on y hy))

private inductive Scan (f : Fin n → Form n) where
  | constant (h : ∀ i x, f i x = f i zero)
  | varying (i : Fin n) (ne : (f i).delta (row (f i).pivot) ≠ 0)

private def scan (f : Fin n → Form n) : Scan f :=
  match h : (List.finRange n).find? (fun i => (f i).delta (row (f i).pivot) != 0) with
  | some i => .varying i (by simpa using List.find?_some h)
  | none => .constant (by
    intro i x
    have hz : (f i).delta (row (f i).pivot) = 0 := by
      simpa using List.find?_eq_none.mp h i (List.mem_finRange i)
    have hd := (f i).divides x
    rw [hz, Int.zero_dvd, Form.delta] at hd
    omega)

inductive Dimension (p : Row n → Prop) where
  | line (l : Line p)
  | wide (outside : ¬ Thin p)

/-- A changing coordinate gives a primitive step. Check that the inverse
    recovers every row, or exhibit a pair that the coordinate fails to separate. -/
def Projection.axis (r : Projection p) (i : Fin n)
    (ne : (r.pull (.var i)).delta (row (r.pull (.var i)).pivot) ≠ 0) : Dimension p :=
  let f := r.pull (.var i)
  let a := r.run zero
  let b := r.run (row f.pivot)
  let g := b i - a i
  have hn : g ≠ 0 := ne
  let index := fun x : Row n => (x i - a i) / g
  have legal (k) : p (path a b k) := by
    unfold path a b
    unfold Projection.run; rw [← r.flat]
    exact r.sound _
  have left (k) : index (path a b k) = k := by
    change (a i + k * g - a i) / g = k
    rw [show a i + k * g - a i = k * g by omega, Int.mul_ediv_cancel _ hn]
  have same (x) : path a b (index (r.run x)) i = r.run x i := by
    have hd : g ∣ r.run x i - a i := f.divides x
    change a i + (r.run x i - a i) / g * g = r.run x i
    rw [Int.ediv_mul_cancel hd]
    omega
  let t : Form n := ⟨fun x => index (r.run x),
    (f.sub (.const (a i))).quotient g (fun x => f.divides x)⟩
  let err := fun j => (r.pull (.var j)).sub
    ((Form.const (a j)).add (t.scale (b j - a j)))
  have delta (j x) : err j x = r.run x j - path a b (index (r.run x)) j := by
    change r.run x j - (a j + (b j - a j) * index (r.run x)) = _
    rw [Int.mul_comm]
    rfl
  have atZero (j) : err j zero = 0 := by
    rw [delta]
    change a j - (a j + (a i - a i) / g * (b j - a j)) = 0
    simp
  match scan err with
  | .constant hc => .line ⟨a, b, .free, ⟨path a b, index,
      fun k => ⟨fun _ => ⟨legal k, left k⟩, fun _ => trivial⟩, by
        intro x hx
        funext j
        have h := hc j x
        rw [atZero, delta] at h
        unfold Projection.run at h
        rw [r.fix _ hx] at h
        omega⟩, rfl⟩
  | .varying j bad => .wide (by
    intro dim
    let x := row (err j).pivot
    have varying : ∃ u v, p u ∧ p v ∧ u i ≠ v i :=
      ⟨b, a, r.sound _, r.sound _, by intro h; exact hn (by unfold g; omega)⟩
    have he := dim i varying _ _ (legal _) (r.sound x) (same x)
    apply bad
    unfold Form.delta
    rw [atZero, delta, he]
    change r.run x j - r.run x j - 0 = 0
    omega)

def dimension (es : List (Form n)) : Dimension (equations es) :=
  match project es with
  | .empty h => .line ⟨zero, zero, .le 0 (-1), ⟨path zero zero, fun _ => 0, by
      intro k
      simp only [Expr.holds, Int.zero_mul]
      exact ⟨by omega, fun hq => False.elim (h ⟨_,hq.1⟩)⟩,
      fun y hy => False.elim (h ⟨y,hy⟩)⟩, rfl⟩
  | .plane r =>
    match scan (fun i => r.pull (.var i)) with
    | .varying i ne => r.axis i ne
    | .constant hc =>
      let a := r.run zero
      have eq (k) : path a a k = a := by funext j; simp [path, blend]
      .line ⟨a, a, .meet (.le 1 0) (.le (-1) 0), ⟨path a a, fun _ => 0, by
        intro k
        rw [eq]
        have ha : equations es a := r.sound _
        simp [Expr.holds, ha]
        omega, by
        intro y hy
        rw [eq]
        funext i
        have h : r.run y i = a i := hc i y
        unfold Projection.run at h
        rwa [r.fix y hy, eq_comm] at h⟩, rfl⟩

instance (es : List (Form n)) : Decidable (Thin (equations es)) :=
  match dimension es with
  | .line l => isTrue l.thin
  | .wide h => isFalse h

def eliminate (es : List (Form n)) (h : Thin (equations es)) : Line (equations es) :=
  match dimension es with
  | .line l => l
  | .wide bad => False.elim (bad h)

end Problema.Lattice
