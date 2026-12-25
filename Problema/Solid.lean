import Problema.Standard

namespace Problema.Solid

/- Each axis uses half-open intervals. At a cut the two traces are the
   values immediately to the left and to the right, respectively. -/
structure Span where
  lo : Rat
  hi : Rat

def bit (b : Bool) : Rat := if b then 1 else 0

def Span.hit (i : Span) (left : Bool) (x : Rat) : Bool :=
  if left then decide (i.lo < x ∧ x ≤ i.hi) else decide (i.lo ≤ x ∧ x < i.hi)

def Span.meet (i j : Span) : Span := ⟨max i.lo j.lo, min i.hi j.hi⟩

theorem Span.meet_hit (i j : Span) (l : Bool) (x : Rat) :
    (i.meet j).hit l x = (i.hit l x && j.hit l x) := by
  cases l <;> apply Bool.eq_iff_iff.mpr <;>
    simp [meet, hit, Rat.max_def, Rat.min_def] <;> grind

def Span.width (i : Span) := max (i.hi - i.lo) 0

def Span.jump (i : Span) (x : Rat) := bit (i.hit false x) - bit (i.hit true x)

theorem Span.jump_exact (i : Span) (x : Rat) :
    i.jump x = if i.lo < i.hi then
      (if x = i.lo then 1 else 0) - (if x = i.hi then 1 else 0)
    else 0 := by
  simp [jump, hit, bit]
  grind

/-- An endpoint grid. Width weights integrate cells. Unit weights count
    each distinct coordinate plane exactly once. -/
def weight (planes : Bool) (x : Rat) (xs : List Rat) : Rat :=
  if planes then (if x ∈ xs then 0 else 1) else xs.headD x - x

def tally (planes : Bool) : List Rat → (Rat → Rat) → Rat
  | [], _ => 0
  | x :: xs, f => weight planes x xs * f x + tally planes xs f

structure Linear (α : Type) where
  sum : (α → Rat) → Rat
  add (f g : α → Rat) : sum (fun x => f x + g x) = sum f + sum g
  sub (f g : α → Rat) : sum (fun x => f x - g x) = sum f - sum g
  mul (c : Rat) (f : α → Rat) : sum (fun x => c * f x) = c * sum f

theorem Linear.right (m : Linear α) (c : Rat) (f : α → Rat) :
    m.sum (fun x => f x * c) = m.sum f * c := by
  simp only [Rat.mul_comm _ c, m.mul]

def line (planes : Bool) (xs : List Rat) : Linear Rat where
  sum := tally planes xs
  add f g := by
    induction xs with
    | nil => exact (Rat.add_zero 0).symm
    | cons x xs ih =>
      rw [tally, tally, tally, ih, Rat.mul_add, Rat.add_assoc, Rat.add_assoc,
        Rat.add_left_comm (weight planes x xs * g x)]
  sub f g := by
    induction xs with
    | nil => exact Rat.sub_self.symm
    | cons x xs ih =>
      rw [tally, tally, tally, ih, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.mul_add, Rat.mul_neg, Rat.neg_add, Rat.add_assoc, Rat.add_assoc,
        Rat.add_left_comm (-(weight planes x xs * g x))]
  mul c f := by
    induction xs with
    | nil => exact (Rat.mul_zero c).symm
    | cons x xs ih =>
      rw [tally, tally, ih, Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc,
        Rat.mul_comm c (weight planes x xs)]

private theorem eq_on (xs : List Rat) (f g : Rat → Rat) (h : ∀ x ∈ xs, f x = g x) :
    tally false xs f = tally false xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tally,tally,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem lengths (x : Rat) (xs : List Rat) :
    tally false (x::xs) (fun _ => 1) = (x::xs).getLastD 0 - x := by
  induction xs generalizing x with
  | nil => simp [tally,weight]; grind
  | cons y ys ih =>
    rw [tally,ih]
    simp [weight]
    grind

private theorem ray (xs : List Rat) (a : Rat) (ha : a ∈ xs) (ord : xs.Pairwise (· ≤ ·)) :
    tally false xs (fun x => if a ≤ x then 1 else 0) = xs.getLastD 0 - a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases eq : a = x
    · subst x
      rw [← lengths]
      apply eq_on
      intro y hy
      exact ite_eq_left (by rcases List.mem_cons.mp hy with rfl|t; exact Rat.le_refl; exact first y t)
    · have h := (List.mem_cons.mp ha).resolve_left eq
      have lt : ¬ a ≤ x := fun e => eq (Rat.le_antisymm e (first a h))
      rw [tally,ite_eq_right lt,ih h tail,Rat.mul_zero,Rat.zero_add]
      cases xs <;> simp_all

def Span.fits (i : Span) (xs : List Rat) := i.lo ∈ xs ∧ i.hi ∈ xs

theorem Span.meet_fits (i j : Span) (xs : List Rat) (h : i.fits xs) (k : j.fits xs) :
    (i.meet j).fits xs := by
  simp [fits,meet,Rat.min_def,Rat.max_def] at *
  grind

theorem Span.integral (i : Span) (xs : List Rat) (h : i.fits xs) (ord : xs.Pairwise (· ≤ ·)) :
    (line false xs).sum (fun x => bit (i.hit false x)) = i.width := by
  by_cases lt : i.lo < i.hi
  · have eq : (fun x => bit (i.hit false x)) = (fun x =>
        (if i.lo ≤ x then (1 : Rat) else 0) - (if i.hi ≤ x then 1 else 0)) := by
      funext x
      simp [hit,bit]
      grind
    rw [eq,Linear.sub]
    simp only [line,ray xs _ h.1 ord,ray xs _ h.2 ord,width,Rat.max_def]
    grind
  · have eq : (fun x => bit (i.hit false x)) = (fun _ => (0 : Rat) * 1) := by
      funext x
      simp [hit,bit]
      grind
    rw [eq,Linear.mul,Rat.zero_mul]
    unfold width
    rw [Rat.max_def]
    grind

private theorem delta (a : Rat) (xs : List Rat) (f : Rat → Rat) :
    tally true xs (fun x => (if x = a then 1 else 0) * f x) = if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    rw [tally,ih]
    simp [weight]
    grind

/-- Signed common endpoints. Opposite orientations cancel a shared face. -/
def Span.pair (i j : Span) := if i.lo < i.hi then j.jump i.lo - j.jump i.hi else 0

theorem Span.interface (i j : Span) (xs : List Rat) (h : i.fits xs) :
    (line true xs).sum (fun x => i.jump x * j.jump x) = i.pair j := by
  unfold pair
  split
  next lt =>
    have submul (a b c : Rat) : (a-b)*c = a*c-b*c := by grind
    simp only [jump_exact i,lt,ite_true,submul,Linear.sub]
    simp only [line,delta,h.1,h.2,ite_true]
  next lt =>
    simp only [jump_exact i,lt,ite_false]
    rw [Linear.mul,Rat.zero_mul]

abbrev Point := Rat × Rat × Rat

inductive Axis where
  | x | y | z
  deriving DecidableEq

structure Box where
  x : Span
  y : Span
  z : Span

def Box.meet (b c : Box) : Box := ⟨b.x.meet c.x, b.y.meet c.y, b.z.meet c.z⟩

def Box.fits (b : Box) (xs : List Rat) := b.x.fits xs ∧ b.y.fits xs ∧ b.z.fits xs

theorem Box.meet_fits (b c : Box) (xs : List Rat) (h : b.fits xs) (k : c.fits xs) :
    (b.meet c).fits xs :=
  ⟨Span.meet_fits _ _ _ h.1 k.1,Span.meet_fits _ _ _ h.2.1 k.2.1,
    Span.meet_fits _ _ _ h.2.2 k.2.2⟩

def Box.hit (b : Box) (a : Option Axis) (p : Point) :=
  b.x.hit (decide (a = some .x)) p.1 && b.y.hit (decide (a = some .y)) p.2.1 && b.z.hit (decide (a = some .z)) p.2.2

private theorem bit_and (b c : Bool) : bit (b && c) = bit b * bit c := by
  cases b <;> cases c <;> simp [bit]

theorem Box.meet_hit (b c : Box) (a : Option Axis) (p : Point) :
    bit ((b.meet c).hit a p) = bit (b.hit a p) * bit (c.hit a p) := by
  simp only [meet,hit,Span.meet_hit,bit_and]
  grind

/-- The product of three independent finite sums. -/
def grid (u v w : Linear Rat) : Linear Point where
  sum f := u.sum fun x => v.sum fun y => w.sum fun z => f (x,y,z)
  add := by intros; simp only [Linear.add]
  sub := by intros; simp only [Linear.sub]
  mul := by intros; simp only [Linear.mul]

theorem separated (u v w : Linear Rat) (f g h : Rat → Rat) :
    (grid u v w).sum (fun p => f p.1 * g p.2.1 * h p.2.2) = u.sum f * v.sum g * w.sum h := by
  simp only [grid, Linear.mul, Linear.right]

def Box.volume (b : Box) := b.x.width * b.y.width * b.z.width

theorem Box.volume_exact (b : Box) (xs : List Rat) (h : b.fits xs) (ord : xs.Pairwise (· ≤ ·)) :
    (grid (line false xs) (line false xs) (line false xs)).sum
      (fun p => bit (b.hit none p)) = b.volume := by
  simp only [hit,bit_and]
  rw [volume,← b.x.integral xs h.1 ord,← b.y.integral xs h.2.1 ord,← b.z.integral xs h.2.2 ord,← separated]
  rfl

/-- Slice orthogonally to the given axis, using width on the two
    transverse directions. -/
def planes (a : Axis) (xs : List Rat) :=
  grid (line (decide (a = .x)) xs) (line (decide (a = .y)) xs) (line (decide (a = .z)) xs)

def Box.jump (b : Box) (a : Axis) (p : Point) :=
  bit (b.hit none p) - bit (b.hit (some a) p)

def Box.common (b c : Box) : Axis → Rat
  | .x => b.x.pair c.x * (b.y.meet c.y).width * (b.z.meet c.z).width
  | .y => (b.x.meet c.x).width * b.y.pair c.y * (b.z.meet c.z).width
  | .z => (b.x.meet c.x).width * (b.y.meet c.y).width * b.z.pair c.z

private theorem cross (i j : Span) (xs : List Rat) (h : i.fits xs) (k : j.fits xs)
    (ord : xs.Pairwise (· ≤ ·)) :
    (line false xs).sum (fun x => bit (i.hit false x) * bit (j.hit false x)) =
      (i.meet j).width := by
  rw [← Span.integral _ xs (i.meet_fits j xs h k) ord]
  simp only [Span.meet_hit,bit_and]

theorem Box.common_exact (b c : Box) (xs : List Rat) (h : b.fits xs) (k : c.fits xs)
    (ord : xs.Pairwise (· ≤ ·)) (a : Axis) :
    (planes a xs).sum (fun p => b.jump a p * c.jump a p) = b.common c a := by
  have x := cross b.x c.x xs h.1 k.1 ord
  have y := cross b.y c.y xs h.2.1 k.2.1 ord
  have z := cross b.z c.z xs h.2.2 k.2.2 ord
  cases a
  · rw [common,← Span.interface _ _ xs h.1,← y,← z,← separated]
    apply congrArg (planes .x xs).sum
    funext p
    simp +decide [jump,hit,Span.jump,bit_and]
    grind
  · rw [common,← Span.interface _ _ xs h.2.1,← x,← z,← separated]
    apply congrArg (planes .y xs).sum
    funext p
    simp +decide [jump,hit,Span.jump,bit_and]
    grind
  · rw [common,← Span.interface _ _ xs h.2.2,← x,← y,← separated]
    apply congrArg (planes .z xs).sum
    funext p
    simp +decide [jump,hit,Span.jump,bit_and]
    grind

inductive Op where
  | union | intersection | difference

def Op.test : Op → Bool → Bool → Bool
  | .union => (· || ·)
  | .intersection => (· && ·)
  | .difference => fun b c => b && !c

def Op.mix (op : Op) (l r both : Rat) : Rat :=
  match op with
  | .union => l + r - both
  | .intersection => both
  | .difference => l - both

theorem Op.correct (op : Op) (l r : Bool) :
    bit (op.test l r) = op.mix (bit l) (bit r) (bit l * bit r) := by
  cases op <;> cases l <;> cases r <;> simp [test, bit, mix] <;> grind

def Linear.combine (op : Op) (u v : Linear Box) : Linear Box where
  sum f := op.mix (u.sum f) (v.sum f) (u.sum fun b => v.sum fun c => f (b.meet c))
  add := by
    intro f g
    cases op <;> simp only [Op.mix, Linear.add] <;> grind
  sub := by
    intro f g
    cases op <;> simp only [Op.mix, Linear.sub] <;> grind
  mul := by
    intro c f
    cases op <;> simp only [Op.mix, Linear.mul] <;> grind

inductive Expr where
  | box (b : Box)
  | combine (op : Op) (s t : Expr)

def Expr.hit (a : Option Axis) (p : Point) : Expr → Bool
  | .box b => b.hit a p
  | .combine op s t => op.test (s.hit a p) (t.hit a p)

/-- A signed expansion acting on any box statistic. For an intersection
    each pair contributes just its coordinatewise meet. -/
def Expr.expand : Expr → Linear Box
  | .box b => ⟨fun f => f b, by intros; rfl, by intros; rfl, by intros; rfl⟩
  | .combine op s t => Linear.combine op s.expand t.expand

theorem Expr.indicator (s : Expr) (a : Option Axis) (p : Point) :
    bit (s.hit a p) = s.expand.sum (fun b => bit (b.hit a p)) := by
  induction s with
  | box => rfl
  | combine op s t hs ht =>
    simp only [hit,Op.correct,hs,ht,expand,Linear.combine,Box.meet_hit,Linear.mul,Linear.right]

theorem Expr.exchange (s : Expr) (m : Linear α) (f : α → Box → Rat) :
    m.sum (fun x => s.expand.sum (f x)) = s.expand.sum (fun b => m.sum fun x => f x b) := by
  induction s generalizing f with
  | box => rfl
  | combine op s t hs ht =>
    cases op <;> simp only [expand,Linear.combine,Op.mix,Linear.add,Linear.sub,hs,ht]

def Expr.ends : Expr → List Rat
  | .box b => [b.x.lo,b.x.hi,b.y.lo,b.y.hi,b.z.lo,b.z.hi]
  | .combine _ s t => s.ends ++ t.ends

theorem Expr.congr_on (s : Expr) (xs : List Rat) (h : s.ends ⊆ xs)
    (f g : Box → Rat) (eq : ∀ b, b.fits xs → f b = g b) :
    s.expand.sum f = s.expand.sum g := by
  induction s generalizing f g with
  | box b =>
    apply eq b
    unfold Box.fits Span.fits
    repeat' first | constructor | apply h; simp [ends]
  | combine op s t hs ht =>
    have h : s.ends ⊆ xs ∧ t.ends ⊆ xs :=
      ⟨fun _ e => h (List.mem_append_left _ e), fun _ e => h (List.mem_append_right _ e)⟩
    simp only [expand,Linear.combine]
    rw [hs h.1 f g eq,ht h.2 f g eq]
    apply congrArg
    apply hs h.1
    intro b hb
    apply ht h.2
    exact fun c hc => eq _ (b.meet_fits c xs hb hc)

/-- The reference sums the volumes of occupied grid cells. For surface
    area a rectangle contributes exactly when its two sides disagree. -/
def Expr.cells (s : Expr) (xs : List Rat) :=
  let u := line false xs
  (grid u u u).sum fun p => bit (s.hit none p)

def Expr.faces (s : Expr) (xs : List Rat) (a : Axis) :=
  (planes a xs).sum fun p => bit (s.hit none p != s.hit (some a) p)

def Expr.area (s : Expr) (xs : List Rat) := s.faces xs .x + s.faces xs .y + s.faces xs .z

def Expr.volume (s : Expr) := s.expand.sum Box.volume

def Expr.flux (s : Expr) (a : Axis) :=
  s.expand.sum fun b => s.expand.sum fun c => b.common c a

def Expr.surface (s : Expr) := s.flux .x + s.flux .y + s.flux .z

theorem Expr.cells_exact (s : Expr) (xs : List Rat) (h : s.ends ⊆ xs)
    (ord : xs.Pairwise (· ≤ ·)) : s.cells xs = s.volume := by
  simp only [cells,indicator,volume]
  rw [exchange]
  exact s.congr_on xs h _ _ (fun b hb => b.volume_exact xs hb ord)

private theorem change_square (l r : Bool) : bit (l != r) = (bit l-bit r) * (bit l-bit r) := by
  cases l <;> cases r <;> simp [bit] <;> grind

/-- Squared changes distribute into a sum over signed pairs of boxes.
    This counts exterior and cavity walls but cancels internal seams. -/
theorem Expr.faces_exact (s : Expr) (xs : List Rat) (h : s.ends ⊆ xs)
    (ord : xs.Pairwise (· ≤ ·)) (a : Axis) : s.faces xs a = s.flux a := by
  have square (p : Point) : bit (s.hit none p != s.hit (some a) p) =
      s.expand.sum fun b => s.expand.sum fun c => b.jump a p * c.jump a p := by
    simp only [change_square,Box.jump,indicator,Linear.mul,Linear.right,Linear.sub]
  simp only [faces,square,flux]
  rw [exchange]
  apply s.congr_on xs h
  intro b hb
  rw [exchange]
  exact s.congr_on xs h _ _ (fun c hc => b.common_exact c xs hb hc ord a)

/-- Both measures are unchanged by any grid refinement, even with repeated cuts. -/
theorem Expr.grid_exact (s : Expr) (xs : List Rat) (h : s.ends ⊆ xs)
    (ord : xs.Pairwise (· ≤ ·)) : s.cells xs = s.volume ∧ s.area xs = s.surface := by
  exact ⟨s.cells_exact xs h ord, by simp only [area,surface,s.faces_exact xs h ord]⟩

def Expr.cuts (s : Expr) := s.ends.mergeSort (fun a b => decide (a ≤ b))

private theorem ordered (xs : List Rat) :
    (xs.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun (x y : Rat) => decide (x ≤ y))
    (by intros; grind) (by intros; grind) xs
  simpa only [decide_eq_true_eq] using h

theorem Expr.measures (s : Expr) : s.cells s.cuts = s.volume ∧ s.area s.cuts = s.surface :=
  s.grid_exact _ (fun _ hx => List.mem_mergeSort.mpr hx) (ordered s.ends)

def Axis.back (p : Point) (d : Rat) : Axis → Point
  | .x => (p.1-d,p.2)
  | .y => (p.1,p.2.1-d,p.2.2)
  | .z => (p.1,p.2.1,p.2.2-d)

private theorem before (i : Span) (x : Rat) :
    ∃ r : Rat, 0 < r ∧ ∀ d : Rat, 0 < d → d ≤ r → i.hit false (x-d) = i.hit true x := by
  refine ⟨min (if i.lo < x then x-i.lo else 1) (if i.hi < x then x-i.hi else 1), ?_, ?_⟩
  · rw [Rat.min_def]
    grind
  · intro d pos le
    rw [Rat.min_def] at le
    simp [Span.hit]
    grind

/-- Each left trace is actual membership sufficiently close to the cut. -/
theorem Expr.trace (s : Expr) (a : Axis) (p : Point) :
    ∃ r : Rat, 0 < r ∧ ∀ d : Rat, 0 < d → d ≤ r →
      s.hit none (a.back p d) = s.hit (some a) p := by
  induction s with
  | box b =>
    cases a
    · obtain ⟨r,h,e⟩ := before b.x p.1
      exact ⟨r,h,fun d u v => by simp [hit,Box.hit,Axis.back,e d u v]⟩
    · obtain ⟨r,h,e⟩ := before b.y p.2.1
      exact ⟨r,h,fun d u v => by simp [hit,Box.hit,Axis.back,e d u v]⟩
    · obtain ⟨r,h,e⟩ := before b.z p.2.2
      exact ⟨r,h,fun d u v => by simp [hit,Box.hit,Axis.back,e d u v]⟩
  | combine op s t hs ht =>
    obtain ⟨r,hr,u⟩ := hs
    obtain ⟨w,hw,v⟩ := ht
    refine ⟨min r w, by rw [Rat.min_def]; grind, fun d hd le => ?_⟩
    rw [Rat.min_def] at le
    rw [hit,hit,u d hd (by grind),v d hd (by grind)]

/-- Equal point sets have equal measures, regardless of decomposition. -/
theorem Expr.extensional (s t : Expr) (h : ∀ p, s.hit none p = t.hit none p) :
    s.volume = t.volume ∧ s.surface = t.surface := by
  have eq (a : Option Axis) (p : Point) : s.hit a p = t.hit a p := by
    cases a with
    | none => exact h p
    | some a =>
      obtain ⟨r,hr,u⟩ := s.trace a p
      obtain ⟨w,hw,v⟩ := t.trace a p
      have pos : 0 < min r w := by rw [Rat.min_def]; grind
      rw [← u _ pos (by rw [Rat.min_def]; grind), ← v _ pos (by rw [Rat.min_def]; grind), h]
  let xs := (s.ends ++ t.ends).mergeSort (fun a b => decide (a ≤ b))
  have ord := ordered (s.ends ++ t.ends)
  obtain ⟨v,a⟩ := s.grid_exact xs (fun _ hx => List.mem_mergeSort.mpr (List.mem_append_left _ hx)) ord
  obtain ⟨w,b⟩ := t.grid_exact xs (fun _ hx => List.mem_mergeSort.mpr (List.mem_append_right _ hx)) ord
  simp only [← v,← w,← a,← b,cells,area,faces,eq,and_self]

def box (x y z u v w : Option Rat) : Option Expr := do
  return .box ⟨⟨← x, ← u⟩,⟨← y, ← v⟩,⟨← z, ← w⟩⟩

def combine (op : Op) (s t : Option Expr) : Option Expr := do
  return .combine op (← s) (← t)

def point (x y z : Option Rat) : Option Point := do return (← x, ← y, ← z)

inductive Query where
  | volume (s : Option Expr)
  | surface (s : Option Expr)
  | contains (s : Option Expr) (p : Option Point)

def Query.read : Query → Option Rat
  | .volume s => s.map fun e => e.cells e.cuts
  | .surface s => s.map fun e => e.area e.cuts
  | .contains s p => do return bit ((← s).hit none (← p))

def Query.eval : Query → Option Rat
  | .volume s => s.map Expr.volume
  | .surface s => s.map Expr.surface
  | .contains s p => do
    let x ← p
    return (← s).expand.sum (fun b => bit (b.hit none x))

theorem Query.correct (q : Query) : q.read = q.eval := by
  cases q with
  | volume s => cases s with
    | none => rfl
    | some e => exact congrArg some e.measures.1
  | surface s => cases s with
    | none => rfl
    | some e => exact congrArg some e.measures.2
  | contains s p => cases s <;> cases p <;> simp [read,eval,Expr.indicator]

def reading (qs : List Query) := qs.map Query.read

def solve (qs : List Query) := qs.map Query.eval

theorem exact (qs : List Query) : reading qs = solve qs := by
  simp only [reading,solve,show Query.read = Query.eval from funext Query.correct]

end Problema.Solid

namespace Problema.Standard.Solids

structure Input where
  queries : List Solid.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (Solid.reading i.queries) i.bound

def run (i : Input) := Rationals.solve (Fraction.domain (Solid.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Solid.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Solids
