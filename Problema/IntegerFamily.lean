import Problema.Family

namespace Problema

/-- All unbounded predicates of the integer language are rays or the whole line.
    Keep the endpoints so no truncation is needed for an infinite case. -/
inductive IntSpace where
  | interval (lo hi : Int)
  | bounded (d : Domain Int) (lo hi : Int) (bounds : ∀ x, d.holds x → lo ≤ x ∧ x ≤ hi)
  | above (lo : Int)
  | below (hi : Int)
  | whole

namespace IntSpace

def holds : IntSpace → Int → Prop
  | .interval l h => fun x => l ≤ x ∧ x ≤ h
  | .bounded d _ _ _ => d.holds
  | .above lo => (lo ≤ ·)
  | .below hi => (· ≤ hi)
  | .whole => fun _ => True

def band : Band → IntSpace
  | ⟨some l, some h⟩ => .interval l h
  | ⟨some l, none⟩ => .above l
  | ⟨none, some h⟩ => .below h
  | ⟨none, none⟩ => .whole

theorem band_exact (e : Expr) : e.holds = (band e.norm).holds := by
  funext x
  apply propext
  rw [← e.exact]
  generalize e.norm = b
  obtain ⟨l,h⟩ := b
  cases l <;> cases h <;> simp [Band.has, band, holds]

def root (n : Int) : Int := (n.toNat.sqrt : Int)

theorem root_spec (n : Int) : square n = roots n (root n) := by
  apply square_replay
  by_cases hn : n < 0
  · left
    exact ⟨hn, by rw [root, Int.toNat_of_nonpos (by omega)]; decide⟩
  right
  have h := Nat.sqrt_le n.toNat
  have u := Nat.lt_succ_sqrt n.toNat
  unfold root
  rw [← Int.natCast_mul, ← Int.natCast_succ, ← Int.natCast_mul]
  omega

/-- Only the two possible roots need inspection, with zero listed once. -/
def candidates (k : Int) : Domain Int :=
  if h : k = 0 then Domain.ofList [0] (by simp)
  else Domain.ofList [-k,k] (by simp; omega)

theorem candidates_exact (k x : Int) :
    (candidates k).holds x ↔ x = k ∨ x = -k := by
  unfold candidates
  split <;> simp [Domain.ofList] <;> omega

def squares (n : Int) : IntSpace :=
  let k := root n
  .bounded ((candidates k).restrict (fun _ => decide (k * k = n))) (-k) k (by
    intro x hx
    have h := (candidates_exact k x).mp hx.1
    have hk : 0 ≤ k := Int.natCast_nonneg _
    omega)

theorem squares_exact (n : Int) : square n = (squares n).holds := by
  rw [root_spec]
  funext x
  simp [squares, holds, Domain.restrict, candidates_exact, roots, and_comm]

/-- The nonnegative root is attainable exactly for a perfect square, and is
    then the greatest solution. This excludes empty-set proofs for every bound. -/
theorem square_upper (n b : Int) :
    ((∃ x, square n x) ∧ (∀ x, square n x → x ≤ b)) ↔
    root n * root n = n ∧ root n ≤ b := by
  rw [root_spec]
  have hk : 0 ≤ root n := Int.natCast_nonneg _
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨hx.1, h _ ⟨hx.1, Or.inl rfl⟩⟩
  · rintro ⟨eq, le⟩
    refine ⟨⟨root n, eq, Or.inl rfl⟩, ?_⟩
    rintro x ⟨_, rfl | rfl⟩ <;> omega

/-- A nonempty band with an upper bound must have an attainable last point. -/
theorem band_upper (e : Expr) (b : Int) :
    ((∃ x, e.holds x) ∧ (∀ x, e.holds x → x ≤ b)) ↔
    ∃ h, e.norm.hi = some h ∧ e.norm.has h ∧ h ≤ b := by
  simp only [← e.exact]
  generalize e.norm = s
  obtain ⟨l, _ | h⟩ := s
  · simp only [Band.has, and_true]
    constructor
    · rintro ⟨⟨x, hx⟩, upper⟩
      have := upper (max x (b+1)) (by cases l <;> simp_all <;> omega)
      omega
    · rintro ⟨_, h, _⟩
      contradiction
  · simp only [Band.has, Option.some.injEq]
    constructor
    · rintro ⟨⟨x, hx, le⟩, upper⟩
      refine ⟨h, rfl, ?_, upper h ?_⟩ <;> cases l <;> simp_all <;> omega
    · rintro ⟨_, rfl, hit, le⟩
      exact ⟨⟨_, hit⟩, fun _ hx => Int.le_trans hx.2 le⟩

def choose : (s : IntSpace) → Decision (Ask.one s.holds)
  | .interval l h =>
    if he : l ≤ h then
      ⟨some l, show Certified (Ask.one (fun x => l ≤ x ∧ x ≤ h)) l from
        ⟨⟨l, Int.le_refl l, he⟩, Int.le_refl l, he⟩⟩
    else ⟨none, show ¬ ∃ x, l ≤ x ∧ x ≤ h from by omega⟩
  | .bounded d _ _ _ => d.choose
  | .above l => ⟨some l, by change Certified (Ask.one (l ≤ ·)) l; exact ⟨⟨l, Int.le_refl l⟩, Int.le_refl l⟩⟩
  | .below h => ⟨some h, by change Certified (Ask.one (· ≤ h)) h; exact ⟨⟨h, Int.le_refl h⟩, Int.le_refl h⟩⟩
  | .whole => ⟨some 0, by exact (show Certified (Ask.one (fun _ : Int => True)) 0 from
      ⟨⟨0, trivial⟩, trivial⟩)⟩

def single : (s : IntSpace) → Decision (Ask.unique s.holds)
  | .interval l h =>
    if he : l = h then
      ⟨some l, show Certified (Ask.unique (fun x => l ≤ x ∧ x ≤ h)) l from
        ⟨⟨l, by omega, fun _ _ => by omega⟩, Int.le_refl l, Int.le_of_eq he⟩⟩
    else ⟨none, by
      change ¬ ∃ x, (l ≤ x ∧ x ≤ h) ∧ ∀ y, l ≤ y ∧ y ≤ h → y = x
      rintro ⟨x, hx, only⟩
      have := only l (by omega)
      have := only h (by omega)
      omega⟩
  | .bounded d _ _ _ => d.single
  | .above l => ⟨none, Evidence.two (p := (l ≤ ·)) l (l+1) (by omega)⟩
  | .below h => ⟨none, Evidence.two (p := (· ≤ h)) h (h-1) (by omega)⟩
  | .whole => ⟨none, Evidence.two (p := fun _ => True) 0 1 (by decide)⟩

def enumerate (s : IntSpace) : Decision (Ask.all s.holds) :=
  ⟨some s.holds, show Certified (Ask.all s.holds) s.holds from ⟨trivial, fun _ => Iff.rfl⟩⟩

def cardinality : (s : IntSpace) → Decision (Ask.count s.holds)
  | .interval l h =>
    ⟨some (some (h - l + 1).toNat), show Certified (Ask.count (fun x => l ≤ x ∧ x ≤ h)) _ from
      ⟨trivial, Evidence.enumerate l _ (fun x => by omega)⟩⟩
  | .bounded d _ _ _ => d.cardinality
  | .above l => ⟨some none, show Certified (Ask.count (l ≤ ·)) none from
      ⟨trivial, Evidence.ray l (fun _ h => h)⟩⟩
  | .below h => ⟨some none, show Certified (Ask.count (· ≤ h)) none from
      ⟨trivial, Evidence.reverseRay h (fun _ hx => hx)⟩⟩
  | .whole => ⟨some none, show Certified (Ask.count (fun _ : Int => True)) none from
      ⟨trivial, Evidence.ray 0 (fun _ _ => trivial)⟩⟩

def minimum : (s : IntSpace) → Decision (Ask.optimize s.holds id)
  | .interval l h =>
    if he : l ≤ h then
      have ok : (Ask.optimize (fun x => l ≤ x ∧ x ≤ h) id).valid l :=
        ⟨⟨Int.le_refl l, he⟩, fun _ hx => hx.1⟩
      ⟨some l, show Certified (Ask.optimize _ _) l from ⟨⟨l, ok⟩, ok⟩⟩
    else ⟨none, (Domain.interval l h).no_optimum id (by
      simp [Domain.interval, Int.toNat_of_nonpos (show h-l+1 ≤ 0 by omega)])⟩
  | .bounded d _ _ _ => d.optimum id
  | .above l => ⟨some l, by
      change Certified (Ask.optimize (l ≤ ·) id) l
      have h : (Ask.optimize (l ≤ ·) id).valid l := ⟨by omega, fun _ he => he⟩
      exact ⟨⟨l, h⟩, h⟩⟩
  | .below h => ⟨none, Evidence.no_optimum (p := (· ≤ h)) (f := id)
      (fun x hx => ⟨x - 1, by omega, by simp; omega⟩)⟩
  | .whole => ⟨none, Evidence.no_optimum (p := fun _ => True) (f := id)
      (fun x _ => ⟨x - 1, trivial, by simp; omega⟩)⟩

def maximum : (s : IntSpace) → Decision (Ask.optimize s.holds (fun x => -x))
  | .interval l h =>
    if he : l ≤ h then
      have ok : (Ask.optimize (fun x => l ≤ x ∧ x ≤ h) (fun x => -x)).valid h :=
        ⟨⟨he, Int.le_refl h⟩, fun _ hx => Int.neg_le_neg hx.2⟩
      ⟨some h, show Certified (Ask.optimize _ _) h from ⟨⟨h, ok⟩, ok⟩⟩
    else ⟨none, (Domain.interval l h).no_optimum (fun x => -x) (by
      simp [Domain.interval, Int.toNat_of_nonpos (show h-l+1 ≤ 0 by omega)])⟩
  | .bounded d _ _ _ => d.optimum (fun x => -x)
  | .below h => ⟨some h, by
      change Certified (Ask.optimize (· ≤ h) (fun x => -x)) h
      have hh : (Ask.optimize (· ≤ h) (fun x => -x)).valid h := ⟨by omega, fun _ he => Int.neg_le_neg he⟩
      exact ⟨⟨h, hh⟩, hh⟩⟩
  | .above l => ⟨none, Evidence.no_optimum (p := (l ≤ ·)) (f := fun x => -x)
      (fun x hx => ⟨x + 1, by omega, by omega⟩)⟩
  | .whole => ⟨none, Evidence.no_optimum (p := fun _ => True) (f := fun x => -x)
      (fun x _ => ⟨x + 1, trivial, by omega⟩)⟩

def upper (b : Int) : (s : IntSpace) → Decision (Ask.prove (∀ x, s.holds x → x ≤ b))
  | .interval l h =>
    if he : h < l ∨ h ≤ b then
      have ok : ∀ x, (l ≤ x ∧ x ≤ h) → x ≤ b := by intro x hx; omega
      ⟨some (), show Certified (Ask.prove _) () from ⟨ok, ok⟩⟩
    else ⟨none, show ¬ (∀ x, (l ≤ x ∧ x ≤ h) → x ≤ b) from
      fun ok => by have := ok h (by omega); omega⟩
  | .bounded d _ _ _ => by
    have h := d.checkAll (fun x => decide (x ≤ b))
    simp only [decide_eq_true_eq] at h
    exact h
  | .below h =>
    if he : h ≤ b then
      have ok : ∀ x, x ≤ h → x ≤ b := fun _ hx => Int.le_trans hx he
      ⟨some (), show Certified (Ask.prove _) () from ⟨ok, ok⟩⟩
    else ⟨none, show ¬ (∀ x, x ≤ h → x ≤ b) from fun ok => he (ok h (by omega))⟩
  | .above l => ⟨none, show ¬ (∀ x, l ≤ x → x ≤ b) from
      fun ok => by have := ok (max l (b+1)) (by omega); omega⟩
  | .whole => ⟨none, show ¬ (∀ x : Int, True → x ≤ b) from
      fun ok => by have := ok (b+1) trivial; omega⟩

def shape : (s : IntSpace) → Decision (Ask.classify s.holds)
  | .interval l h =>
    if he : h < l then
      ⟨some .empty, show Certified (Ask.classify (fun x => l ≤ x ∧ x ≤ h)) .empty from
        ⟨trivial, show ¬ ∃ x, l ≤ x ∧ x ≤ h from by omega⟩⟩
    else if hs : h = l then
      ⟨some .singleton, show Certified (Ask.classify (fun x => l ≤ x ∧ x ≤ h)) .singleton from
        ⟨trivial, ⟨l, by omega, fun _ _ => by omega⟩⟩⟩
    else
      ⟨some .boundedMany, show Certified (Ask.classify (fun x => l ≤ x ∧ x ≤ h)) .boundedMany from
        ⟨trivial, ⟨l, h, by omega⟩, l, h, fun _ hx => hx⟩⟩
  | .bounded d l h bounds =>
    ⟨d.shape.value, by
      have ok := d.shape.checked
      cases he : d.shape.value with
      | none => rw [he] at ok; exact ok
      | some a =>
        rw [he] at ok
        change Certified (Domain.classify d.holds) a at ok
        change Certified (Ask.classify d.holds) a
        refine ⟨trivial, ?_⟩
        cases a with
        | empty | singleton => exact ok.validity
        | boundedMany => exact ⟨ok.validity, l, h, bounds⟩
        | unbounded => exact False.elim ok.validity⟩
  | .above l => ⟨some .unbounded, show Certified (Ask.classify (l ≤ ·)) .unbounded from
      ⟨trivial, Evidence.escape l (fun _ hx => hx)⟩⟩
  | .below h => ⟨some .unbounded, show Certified (Ask.classify (· ≤ h)) .unbounded from
      ⟨trivial, Evidence.reverseEscape h (fun _ hx => hx)⟩⟩
  | .whole => ⟨some .unbounded, show Certified (Ask.classify (fun _ => True)) .unbounded from
      ⟨trivial, Evidence.escape 0 (fun _ _ => trivial)⟩⟩

end IntSpace
end Problema
