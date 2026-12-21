import Problema.Standard

namespace Problema.Subspace

abbrev Vec (n : Nat) := Vector Rat n
abbrev Rows (n : Nat) := List (Vec n)
variable {n : Nat}

def zero : Vec n := Vector.replicate n 0
def axpy (a : Rat) (x y : Vec n) : Vec n :=
  Vector.ofFn fun i => a * x[i.val] + y[i.val]
def sub (x y : Vec n) : Vec n := axpy (-1) y x

/-- Least rational linear subspace containing the generators. -/
inductive Span (s : Rows n) : Vec n → Prop where
  | zero : Span s zero
  | gen {x} : x ∈ s → Span s x
  | add {x y} (a : Rat) : Span s x → Span s y → Span s (axpy a x y)

def Independent : Rows n → Prop
  | [] => True
  | x :: xs => ¬ Span xs x ∧ Independent xs

def IsBasis (s b : Rows n) := Span b = Span s ∧ Independent b

section
variable {s t : Rows n} {x y : Vec n}

theorem Span.lift (hx : Span s x) (h : ∀ v ∈ s, Span t v) : Span t x := by
  induction hx with
  | zero => exact .zero
  | gen hm => exact h _ hm
  | add a _ _ ih jh => exact .add a ih jh

theorem Span.tail (hx : Span s x) (v : Vec n) : Span (v :: s) x :=
  hx.lift fun _ h => .gen (List.mem_cons_of_mem _ h)

theorem Span.diff (hx : Span s x) (hy : Span s y) : Span s (sub x y) :=
  .add (-1) hy hx

private theorem eq_span (h : ∀ v ∈ s, Span t v) (g : ∀ v ∈ t, Span s v) :
    Span s = Span t :=
  funext fun _ => propext ⟨fun hx => hx.lift h, fun hx => hx.lift g⟩

private theorem span_extend (hv : Span (y :: t) x) (h : Span s = Span t) :
    ∀ v ∈ x :: s, Span (y :: t) v := by
  intro v hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hv
  · exact (show Span t v from h ▸ Span.gen hm).tail _

private theorem span_congr (x : Vec n) (h : Span s = Span t) :
    Span (x :: s) = Span (x :: t) :=
  eq_span (span_extend (.gen (by simp)) h) (span_extend (.gen (by simp)) h.symm)

private theorem span_drop (h : Span s x) : Span (x :: s) = Span s := by
  apply eq_span _ (fun v hm => (Span.gen hm).tail x)
  intro v hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h
  · exact .gen hm

private theorem span_cons (h : Span (x :: s) y) :
    ∃ a z, Span s z ∧ y = axpy a x z := by
  induction h with
  | zero =>
    refine ⟨0, zero, .zero, ?_⟩
    apply Vector.ext; simp [axpy, Rat.zero_add]
  | gen hm =>
    rcases List.mem_cons.mp hm with rfl | hm
    · refine ⟨1, zero, .zero, ?_⟩
      apply Vector.ext; simp [axpy, zero, Rat.add_zero]
    · refine ⟨0, _, .gen hm, ?_⟩
      apply Vector.ext; simp [axpy, Rat.zero_add]
  | add a _ _ ih jh =>
    obtain ⟨c, u, hu, rfl⟩ := ih
    obtain ⟨d, v, hv, rfl⟩ := jh
    refine ⟨a*c+d, _, .add a hu hv, ?_⟩
    apply Vector.ext; intro i hi; simp only [axpy,Vector.getElem_ofFn]; grind

private theorem replace_head (hx : Span (y :: s) x) (hn : ¬ Span s x) :
    Span (x :: s) = Span (y :: s) := by
  obtain ⟨a, z, hz, he⟩ := span_cons hx
  have ha : a ≠ 0 := by
    intro h
    have e : axpy a y z = z := by
      apply Vector.ext; simp [axpy,h,Rat.zero_add]
    exact hn ((he.trans e).symm ▸ hz)
  have he' : y = axpy a⁻¹ (sub x z) zero := by
    rw [he]
    apply Vector.ext; intro i hi
    simp only [sub, axpy, zero, Vector.getElem_ofFn, Vector.getElem_replicate]
    have := Rat.inv_mul_cancel a ha
    grind
  have hy : Span (x :: s) y := by
    rw [he']
    exact .add _ (Span.diff (.gen (by simp)) (hz.tail x)) .zero
  exact eq_span (span_extend hx rfl) (span_extend hy rfl)

/-- Exchange a generator while keeping a fixed independent tail. -/
private theorem exchange (t : Rows n) (hn : ¬ Span s x) (hx : Span (t ++ s) x) :
    ∃ u : Rows n, u.length + 1 = t.length ∧ Span (u ++ x :: s) = Span (t ++ s) := by
  induction t with
  | nil => exact absurd hx hn
  | cons y ys ih =>
    by_cases h : Span (ys ++ s) x
    · obtain ⟨u, hlen, he⟩ := ih h
      exact ⟨y :: u, by simp [hlen], span_congr y he⟩
    · refine ⟨ys, rfl, ?_⟩
      have e : Span (ys ++ x :: s) = Span (x :: (ys ++ s)) := by
        apply eq_span <;> intro v hm <;> apply Span.gen <;> simp at hm ⊢ <;> grind
      exact e.trans (replace_head hx h)

/-- Every independent family in a span extends to generators of the same size. -/
theorem extend (hi : Independent s) (h : ∀ v ∈ s, Span t v) :
    ∃ u : Rows n, u.length + s.length = t.length ∧ Span (u ++ s) = Span t := by
  induction s with
  | nil => exact ⟨t, by simp⟩
  | cons x xs ih =>
    obtain ⟨hn, hi⟩ := hi
    obtain ⟨u, hu, he⟩ := ih hi (fun v hm => h v (List.mem_cons_of_mem _ hm))
    have hx : Span (u ++ xs) x := by rw [he]; exact h x (by simp)
    obtain ⟨v, hv, he'⟩ := exchange u hn hx
    exact ⟨v, by simp; omega, he'.trans he⟩

theorem IsBasis.minimal (hb : IsBasis s t) (u : Rows n) (hu : Span u = Span s) :
    t.length ≤ u.length := by
  obtain ⟨v, hv, _⟩ := extend (t := u) hb.2 (by
    intro x h
    rw [hu, ← hb.1]
    exact .gen h)
  omega

end

def dot (x y : Vec n) := (List.ofFn fun i : Fin n => x[i.val] * y[i.val]).sum

theorem dot_comm (x y : Vec n) : dot x y = dot y x := by
  simp only [dot, Rat.mul_comm]

private theorem sum_lin (a : Rat) (f g : Fin n → Rat) :
    (List.ofFn fun i => a * f i + g i).sum =
      a * (List.ofFn f).sum + (List.ofFn g).sum := by
  induction n with
  | zero => simp [Rat.zero_add]
  | succ n ih =>
    simp only [List.ofFn_succ,List.sum_cons,ih]
    grind

theorem dot_axpy (a : Rat) (x y v : Vec n) :
    dot (axpy a x y) v = a * dot x v + dot y v := by
  simp only [dot, axpy, Vector.getElem_ofFn, Rat.add_mul, Rat.mul_assoc, sum_lin]

private theorem sum_sq (f : Fin n → Rat) :
    0 ≤ (List.ofFn fun i => f i * f i).sum ∧
    ((List.ofFn fun i => f i * f i).sum = 0 → ∀ i, f i = 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.sum_cons,Fin.forall_fin_succ]
    have := ih (fun i => f i.succ)
    have h : 0 ≤ f 0 * f 0 := by
      by_cases h : 0 ≤ f 0
      · exact Rat.mul_nonneg h h
      · have : 0 ≤ -f 0 := by grind
        have := Rat.mul_nonneg this this; grind
    exact ⟨Rat.add_nonneg h this.1, by grind⟩

private theorem eq_zero {x : Vec n} (h : dot x x = 0) : x = zero := by
  apply Vector.ext; intro i hi
  rw [zero,Vector.getElem_replicate]
  exact (sum_sq fun j : Fin n => x[j.val]).2 h ⟨i,hi⟩

private theorem dot_zero (x : Vec n) : dot zero x = 0 := by
  have h : ∀ n : Nat, (List.ofFn (fun _ : Fin n => (0 : Rat))).sum = 0 := by
    intro m; induction m <;> simp [List.ofFn_succ, *,Rat.zero_add]
  simp only [dot,zero,Vector.getElem_replicate,Rat.zero_mul,h]

def Perp (x : Vec n) (s : Rows n) := ∀ y, Span s y → dot x y = 0

theorem perp_iff (x : Vec n) (s : Rows n) : Perp x s ↔ ∀ y ∈ s, dot x y = 0 := by
  refine ⟨fun h y hy => h y (.gen hy), ?_⟩
  intro h y hy
  rw [dot_comm]
  induction hy with
  | zero => exact dot_zero _
  | gen hm => exact (dot_comm _ x).trans (h _ hm)
  | add a _ _ ih jh => rw [dot_axpy,ih,jh,Rat.mul_zero,Rat.zero_add]

def Orthogonal : Rows n → Prop
  | [] => True
  | b :: bs => b ≠ zero ∧ Perp b bs ∧ Orthogonal bs

theorem Orthogonal.independent {b : Rows n} (h : Orthogonal b) : Independent b := by
  induction b with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨hn, hp, ho⟩ := h
    exact ⟨fun hv => hn (eq_zero (hp v hv)), ih ho⟩

/-- Characterization independent of any algorithm or generator order. -/
def IsResidual (s : Rows n) (x r : Vec n) := Span s (sub x r) ∧ Perp r s

theorem IsResidual.unique {s : Rows n} {x r t : Vec n}
    (hr : IsResidual s x r) (ht : IsResidual s x t) : r = t := by
  have e : sub (sub x t) (sub x r) = sub r t := by
    apply Vector.ext; intro i hi; simp only [sub,axpy,Vector.getElem_ofFn]; grind
  have h := ht.1.diff hr.1
  rw [e] at h
  have hz : sub r t = zero := eq_zero (by
    change dot (axpy (-1) t r) (sub r t) = 0
    rw [ dot_axpy, ht.2 _ h, hr.2 _ h, Rat.mul_zero, Rat.zero_add])
  apply Vector.ext; intro i hi
  have := congrArg (fun u : Vec n => u[i]) hz
  simp only [sub,axpy,zero,Vector.getElem_ofFn,Vector.getElem_replicate] at this
  grind

/-- Subtract all orthogonal components, using the original numerator. -/
def residual (x : Vec n) : Rows n → Vec n
  | [] => x
  | b :: bs => axpy (-(dot x b / dot b b)) b (residual x bs)

theorem residual_correct (x : Vec n) {bs : Rows n} (h : Orthogonal bs) :
    IsResidual bs x (residual x bs) := by
  induction bs with
  | nil =>
    have e : sub x x = zero := by
      apply Vector.ext; intro i hi
      simp only [sub,axpy,zero,Vector.getElem_ofFn,Vector.getElem_replicate]; grind
    exact ⟨by rw [residual,e]; exact .zero, (perp_iff _ _).mpr (by simp)⟩
  | cons b bs ih =>
    obtain ⟨hn, hp, ho⟩ := h
    obtain ⟨hs, hp'⟩ := ih ho
    let a := dot x b / dot b b
    rw [residual]
    constructor
    · have e : sub x (axpy (-a) b (residual x bs)) = axpy a b (sub x (residual x bs)) := by
        apply Vector.ext; intro i hi; simp only [sub,axpy,Vector.getElem_ofFn]; grind
      rw [e]
      exact .add a (.gen (by simp)) (hs.tail _)
    · apply (perp_iff _ _).mpr
      intro v hv
      rw [dot_axpy]
      rcases List.mem_cons.mp hv with rfl | hv
      · have hz := hp _ hs
        rw [dot_comm, sub, dot_axpy] at hz
        have nz : dot v v ≠ 0 := fun he => hn (eq_zero he)
        rw [Rat.neg_mul,Rat.div_mul_cancel nz]
        grind
      · rw [hp v (.gen hv), hp' v (.gen hv), Rat.mul_zero,Rat.zero_add]

/-- Internally the newest generator comes first. -/
def basis : Rows n → Rows n
  | [] => []
  | v :: vs =>
    let bs := basis vs
    let r := residual v bs
    if r = zero then bs else r :: bs

private theorem span_residual (x r : Vec n) (s : Rows n) (h : Span s (sub x r)) :
    Span (r :: s) = Span (x :: s) := by
  have er : sub x (sub x r) = r := by
    apply Vector.ext; intro i hi; simp only [sub,axpy,Vector.getElem_ofFn]; grind
  have ex : axpy 1 r (sub x r) = x := by
    apply Vector.ext; intro i hi; simp only [sub,axpy,Vector.getElem_ofFn]; grind
  have hr : Span (x :: s) r := by
    rw [← er]
    exact Span.diff (.gen (by simp)) (h.tail x)
  have hx : Span (r :: s) x := by
    rw [← ex]
    exact Span.add 1 (.gen (by simp)) (h.tail r)
  exact eq_span (span_extend hr rfl) (span_extend hx rfl)

theorem gram_schmidt (s : Rows n) : Orthogonal (basis s) ∧ Span (basis s) = Span s := by
  induction s with
  | nil => exact ⟨trivial, rfl⟩
  | cons x s ih =>
    obtain ⟨ho, he⟩ := ih
    obtain ⟨hs, hp⟩ := residual_correct x ho
    have e := (span_residual _ _ _ hs).trans (span_congr x he)
    simp only [basis]
    split
    · rename_i h
      rw [h, span_drop .zero] at e
      exact ⟨ho, e⟩
    · exact ⟨⟨by assumption, hp, ho⟩, e⟩

theorem basis_correct (s : Rows n) : IsBasis s (basis s) :=
  ⟨(gram_schmidt s).2, (gram_schmidt s).1.independent⟩

theorem residual_spec (s : Rows n) (x : Vec n) : IsResidual s x (residual x (basis s)) := by
  have h := residual_correct x (gram_schmidt s).1
  unfold IsResidual Perp at *
  rw [(gram_schmidt s).2] at h
  exact h

theorem member_iff (s : Rows n) (x : Vec n) : Span s x ↔ residual x (basis s) = zero := by
  have h := residual_spec s x
  have e : sub x zero = x := by
    apply Vector.ext; intro i hi; simp [sub,axpy,zero,Rat.zero_add]
  constructor
  · intro hx
    exact h.unique ⟨by rw [e]; exact hx, fun v _ => dot_zero v⟩
  · intro hr
    have hs := h.1
    rwa [hr,e] at hs

theorem perp_residual_iff (s : Rows n) (x : Vec n) :
    Perp x s ↔ residual x (basis s) = x := by
  have h := residual_spec s x
  have e : sub x x = zero := by
    apply Vector.ext; intro i hi
    simp only [sub,axpy,zero,Vector.getElem_ofFn,Vector.getElem_replicate]; grind
  exact ⟨fun hp => h.unique ⟨by rw [e]; exact .zero, hp⟩, fun he => he ▸ h.2⟩

theorem independent_iff (s : Rows n) : Independent s ↔ (basis s).length = s.length := by
  induction s with
  | nil => simp [Independent,basis]
  | cons x s ih =>
    have h := (basis_correct s).minimal s rfl
    simp only [Independent,member_iff,ih,basis]
    split <;> simp [*] <;> omega

/-- All independent generating lists have the same size, minimal among
    generating lists. The reference chooses one without using elimination. -/
noncomputable def dimension (s : Rows n) :=
  (Classical.choose (show ∃ b, IsBasis s b from ⟨_, basis_correct s⟩)).length

theorem dimension_eq (s : Rows n) : dimension s = (basis s).length := by
  have h := Classical.choose_spec (show ∃ b, IsBasis s b from ⟨_, basis_correct s⟩)
  exact Nat.le_antisymm (h.minimal _ (basis_correct s).1) ((basis_correct s).minimal _ h.1)

noncomputable def remainder (s : Rows n) (v : Vec n) :=
  Classical.choose (show ∃ r, IsResidual s v r from ⟨_, residual_spec s v⟩)

theorem remainder_eq (s : Rows n) (v : Vec n) : remainder s v = residual v (basis s) :=
  IsResidual.unique
    (Classical.choose_spec (show ∃ r, IsResidual s v r from ⟨_, residual_spec s v⟩))
    (residual_spec s v)

open Classical in
/-- Discard dependent generators and take orthogonal remainders against
    the preceding generators. No normalization or sign changes. -/
noncomputable def ordered : Rows n → Rows n
  | [] => []
  | x :: s => if Span s x then ordered s else remainder s x :: ordered s

theorem ordered_eq (s : Rows n) : ordered s = basis s := by
  induction s <;> simp only [ordered, basis, *, member_iff, remainder_eq]

theorem nearest (s : Rows n) (x y : Vec n) (hy : Span s y) :
    let r := residual x (basis s)
    dot r r ≤ dot (sub x y) (sub x y) ∧
    (dot r r = dot (sub x y) (sub x y) ↔ sub x r = y) := by
  let r := residual x (basis s)
  let d := sub (sub x r) y
  have hd : Span s d := (residual_spec s x).1.diff hy
  have hp : dot r d = 0 := (residual_spec s x).2 d hd
  have e : sub x y = axpy 1 r d := by
    apply Vector.ext; intro i hi
    simp only [d,sub,axpy,Vector.getElem_ofFn]; grind
  have he : dot (sub x y) (sub x y) = dot r r + dot d d := by
    rw [e, dot_axpy, dot_comm r, dot_axpy, dot_comm d (axpy 1 r d), dot_axpy, hp, dot_comm d r, hp]
    grind
  have hn : 0 ≤ dot d d := (sum_sq fun i : Fin n => d[i.val]).1
  dsimp only
  rw [he]
  refine ⟨by grind, ?_⟩
  constructor
  · intro h
    have hz : d = zero := eq_zero (by grind)
    apply Vector.ext; intro i hi
    have := congrArg (fun u : Vec n => u[i]) hz
    simp only [d,sub,axpy,zero,Vector.getElem_ofFn,Vector.getElem_replicate] at this ⊢
    grind
  · intro h
    have hz : d = zero := by
      unfold d r; rw [h]; apply Vector.ext; intro i hi
      simp only [sub,axpy,zero,Vector.getElem_ofFn,Vector.getElem_replicate]; grind
    rw [hz,dot_zero,Rat.add_zero]

abbrev Column := List (Option Rat)

def vector (n : Nat) (xs : Column) : Option (Vec n) := do
  let ys ← xs.mapM id
  if h : ys.length = n then some (Vector.ofFn fun i => ys[i.val]'(h.symm ▸ i.isLt))
  else none

inductive Query (n : Nat) where
  | dimension
  | independent
  | basis (k : Nat) (i : Fin n)
  | contains (v : Column)
  | perpendicular (v : Column)
  | project (v : Column) (i : Fin n)
  | residual (v : Column) (i : Fin n)
  | distancesq (v : Column)

open Classical in
noncomputable def Query.read (s : Rows n) : Query n → Option Rat
  | .dimension => some (Subspace.dimension s)
  | .independent => some (if Independent s then 1 else 0)
  | .basis k i => (ordered s).reverse[k]?.map fun v => v[i.val]
  | .contains v => (vector n v).map fun x => if Span s x then 1 else 0
  | .perpendicular v => (vector n v).map fun x => if Perp x s then 1 else 0
  | .project v i => (vector n v).map fun x => (sub x (remainder s x))[i.val]
  | .residual v i => (vector n v).map fun x => (remainder s x)[i.val]
  | .distancesq v => (vector n v).map fun x => dot (remainder s x) (remainder s x)

def Query.eval (bs : Rows n) (count : Nat) : Query n → Option Rat
  | .dimension => some bs.length
  | .independent => some (if bs.length = count then 1 else 0)
  | .basis k i => bs.reverse[k]?.map fun v => v[i.val]
  | .contains v => (vector n v).map fun x => if Subspace.residual x bs = zero then 1 else 0
  | .perpendicular v => (vector n v).map fun x => if Subspace.residual x bs = x then 1 else 0
  | .project v i => (vector n v).map fun x => x[i.val] - (Subspace.residual x bs)[i.val]
  | .residual v i => (vector n v).map fun x => (Subspace.residual x bs)[i.val]
  | .distancesq v => (vector n v).map fun x =>
    let r := Subspace.residual x bs
    dot r r

theorem Query.correct (s : Rows n) (q : Query n) : q.read s = q.eval (Subspace.basis s) s.length := by
  cases q <;> simp only [read,eval,dimension_eq,independent_iff,ordered_eq,member_iff,
    perp_residual_iff,remainder_eq,sub,axpy,Vector.getElem_ofFn]
  congr 1; funext; grind

noncomputable def reading (n : Nat) (xs : List Column) (qs : List (Query n)) : List (Option Rat) :=
  match xs.mapM (vector n) with
  | some vs => qs.map (Query.read vs.reverse)
  | none => []

def solve (n : Nat) (xs : List Column) (qs : List (Query n)) : List (Option Rat) :=
  match xs.mapM (vector n) with
  | some vs => qs.map (Query.eval (basis vs.reverse) vs.length)
  | none => []

theorem exact (n : Nat) (xs : List Column) (qs : List (Query n)) :
    reading n xs qs = solve n xs qs := by
  unfold reading solve
  cases xs.mapM (vector n) with
  | none => rfl
  | some vs => simp only [funext (Query.correct vs.reverse),List.length_reverse]

end Problema.Subspace

namespace Problema.Standard.Subspaces

structure Input where
  n : Nat
  generators : List Subspace.Column
  queries : List (Subspace.Query n)
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Subspace.reading i.n i.generators i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Subspace.solve i.n i.generators i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Subspace.exact i.n i.generators i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Subspaces
