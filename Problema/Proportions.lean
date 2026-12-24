import Problema.Ratios
import Problema.LinearSystem

/- Proportions in several rational unknowns. The answer set is the set of
   values an observed affine quantity takes over all solutions. Each branch
   of the disjunctive normal form is an affine solution set with finitely
   many excluded hyperplanes, so its image is empty, one value, or every
   rational except finitely many. Elimination decides each case. -/
namespace Problema.Proportion

abbrev Vec := List Rat

open LinearSystem (dot Row Fits compile)

/-- Every entry, or nothing if one is undefined. -/
def allSome {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | c :: cs => c.bind fun c => (allSome cs).map (c :: ·)

/-- An affine quantity in the unknowns: unknown i has coefficient
    `coeffs[i]`. Any coefficient and the constant may be undefined. -/
structure Affine where
  coeffs : List (Option Rat)
  const : Option Rat

def Affine.value (q : Affine) (v : Vec) : Option Rat :=
  (allSome q.coeffs).bind fun cs => q.const.map fun d => dot cs v + d

def Affine.defined (q : Affine) : Option (Vec × Rat) :=
  (allSome q.coeffs).bind fun cs => q.const.map fun d => (cs, d)

theorem Affine.value_eq (q : Affine) (v : Vec) :
    q.value v = q.defined.map fun p => dot p.1 v + p.2 := by
  unfold value defined
  cases allSome q.coeffs <;> cases q.const <;> rfl

/-- A proportion compares an affine numerator and denominator with a rate. -/
inductive Formula where
  | ratio (num den : Affine) (rate : Option Rat)
  | both (p q : Formula)
  | either (p q : Formula)

def Formula.test : Formula → Vec → Bool
  | .ratio n d r, v =>
    (n.value v).any fun a => (d.value v).any fun b => r.any fun r => decide (b ≠ 0 ∧ a / b = r)
  | .both p q, v => p.test v && q.test v
  | .either p q, v => p.test v || q.test v

/-- `size` unknowns, a formula and the observed quantity. -/
structure Problem where
  size : Nat
  formula : Formula
  observe : Affine

def Problem.holds (p : Problem) (x : Rat) : Prop :=
  ∃ v : Vec, v.length = p.size ∧ p.formula.test v = true ∧ p.observe.value v = some x

section

private theorem dot_cons (a : Rat) (u : Vec) (x : Rat) (v : Vec) :
    dot (a :: u) (x :: v) = a * x + dot u v := rfl

private theorem dot_left (v : Vec) : dot [] v = 0 := by cases v <;> rfl

private theorem dot_right (u : Vec) : dot u [] = 0 := by cases u <;> rfl

/-- `c • u + v`, reading a missing entry as zero. -/
def axpy (c : Rat) : Vec → Vec → Vec
  | [], v => v
  | a :: u, [] => c * a :: axpy c u []
  | a :: u, b :: v => (c * a + b) :: axpy c u v

private theorem dot_axpy (c : Rat) (u v x : Vec) :
    dot (axpy c u v) x = c * dot u x + dot v x := by
  induction u generalizing v x with
  | nil => simp only [axpy, dot_left]; grind
  | cons a u ih =>
    cases v <;> cases x <;> simp only [axpy, dot_cons, dot_right, dot_left, ih] <;> grind

/-- The combination `a • v + b • w` of two points of equal length. -/
def comb (a : Rat) (v : Vec) (b : Rat) (w : Vec) : Vec :=
  List.zipWith (fun x y => a * x + b * y) v w

private theorem comb_length (a b : Rat) (v w : Vec) (h : v.length = w.length) :
    (comb a v b w).length = v.length := by
  simp [comb, List.length_zipWith, h]

private theorem dot_comb (c : Vec) (a b : Rat) (v w : Vec) (h : v.length = w.length) :
    dot c (comb a v b w) = a * dot c v + b * dot c w := by
  induction c generalizing v w with
  | nil => simp only [dot_left]; grind
  | cons c cs ih =>
    cases v with
    | nil =>
      cases w with
      | nil => simp only [comb, List.zipWith_nil_left, dot_right]; grind
      | cons => simp at h
    | cons x xs =>
      cases w with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [comb, List.zipWith_cons_cons, dot_cons] at ih ⊢
        rw [ih xs ys h]
        grind

/-- An equation row together with a denominator that must not vanish. -/
abbrev Lit := Option (Row × (Vec × Rat))

def Lit.holds : Lit → Vec → Prop
  | none, _ => False
  | some (r, c, e), v => dot r.coeff v = r.rhs ∧ dot c v + e ≠ 0

/-- Clearing the denominator keeps it nonzero, even when it cancels. -/
def atom (n d : Affine) (r : Option Rat) : Lit :=
  match n.defined, d.defined, r with
  | some (a, b), some (c, e), some r => some (⟨axpy (-r) c a, r * e - b⟩, c, e)
  | _, _, _ => none

private theorem quotient (A B C E r : Rat) :
    (C + E ≠ 0 ∧ (A + B) / (C + E) = r) ↔ (-r * C + A = r * E - B ∧ C + E ≠ 0) := by
  constructor
  · rintro ⟨h, q⟩
    have : A + B = r * (C + E) := by rw [← q, Rat.div_mul_cancel h]
    exact ⟨by grind, h⟩
  · rintro ⟨q, h⟩
    refine ⟨h, ?_⟩
    have : A + B = r * (C + E) := by grind
    rw [this, Rat.mul_div_cancel h]

private theorem atom_holds (n d : Affine) (r : Option Rat) (v : Vec) :
    (atom n d r).holds v ↔ (Formula.ratio n d r).test v = true := by
  simp only [Formula.test, Affine.value_eq]
  unfold atom
  rcases n.defined with _ | ⟨a, b⟩ <;> rcases d.defined with _ | ⟨c, e⟩ <;>
    rcases r with _ | r <;> simp [Lit.holds, Option.any, dot_axpy, quotient]

/-- The disjunctive normal form: a list of branches, each a conjunction. -/
def Formula.lits : Formula → List (List Lit)
  | .ratio n d r => [[atom n d r]]
  | .both p q => p.lits.flatMap fun a => q.lits.map fun b => a ++ b
  | .either p q => p.lits ++ q.lits

theorem Formula.lits_iff (e : Formula) (v : Vec) :
    e.test v = true ↔ ∃ br ∈ e.lits, ∀ l ∈ br, Lit.holds l v := by
  induction e with
  | ratio n d r => simp [lits, atom_holds]
  | both p q hp hq =>
    simp only [test, Bool.and_eq_true, hp, hq, lits, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨a, ha, fa⟩, ⟨b, hb, fb⟩⟩
      exact ⟨a ++ b, ⟨a, ha, b, hb, rfl⟩, fun l hl => (List.mem_append.mp hl).elim (fa l) (fb l)⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, f⟩
      exact ⟨⟨a, ha, fun l hl => f l (List.mem_append_left _ hl)⟩,
        ⟨b, hb, fun l hl => f l (List.mem_append_right _ hl)⟩⟩
  | either p q hp hq =>
    simp only [test, Bool.or_eq_true, hp, hq, lits, List.mem_append]
    constructor
    · rintro (⟨a, ha, fa⟩ | ⟨b, hb, fb⟩)
      · exact ⟨a, .inl ha, fa⟩
      · exact ⟨b, .inr hb, fb⟩
    · rintro ⟨br, hb | hb, f⟩
      · exact .inl ⟨br, hb, f⟩
      · exact .inr ⟨br, hb, f⟩

/-! ### Affine solution sets -/

def homogeneous (rs : List Row) : List Row := rs.map fun r => ⟨r.coeff, 0⟩

/-- A solution whenever the system is consistent. -/
def point (k : Nat) (rs : List Row) : Vec := (compile k rs).back 1 []

/-- Whether `c • d = 0` along every direction d of the solution set. -/
def flat (k : Nat) (rs : List Row) (c : Vec) : Bool :=
  !(compile k (⟨c, 1⟩ :: homogeneous rs)).ok

private theorem point_fits (k : Nat) (rs : List Row) (ok : (compile k rs).ok = true) :
    Fits k rs 1 (point k rs) :=
  ((LinearSystem.parametrization k rs 1 [] _).mpr ⟨.inl ok, rfl⟩).1

/-- Directions of the solution set: the homogeneous system. -/
private def Along (k : Nat) (rs : List Row) (d : Vec) : Prop :=
  d.length = k ∧ ∀ r ∈ rs, dot r.coeff d = 0

private theorem fits_iff (k : Nat) (rs : List Row) (x : Vec) :
    Fits k rs 1 x ↔ x.length = k ∧ ∀ r ∈ rs, dot r.coeff x = r.rhs := by
  simp [Fits, Rat.mul_one]

private theorem along_fits (k : Nat) (rs : List Row) (c : Vec) (d : Vec) :
    Fits k (⟨c, 1⟩ :: homogeneous rs) 1 d ↔ Along k rs d ∧ dot c d = 1 := by
  simp only [Fits, Along, homogeneous, List.mem_cons, List.mem_map, forall_eq_or_imp,
    forall_exists_index, and_imp, Rat.mul_one]
  constructor
  · rintro ⟨len, one, rest⟩
    exact ⟨⟨len, fun r hr => rest _ r hr rfl⟩, one⟩
  · rintro ⟨⟨len, rest⟩, one⟩
    exact ⟨len, one, fun _ r hr e => e ▸ rest r hr⟩

/-- A direction along which `c` grows by one, when `c` is not flat. -/
def rise (k : Nat) (rs : List Row) (c : Vec) : Vec := point k (⟨c, 1⟩ :: homogeneous rs)

private theorem rise_spec (k : Nat) (rs : List Row) (c : Vec) (h : flat k rs c = false) :
    Along k rs (rise k rs c) ∧ dot c (rise k rs c) = 1 := by
  simp only [flat, Bool.not_eq_false'] at h
  exact (along_fits k rs c _).mp (point_fits _ _ h)

private theorem flat_spec (k : Nat) (rs : List Row) (c : Vec) (h : flat k rs c = true)
    (d : Vec) (hd : Along k rs d) : dot c d = 0 := by
  simp only [flat, Bool.not_eq_true'] at h
  apply Classical.byContradiction
  intro ne
  have scaled := dot_comb c (dot c d)⁻¹ 0 d d rfl
  have line := fun (r : Row) => dot_comb r.coeff (dot c d)⁻¹ 0 d d rfl
  have fits : Fits k (⟨c, 1⟩ :: homogeneous rs) 1 (comb (dot c d)⁻¹ d 0 d) := by
    refine (along_fits k rs c _).mpr ⟨⟨?_, fun r hr => ?_⟩, ?_⟩
    · rw [comb_length _ _ _ _ rfl]; exact hd.1
    · rw [line r, hd.2 r hr]; grind
    · rw [scaled, Rat.inv_mul_cancel _ ne]; grind
  have := (LinearSystem.consistent_iff _ _).mp ⟨_, fits⟩
  rw [h] at this
  exact Bool.false_ne_true this

private theorem sub_along (k : Nat) (rs : List Row) (v w : Vec)
    (hv : Fits k rs 1 v) (hw : Fits k rs 1 w) : Along k rs (comb 1 v (-1) w) := by
  rw [fits_iff] at hv hw
  have len : v.length = w.length := hv.1.trans hw.1.symm
  refine ⟨(comb_length _ _ _ _ len).trans hv.1, fun r hr => ?_⟩
  rw [dot_comb _ _ _ _ _ len, hv.2 r hr, hw.2 r hr]
  grind

private theorem add_along (k : Nat) (rs : List Row) (v d : Vec) (s : Rat)
    (hv : Fits k rs 1 v) (hd : Along k rs d) : Fits k rs 1 (comb 1 v s d) := by
  rw [fits_iff] at hv ⊢
  have len : v.length = d.length := hv.1.trans hd.1.symm
  refine ⟨(comb_length _ _ _ _ len).trans hv.1, fun r hr => ?_⟩
  rw [dot_comb _ _ _ _ _ len, hv.2 r hr, hd.2 r hr]
  grind

private theorem along_comb (k : Nat) (rs : List Row) (d e : Vec) (a b : Rat)
    (hd : Along k rs d) (he : Along k rs e) : Along k rs (comb a d b e) := by
  have len : d.length = e.length := hd.1.trans he.1.symm
  refine ⟨(comb_length _ _ _ _ len).trans hd.1, fun r hr => ?_⟩
  rw [dot_comb _ _ _ _ _ len, hd.2 r hr, he.2 r hr]
  grind

/-- Flat quantities take one value on the whole solution set. -/
private theorem flat_value (k : Nat) (rs : List Row) (c : Vec) (h : flat k rs c = true)
    (v w : Vec) (hv : Fits k rs 1 v) (hw : Fits k rs 1 w) : dot c v = dot c w := by
  have := flat_spec k rs c h _ (sub_along k rs v w hv hw)
  rw [dot_comb _ _ _ _ _ ((fits_iff _ _ _).mp hv |>.1.trans ((fits_iff _ _ _).mp hw).1.symm)]
    at this
  grind

/-! ### Avoiding finitely many hyperplanes -/

private theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · simpa only [Rat.neg_mul,Rat.mul_neg,Rat.neg_neg] using Rat.mul_nonneg h h

private theorem le_sum {α : Type} (xs : List α) (f : α → Rat) (h : ∀ x ∈ xs, 0 ≤ f x)
    (y : α) (hy : y ∈ xs) : f y ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hy
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have rest : 0 ≤ (xs.map f).sum := by
      clear ih hy
      induction xs with
      | nil => exact Rat.le_refl
      | cons z zs ih' =>
        simp only [List.map_cons, List.sum_cons]
        exact Rat.add_nonneg (h z (by simp)) (ih' fun w hw => h w (by simp at hw ⊢; grind))
    rcases List.mem_cons.mp hy with rfl | m
    · have := Rat.add_le_add_left (c := f y) |>.mpr rest
      rwa [Rat.add_zero] at this
    · have := ih (fun w hw => h w (by simp [hw])) m
      have hx := h x (by simp)
      grind

/-- The value of an affine quantity given by its linear part and constant. -/
def val (q : Vec × Rat) (v : Vec) : Rat := dot q.1 v + q.2

private theorem val_line (q : Vec × Rat) (v w : Vec) (t : Rat) (h : v.length = w.length) :
    val q (comb (1 - t) v t w) = val q v + t * (val q w - val q v) := by
  simp only [val]
  rw [dot_comb _ _ _ _ _ h]
  grind

/-- A set closed under lines through two of its points is not covered by
    finitely many affine hyperplanes that each miss one of its points. -/
theorem avoid (S : Vec → Prop) (len : ∀ v w, S v → S w → v.length = w.length)
    (line : ∀ v w t, S v → S w → S (comb (1 - t) v t w))
    (ps : List (Vec × Rat)) (u : Vec) (hu : S u)
    (wit : ∀ q ∈ ps, ∃ w, S w ∧ val q w ≠ 0) :
    ∃ v, S v ∧ ∀ q ∈ ps, val q v ≠ 0 := by
  induction ps with
  | nil => exact ⟨u, hu, by simp⟩
  | cons p ps ih =>
    obtain ⟨w, hw, good⟩ := ih fun q hq => wit q (List.mem_cons_of_mem _ hq)
    obtain ⟨w', hw', hp⟩ := wit p List.mem_cons_self
    by_cases h0 : val p w = 0
    · let r (q : Vec × Rat) : Rat :=
        if val q w' = val q w then 0 else val q w / (val q w' - val q w)
      let t : Rat := 1 + (ps.map fun q => r q * r q).sum
      have sum0 : 0 ≤ (ps.map fun q => r q * r q).sum := by
        have := le_sum (p :: ps) (fun q => r q * r q) (fun q _ => sq_nonneg _) p
          List.mem_cons_self
        simp only [List.map_cons, List.sum_cons] at this
        have := sq_nonneg (r p)
        grind
      have tpos : 0 < t := by
        show (0 : Rat) < 1 + _
        grind
      refine ⟨comb (1 - t) w t w', line _ _ _ hw hw', ?_⟩
      intro q hq
      rw [val_line _ _ _ _ (len _ _ hw hw')]
      rcases List.mem_cons.mp hq with rfl | m
      · rw [h0]
        intro z
        have : t * val q w' = 0 := by grind
        rcases Rat.mul_eq_zero.mp this with a | a
        · exact Rat.ne_of_gt tpos a
        · exact hp a
      · have nz := good q m
        by_cases same : val q w' = val q w
        · rw [same]; grind
        · intro z
          have big := le_sum ps (fun q => r q * r q) (fun q _ => sq_nonneg _) q m
          have rq : r q = val q w / (val q w' - val q w) := by simp only [r, same, ite_false]
          have dne : val q w' - val q w ≠ 0 := fun e => same (by grind)
          have tq : t = -(r q) := by
            rw [rq]
            have prod : t * (val q w' - val q w) = -val q w := by grind
            have e : t = t * (val q w' - val q w) / (val q w' - val q w) :=
              (Rat.mul_div_cancel dne).symm
            rw [e, prod, Rat.div_def, Rat.div_def, Rat.neg_mul]
          have pos : 0 < r q * r q + r q + 1 := by
            have := sq_nonneg (r q + 1/2)
            have e : r q * r q + r q + 1 = (r q + 1/2) * (r q + 1/2) + 3/4 := by grind
            rw [e]
            grind
          have : t ≥ 1 + r q * r q := by
            show 1 + _ ≥ 1 + _
            grind
          grind
    · exact ⟨w, hw, fun q hq => by
        rcases List.mem_cons.mp hq with rfl | m
        · exact h0
        · exact good q m⟩

/-! ### The image of one branch -/

/-- Values outside a finite list, or inside it. -/
structure Shape where
  outside : Bool
  points : List Rat

def Shape.member (s : Shape) (z : Rat) : Bool := s.outside != s.points.contains z

/-- The image of `o • v + f` over the solutions of `rs` that avoid every
    zero of the denominators `ps`. -/
def cut (k : Nat) (o : Vec) (f : Rat) (rs : List Row) (ps : List (Vec × Rat)) : Shape :=
  if (compile k rs).ok then
    let v0 := point k rs
    if ps.any (fun q => flat k rs q.1 && val q v0 == 0) then ⟨false, []⟩
    else if flat k rs o then ⟨false, [dot o v0 + f]⟩
    else
      let d := rise k rs o
      ⟨true, ps.filterMap fun q =>
        if dot q.1 d != 0 && flat k rs (axpy (-(dot q.1 d)) o q.1) then
          some (dot o v0 + f - val q v0 / dot q.1 d)
        else none⟩
  else ⟨false, []⟩

def image (k : Nat) (o : Vec) (f : Rat) (lits : List Lit) : Shape :=
  match allSome lits with
  | none => ⟨false, []⟩
  | some ls => cut k o f (ls.map Prod.fst) (ls.map Prod.snd)

private theorem line_fits (k : Nat) (rs : List Row) (v w : Vec) (t : Rat)
    (hv : Fits k rs 1 v) (hw : Fits k rs 1 w) : Fits k rs 1 (comb (1 - t) v t w) := by
  rw [fits_iff] at hv hw ⊢
  have len : v.length = w.length := hv.1.trans hw.1.symm
  refine ⟨(comb_length _ _ _ _ len).trans hv.1, fun r hr => ?_⟩
  rw [dot_comb _ _ _ _ _ len, hv.2 r hr, hw.2 r hr]
  grind

private theorem flat_of (k : Nat) (rs : List Row) (c : Vec)
    (h : ∀ d, Along k rs d → dot c d = 0) : flat k rs c = true := by
  cases e : flat k rs c with
  | true => rfl
  | false =>
    have := rise_spec k rs c e
    rw [h _ this.1] at this
    exact absurd this.2 (by decide)

private theorem length_of (k : Nat) (rs : List Row) (v : Vec) (h : Fits k rs 1 v) :
    v.length = k := h.1

theorem cut_iff (k : Nat) (o : Vec) (f : Rat) (rs : List Row) (ps : List (Vec × Rat))
    (z : Rat) :
    (cut k o f rs ps).member z = true ↔
      ∃ v, Fits k rs 1 v ∧ (∀ q ∈ ps, val q v ≠ 0) ∧ dot o v + f = z := by
  unfold cut
  by_cases ok : (compile k rs).ok = true
  rotate_left
  · simp only [ok, Bool.false_eq_true, ite_false, Shape.member, List.contains_nil,
      bne_self_eq_false]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨v, hv, _⟩
      exact absurd ((LinearSystem.consistent_iff _ _).mp ⟨v, hv⟩) ok
  simp only [ok, ite_true]
  have h0 := point_fits k rs ok
  generalize point k rs = v0 at h0 ⊢
  by_cases dead : ps.any (fun q => flat k rs q.1 && val q v0 == 0) = true
  · simp only [dead, ite_true, Shape.member, List.contains_nil, bne_self_eq_false]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨v, hv, nz, _⟩
      obtain ⟨q, hq, e⟩ := List.any_eq_true.mp dead
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      have := flat_value k rs q.1 e.1 v v0 hv h0
      have zero : val q v = 0 := by
        simp only [val] at e ⊢
        rw [this]; exact e.2
      exact absurd zero (nz q hq)
  simp only [dead, Bool.false_eq_true, ite_false]
  -- Every denominator misses some solution.
  have wit : ∀ q ∈ ps, ∃ w, Fits k rs 1 w ∧ val q w ≠ 0 := by
    intro q hq
    by_cases z0 : val q v0 = 0
    · have nf : flat k rs q.1 = false := by
        cases e : flat k rs q.1 with
        | false => rfl
        | true =>
          exact absurd (List.any_eq_true.mpr ⟨q, hq, by simp [e, z0]⟩) dead
      have ⟨al, one⟩ := rise_spec k rs q.1 nf
      refine ⟨comb 1 v0 1 (rise k rs q.1), add_along k rs v0 _ 1 h0 al, ?_⟩
      simp only [val] at z0 ⊢
      rw [dot_comb _ _ _ _ _ ((length_of _ _ _ h0).trans al.1.symm), one]
      grind
    · exact ⟨v0, h0, z0⟩
  have lines : ∀ v w, Fits k rs 1 v → Fits k rs 1 w → v.length = w.length :=
    fun v w hv hw => hv.1.trans hw.1.symm
  by_cases fo : flat k rs o = true
  · simp only [fo, ite_true, Shape.member, Bool.false_bne, List.contains_cons,
      List.contains_nil, Bool.or_false, beq_iff_eq]
    constructor
    · intro e
      obtain ⟨v, hv, nz⟩ := avoid (Fits k rs 1) lines (fun v w t => line_fits k rs v w t)
        ps v0 h0 wit
      exact ⟨v, hv, nz, by rw [flat_value k rs o fo v v0 hv h0]; exact e.symm⟩
    · rintro ⟨v, hv, _, rfl⟩
      rw [flat_value k rs o fo v v0 hv h0]
  simp only [fo, Bool.false_eq_true, ite_false, Shape.member]
  have nf : flat k rs o = false := by simpa using fo
  have ⟨al, one⟩ := rise_spec k rs o nf
  generalize rise k rs o = d at al one
  have dl : v0.length = d.length := (length_of _ _ _ h0).trans al.1.symm
  -- The excluded values come from denominators proportional to the observation.
  have shift : ∀ q ∈ ps, dot q.1 d ≠ 0 → flat k rs (axpy (-(dot q.1 d)) o q.1) = true →
      ∀ v, Fits k rs 1 v → val q v = val q v0 + dot q.1 d * (dot o v - dot o v0) := by
    intro q _ _ fl v hv
    have := flat_value k rs _ fl v v0 hv h0
    rw [dot_axpy, dot_axpy] at this
    simp only [val]
    grind
  constructor
  · intro hz
    have out : ∀ q ∈ ps, dot q.1 d ≠ 0 → flat k rs (axpy (-(dot q.1 d)) o q.1) = true →
        z ≠ dot o v0 + f - val q v0 / dot q.1 d := by
      intro q hq l fl e
      have : (ps.filterMap fun q =>
          if dot q.1 d != 0 && flat k rs (axpy (-(dot q.1 d)) o q.1) then
            some (dot o v0 + f - val q v0 / dot q.1 d) else none).contains z = true := by
        rw [List.contains_iff_mem, List.mem_filterMap]
        exact ⟨q, hq, by simp [l, fl, e]⟩
      rw [this] at hz
      exact absurd hz (by decide)
    -- A point on the fiber over z.
    let u := comb 1 v0 (z - f - dot o v0) d
    have hu : Fits k rs 1 u := add_along k rs v0 d _ h0 al
    have ou : dot o u + f = z := by
      show dot o (comb 1 v0 (z - f - dot o v0) d) + f = z
      rw [dot_comb _ _ _ _ _ dl, one]
      grind
    let S := fun v => Fits k rs 1 v ∧ dot o v + f = z
    have Slen : ∀ v w, S v → S w → v.length = w.length := fun v w hv hw => lines v w hv.1 hw.1
    have Sline : ∀ v w t, S v → S w → S (comb (1 - t) v t w) := by
      intro v w t hv hw
      refine ⟨line_fits k rs v w t hv.1 hw.1, ?_⟩
      rw [dot_comb _ _ _ _ _ (Slen v w hv hw)]
      have := hv.2; have := hw.2
      grind
    have Swit : ∀ q ∈ ps, ∃ w, S w ∧ val q w ≠ 0 := by
      intro q hq
      by_cases nu : val q u = 0
      rotate_left
      · exact ⟨u, ⟨hu, ou⟩, nu⟩
      have vu : val q u = val q v0 + (z - f - dot o v0) * dot q.1 d := by
        simp only [val]
        show dot q.1 (comb 1 v0 (z - f - dot o v0) d) + q.2 = _
        rw [dot_comb _ _ _ _ _ dl]
        grind
      by_cases fl : flat k rs (axpy (-(dot q.1 d)) o q.1) = true
      · by_cases l : dot q.1 d = 0
        · -- The denominator is flat on the solutions and nonzero there.
          have fq : flat k rs q.1 = true := by
            apply flat_of
            intro e he
            have := flat_spec k rs _ fl e he
            rw [dot_axpy, l] at this
            grind
          have nz : val q v0 ≠ 0 := by
            intro e
            exact dead (List.any_eq_true.mpr ⟨q, hq, by simp [fq, e]⟩)
          exact absurd (by rw [vu, l]; grind : val q u = val q v0) (by rw [nu]; exact Ne.symm nz)
        · exfalso
          apply out q hq l fl
          rw [vu] at nu
          have : (z - f - dot o v0) * dot q.1 d / dot q.1 d = -val q v0 / dot q.1 d := by
            congr 1; grind
          rw [Rat.mul_div_cancel l, Rat.div_def, Rat.neg_mul] at this
          rw [Rat.div_def]
          grind
      · have nf' : flat k rs (axpy (-(dot q.1 d)) o q.1) = false := by simpa using fl
        have ⟨al', one'⟩ := rise_spec k rs _ nf'
        generalize rise k rs (axpy (-(dot q.1 d)) o q.1) = d' at al' one'
        rw [dot_axpy] at one'
        have dd : d'.length = d.length := al'.1.trans al.1.symm
        let e := comb 1 d' (-(dot o d')) d
        have ae : Along k rs e := along_comb k rs d' d 1 _ al' al
        have oe : dot o e = 0 := by
          show dot o (comb 1 d' (-(dot o d')) d) = 0
          rw [dot_comb _ _ _ _ _ dd, one]; grind
        have qe : dot q.1 e = 1 := by
          show dot q.1 (comb 1 d' (-(dot o d')) d) = 1
          rw [dot_comb _ _ _ _ _ dd]; grind
        have ue : u.length = e.length := (length_of _ _ _ hu).trans ae.1.symm
        refine ⟨comb 1 u 1 e, ⟨add_along k rs u e 1 hu ae, ?_⟩, ?_⟩
        · rw [dot_comb _ _ _ _ _ ue, oe]; grind
        · simp only [val] at nu ⊢
          rw [dot_comb _ _ _ _ _ ue, qe]
          grind
    obtain ⟨v, ⟨hv, ov⟩, nz⟩ := avoid S Slen Sline ps u ⟨hu, ou⟩ Swit
    exact ⟨v, hv, nz, ov⟩
  · rintro ⟨v, hv, nz, rfl⟩
    have : (ps.filterMap fun q =>
        if dot q.1 d != 0 && flat k rs (axpy (-(dot q.1 d)) o q.1) then
          some (dot o v0 + f - val q v0 / dot q.1 d) else none).contains (dot o v + f) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      rw [List.contains_iff_mem, List.mem_filterMap] at h
      obtain ⟨q, hq, e⟩ := h
      by_cases c : dot q.1 d != 0 && flat k rs (axpy (-(dot q.1 d)) o q.1)
      · simp only [c, ite_true, Option.some.injEq] at e
        simp only [Bool.and_eq_true, bne_iff_ne] at c
        have := shift q hq c.1 c.2 v hv
        apply nz q hq
        rw [this]
        have ev : dot o v - dot o v0 = -(val q v0 / dot q.1 d) := by grind
        have cancel : dot q.1 d * (val q v0 / dot q.1 d) = val q v0 := by
          rw [Rat.mul_comm]; exact Rat.div_mul_cancel c.1
        rw [ev, Rat.mul_neg, cancel]
        grind
      · simp only [c, Bool.false_eq_true, ite_false, reduceCtorEq] at e
    rw [this]
    rfl

private theorem allSome_some {α : Type} (cs : List (Option α)) (ls : List α) :
    allSome cs = some ls ↔ cs = ls.map some := by
  induction cs generalizing ls with
  | nil => cases ls <;> simp [allSome]
  | cons c cs ih =>
    cases c with
    | none => simp [allSome]; cases ls <;> simp
    | some c =>
      cases ls with
      | nil => simp [allSome]
      | cons l ls =>
        simp only [allSome, Option.bind_some, List.map_cons, List.cons.injEq, Option.some.injEq]
        constructor
        · intro h
          cases e : allSome cs with
          | none => rw [e] at h; simp at h
          | some ms =>
            rw [e] at h
            simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at h
            exact ⟨h.1, (ih ls).mp (h.2 ▸ e)⟩
        · rintro ⟨rfl, h⟩
          rw [(ih ls).mpr h]
          rfl

private theorem allSome_none {α : Type} (cs : List (Option α)) (h : allSome cs = none) :
    none ∈ cs := by
  induction cs with
  | nil => simp [allSome] at h
  | cons c cs ih =>
    cases c with
    | none => exact List.mem_cons_self
    | some c =>
      simp only [allSome, Option.bind_some, Option.map_eq_none_iff] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem image_iff (k : Nat) (o : Vec) (f : Rat) (lits : List Lit) (z : Rat) :
    (image k o f lits).member z = true ↔
      ∃ v, v.length = k ∧ (∀ l ∈ lits, Lit.holds l v) ∧ dot o v + f = z := by
  unfold image
  cases e : allSome lits with
  | none =>
    simp only [Shape.member, List.contains_nil, bne_self_eq_false, Bool.false_eq_true,
      false_iff, not_exists, not_and]
    intro v _ all
    exact (all none (allSome_none lits e)).elim
  | some ls =>
    rw [(allSome_some lits ls).mp e, cut_iff]
    constructor
    · rintro ⟨v, hv, nz, ov⟩
      refine ⟨v, hv.1, fun l hl => ?_, ov⟩
      obtain ⟨⟨r, c, d⟩, m, rfl⟩ := List.mem_map.mp hl
      exact ⟨((fits_iff _ _ _).mp hv).2 r (List.mem_map.mpr ⟨_, m, rfl⟩),
        nz (c, d) (List.mem_map.mpr ⟨_, m, rfl⟩)⟩
    · rintro ⟨v, len, all, ov⟩
      refine ⟨v, (fits_iff _ _ _).mpr ⟨len, fun r hr => ?_⟩, fun q hq => ?_, ov⟩
      · obtain ⟨⟨r', c, d⟩, m, rfl⟩ := List.mem_map.mp hr
        exact (all (some (r', c, d)) (List.mem_map.mpr ⟨_, m, rfl⟩)).1
      · obtain ⟨⟨r', c, d⟩, m, rfl⟩ := List.mem_map.mp hq
        exact (all (some (r', c, d)) (List.mem_map.mpr ⟨_, m, rfl⟩)).2

/-! ### Unions and the answer set -/

def anyMember (ss : List Shape) (x : Rat) : Bool := ss.any fun s => s.member x

private theorem away (ss : List Shape) (x : Rat) (h : x ∉ ss.flatMap Shape.points) :
    anyMember ss x = ss.any Shape.outside := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    simp only [anyMember, List.any_cons] at ih ⊢
    rw [ih h.2]
    simp [Shape.member, h.1]

/-- Away from every listed point each branch takes its default value. -/
def union (ss : List Shape) : Ratio.Space :=
  ⟨ss.any Shape.outside,
    Fraction.domain (((ss.flatMap Shape.points).filter fun x =>
      anyMember ss x != ss.any Shape.outside).map some)⟩

theorem union_iff (ss : List Shape) (x : Rat) :
    (union ss).holds x ↔ anyMember ss x = true := by
  simp only [union, Ratio.Space.holds, Fraction.domain, List.mem_map, Option.some.injEq,
    exists_eq_right, List.mem_filter, bne_iff_ne]
  by_cases m : x ∈ ss.flatMap Shape.points
  · cases ss.any Shape.outside <;> cases anyMember ss x <;> simp [m]
  · have := away ss x m
    cases e : ss.any Shape.outside <;> simp_all

/-- One shape per branch of the disjunctive normal form. -/
def Problem.shapes (p : Problem) : List Shape :=
  match p.observe.defined with
  | none => []
  | some (o, f) => p.formula.lits.map (image p.size o f)

def Problem.space (p : Problem) : Ratio.Space := union p.shapes

/-- A decision procedure for a single observed value. -/
def Problem.test (p : Problem) (x : Rat) : Bool := anyMember p.shapes x

theorem Problem.holds_iff (p : Problem) (x : Rat) : p.holds x ↔ p.test x = true := by
  unfold Problem.holds Problem.test Problem.shapes
  simp only [Affine.value_eq]
  cases p.observe.defined with
  | none => simp [anyMember]
  | some of =>
    obtain ⟨o, f⟩ := of
    simp only [Option.map_some, Option.some.injEq, anyMember, List.any_map,
      List.any_eq_true, Function.comp_apply, image_iff, Formula.lits_iff]
    constructor
    · rintro ⟨v, len, ⟨br, hb, all⟩, ov⟩
      exact ⟨br, hb, v, len, all, ov⟩
    · rintro ⟨br, hb, v, len, all, ov⟩
      exact ⟨v, len, ⟨br, hb, all⟩, ov⟩

theorem Problem.exact (p : Problem) : p.holds = p.space.holds :=
  funext fun x => propext ((p.holds_iff x).trans (union_iff _ _).symm)

theorem Problem.criterion (p : Problem) (b : Option Rat) :
    ((∃ x, p.holds x) ∧ (∀ x, p.holds x → Fraction.upper b x = true)) ↔
    p.space.outside = false ∧ p.space.exceptions.values ≠ [] ∧
      p.space.exceptions.values.all (Fraction.upper b) = true := by
  rw [p.exact]
  exact p.space.criterion b

end

end Problema.Proportion

namespace Problema.Standard.Ratios

/-- One unknown as before, or several unknowns with an observed quantity. -/
inductive Input where
  | formula (formula : Ratio.Formula) (bound : Option Rat)
  | problem (problem : Proportion.Problem) (bound : Option Rat)

def Input.holds : Input → Rat → Prop
  | .formula e _ => e.holds
  | .problem p _ => p.holds

def Input.space : Input → Ratio.Space
  | .formula e _ => e.space
  | .problem p _ => p.space

def Input.bound : Input → Option Rat
  | .formula _ b | .problem _ b => b

theorem Input.exact (i : Input) : i.holds = i.space.holds := by
  cases i with
  | formula e _ => exact e.exact
  | problem p _ => exact p.exact

def reference (i : Input) : Spec Rat :=
  ⟨none, i.holds, i.space.cost, fun x => Fraction.upper i.bound x = true, .size⟩

def run (i : Input) : Engine Rat :=
  let s := i.space
  ⟨⟨none, s.holds, s.cost, fun x => Fraction.upper i.bound x = true, .size⟩,
    s.choose, s.single, s.enumerate, s.cardinality, s.minimum, s.maximum,
    s.upper i.bound, s.shape⟩

theorem composable : Composable reference run :=
  certify fun i => by
    unfold reference
    rw [i.exact]
    rfl

theorem complete : Complete reference run := composable.1

end Problema.Standard.Ratios
