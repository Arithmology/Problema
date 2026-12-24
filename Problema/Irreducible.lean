import Problema.Exact

namespace Problema.Extension

open Lean.Grind

/- Products of coefficient lists. -/
section
variable {R : Type} [CommRing R] {m : List R}

def plus : List R → List R → List R
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => (a+b) :: plus u v
def times : List R → List R → List R
  | [], _ => []
  | a :: f, h => plus (h.map (a * ·)) (0 :: times f h)

theorem act_plus (u v : List R) (x : Extension m) : act (plus u v) x = add (act u x) (act v x) := by
  induction u generalizing v with
  | nil => exact (zero_add _).symm
  | cons a u ih =>
    cases v with
    | nil => exact (add_zero _).symm
    | cons b v => rw [plus, act, act, act, ih, shift_add]; entries
theorem act_times (f h : List R) (x : Extension m) : act (times f h) x = act f (act h x) := by
  induction f with
  | nil => rfl
  | cons a f ih => rw [times, act_plus, act_map, act, act, ih]; entries

theorem getD_plus (u v : List R) (i : Nat) : (plus u v).getD i 0 = u.getD i 0 + v.getD i 0 := by
  induction u generalizing v i with
  | nil => simp only [plus, List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]; grind
  | cons a u ih =>
    cases v with
    | nil => simp only [plus, List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]; grind
    | cons b v =>
      cases i with
      | zero => rfl
      | succ i => exact ih v i
theorem getD_map (c : R) (f : List R) (i : Nat) : (f.map (c * ·)).getD i 0 = c * f.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases f[i]? <;> simp <;> grind
private theorem times_first (a : R) (f h : List R) :
    (times (a :: f) h).getD 0 0 = a * h.getD 0 0 := by
  rw [times, getD_plus, getD_map]
  simp [List.getD_eq_getElem?_getD]; grind
private theorem times_next (a : R) (f h : List R) (i : Nat) :
    (times (a :: f) h).getD (i+1) 0 = a * h.getD (i+1) 0 + (times f h).getD i 0 := by
  rw [times, getD_plus, getD_map]
  rfl
private theorem times_shift (f h : List R) (i : Nat) :
    (times f (0 :: h)).getD (i+1) 0 = (times f h).getD i 0 := by
  induction f generalizing i with
  | nil => rfl
  | cons a f ih =>
    rw [times_next]
    cases i with
    | zero =>
      rw [times_first]
      cases f with
      | nil => simp [times, List.getD_eq_getElem?_getD]; grind
      | cons => rw [times_first]; simp [List.getD_eq_getElem?_getD]; grind
    | succ i => rw [times_next, ih]; rfl

/-- Lists that act alike in every ring have the same coefficients. -/
theorem coefficients_unique (f h : List R)
    (e : ∀ (m : List R) (v : Extension m), act f v = act h v) (i : Nat) :
    f.getD i 0 = h.getD i 0 := by
  let m : List R := List.replicate (max (max f.length h.length) (i+1)) 0
  have len : m.length = max (max f.length h.length) (i+1) := List.length_replicate
  have := congrArg (fun v => v.coeff i) (e m (constant 1))
  rwa [act_low _ (by omega) _ (by omega), act_low _ (by omega) _ (by omega)] at this
end

section
variable {F : Type} [Field F]

theorem zero_product {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact .inl ha
  · have := Field.mul_inv_cancel ha
    exact .inr (by grind)

/-- Nonzero polynomials over a field have a nonzero product. -/
theorem times_zero (f h : List F) (z : ∀ i, (times f h).getD i 0 = 0) :
    (∀ c ∈ f, c = 0) ∨ (∀ c ∈ h, c = 0) := by
  induction f with
  | nil => exact .inl (by simp)
  | cons a f ih =>
    by_cases ha : a = 0
    · subst ha
      have rest (i : Nat) : (times f h).getD i 0 = 0 := by
        have := z (i+1)
        rw [times_next] at this
        grind
      rcases ih rest with l | r
      · exact .inl (by simpa using l)
      · exact .inr r
    · refine .inr ?_
      clear ih
      induction h with
      | nil => simp
      | cons b h ih =>
        have first := z 0
        rw [times_first] at first
        have hb : b = 0 := (zero_product first).resolve_left ha
        subst hb
        have := ih fun i => (times_shift (a :: f) h i).symm.trans (z (i+1))
        simpa using this
end

/- Exhaustive search over finitely many coefficients. -/
section
variable {R : Type}

def every (all : List R) : Nat → (List R → Bool) → Bool
  | 0, f => f []
  | n+1, f => all.all fun a => every all n fun v => f (a :: v)

theorem every_iff {all : List R} (complete : ∀ a, a ∈ all) (n : Nat) (f : List R → Bool) :
    every all n f = true ↔ ∀ v : List R, v.length = n → f v = true := by
  induction n generalizing f with
  | zero => simp [every]
  | succ n ih =>
    simp only [every, List.all_eq_true, ih]
    constructor
    · intro h v len
      cases v with
      | nil => contradiction
      | cons a v => exact h a (complete a) v (by simpa using len)
    · exact fun h a _ v len => h (a :: v) (by simp [len])

variable [CommRing R] [Exact R]

instance (g f : List R) : Decidable (Divides g f) := letI := Exact.same (R := Extension g); inferInstanceAs (Decidable (_ = _))

/-- No monic polynomial of degree e divides the given one. -/
def clear (all : List R) (m : List R) (e : Nat) : Bool :=
  every all e fun g => !decide (Divides g (m ++ [1]))

def finite (all : List R) (m : List R) : Bool :=
  Nat.blt 0 m.length && (List.range (m.length/2)).all fun k => clear all m (k+1)

/-- Trial division decides irreducibility over a finite ring. -/
theorem finite_iff {all : List R} (complete : ∀ a, a ∈ all) (m : List R) :
    finite all m = true ↔ Irreducible m := by
  simp only [finite, clear, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range,
    every_iff complete, irreducible_iff, Bool.not_eq_true', decide_eq_false_iff_not]
  refine and_congr_right fun _ => ⟨fun h g pos le => ?_, fun h k lt g len => h g (by omega) (by omega)⟩
  exact h (g.length-1) (by omega) g (by omega)
end

/- Polynomials with integer coefficients. -/
section
attribute [local instance] Ring.intCast

def Hom.integers (R : Type) [CommRing R] : Hom Int R :=
  ⟨fun n => (n : R), Ring.intCast_add, Ring.intCast_mul, Ring.intCast_one⟩

private theorem residue_zero {p : Nat} [NeZero p] (n : Int) :
    (Hom.integers (Fin p)).map n = 0 ↔ (p : Int) ∣ n := by
  have nat (k : Nat) : (Fin.ofNat p k : Fin p) = 0 ↔ p ∣ k := by
    rw [Fin.ext_iff, Nat.dvd_iff_mod_eq_zero]
    simp [Fin.ofNat]
  change Fin.intCast n = 0 ↔ _
  rw [Int.ofNat_dvd_left, Fin.intCast]
  split
  · exact nat _
  · rw [← nat]
    exact ⟨fun h => by grind, fun h => by rw [h]; grind⟩

private theorem whole (c : Rat) : (c.num : Rat) = c.den * c := by
  have nz : (c.den : Rat) ≠ 0 := by
    have := c.den_nz
    exact_mod_cast this
  have h : (c.num : Rat) / (c.den : Rat) = c := by
    have := Rat.num_divInt_den c
    rw [Rat.divInt_eq_div] at this
    exact_mod_cast this
  rw [← Rat.div_mul_cancel (a := (c.num : Rat)) nz, h, Rat.mul_comm]

private theorem denominator (g : List Rat) : ∃ (a : Nat) (u : List Int), 0 < a ∧
    u.map (Hom.integers Rat).map = g.map ((a : Rat) * ·) := by
  induction g with
  | nil => exact ⟨1, [], by decide, rfl⟩
  | cons c g ih =>
    obtain ⟨a, u, pos, eq⟩ := ih
    refine ⟨a * c.den, a * c.num :: u.map (c.den * ·), Nat.mul_pos pos c.den_pos, ?_⟩
    have size : ((a * c.den : Nat) : Rat) = a * c.den := Rat.natCast_mul ..
    have step : (c.num : Rat) = c.den * c := whole c
    rw [List.map_cons, List.map_cons, size]
    congr 1
    · change ((a * c.num : Int) : Rat) = _
      rw [Rat.intCast_mul, step]
      change (a : Rat) * _ = _
      grind
    · have := congrArg (List.map ((c.den : Rat) * ·)) eq
      rw [List.map_map, List.map_map] at this
      rw [List.map_map]
      refine Eq.trans (List.map_congr_left fun x _ => ?_) (this.trans (List.map_congr_left fun x _ => ?_))
      · exact Rat.intCast_mul _ _
      · dsimp only [Function.comp_apply]; grind

private theorem divide {p : Nat} (hp : 0 < p) (b : Nat) (u : List Int) (g : List Rat)
    (eq : u.map (Hom.integers Rat).map = g.map (((p * b : Nat) : Rat) * ·))
    (h : ∀ c ∈ u, (p : Int) ∣ c) :
    ∃ v : List Int, v.map (Hom.integers Rat).map = g.map ((b : Rat) * ·) := by
  refine ⟨u.map (· / (p : Int)), ?_⟩
  have nz : (p : Rat) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have cancel (x y : Rat) (e : (p : Rat) * x = p * y) : x = y := by
    have := Rat.inv_mul_cancel _ nz
    grind
  have inj {xs ys : List Rat} (e : xs.map ((p : Rat) * ·) = ys.map ((p : Rat) * ·)) : xs = ys :=
    List.map_inj_right (fun x y e => cancel x y e) |>.mp e
  apply inj
  rw [List.map_map, List.map_map, List.map_map]
  refine Eq.trans (List.map_congr_left fun c hc => ?_) (eq.trans (List.map_congr_left fun x _ => ?_))
  · change (p : Rat) * ((c / (p : Int) : Int) : Rat) = (c : Rat)
    have := Int.mul_ediv_cancel' (h c hc)
    have := congrArg (fun z : Int => (z : Rat)) this
    rwa [Rat.intCast_mul] at this
  · dsimp only [Function.comp_apply]
    rw [Rat.natCast_mul]; grind

private theorem times_cast {R S : Type} [CommRing R] [CommRing S] (φ : Hom R S) (f h : List R) :
    (times f h).map φ.map = times (f.map φ.map) (h.map φ.map) := by
  have sum (u v : List R) : (plus u v).map φ.map = plus (u.map φ.map) (v.map φ.map) := by
    induction u generalizing v with
    | nil => rfl
    | cons a u ih =>
      cases v with
      | nil => rfl
      | cons b v => simp only [plus, List.map_cons, φ.add, ih]
  induction f with
  | nil => rfl
  | cons a f ih =>
    rw [times, sum, List.map_cons, ih, List.map_cons, times, φ.zero, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => φ.mul a x

private theorem getD_cast {R S : Type} [CommRing R] [CommRing S] (φ : Hom R S) (f : List R) (i : Nat) :
    (f.map φ.map).getD i 0 = φ.map (f.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases f[i]? <;> simp [φ.zero]

private theorem times_scaled {R : Type} [CommRing R] (a b : R) (f h : List R) (i : Nat) :
    (times (f.map (a * ·)) (h.map (b * ·))).getD i 0 = a*b*(times f h).getD i 0 := by
  induction f generalizing i with
  | nil => simp [times, List.getD_eq_getElem?_getD]; grind
  | cons c f ih =>
    cases i with
    | zero => rw [List.map_cons, times_first, times_first, getD_map]; grind
    | succ i => rw [List.map_cons, times_next, times_next, getD_map, ih]; grind

/-- Gauss. A monic rational factor of a monic integer polynomial is integral. -/
private theorem gauss (m : List Int) (f h : List Rat)
    (eq : ∀ i, (times (f ++ [1]) (h ++ [1])).getD i 0 = (((m ++ [1]).getD i 0 : Int) : Rat))
    (n a b : Nat) (size : a + b ≤ n) (ha : 0 < a) (hb : 0 < b) (u v : List Int)
    (hu : u.map (Hom.integers Rat).map = (f ++ [1]).map ((a : Rat) * ·))
    (hv : v.map (Hom.integers Rat).map = (h ++ [1]).map ((b : Rat) * ·)) :
    ∃ w : List Int, w.map (Hom.integers Rat).map = f ++ [1] := by
  induction n generalizing a b u v with
  | zero => omega
  | succ n ih =>
    by_cases one : a = 1
    · subst one
      refine ⟨u, hu.trans ?_⟩
      have : (fun x : Rat => ((1 : Nat) : Rat) * x) = id := by
        funext x; change (1 : Rat) * x = x; exact Rat.one_mul x
      rw [this, List.map_id]
    obtain ⟨p, hp, k, rfl⟩ := Prime.exists_dvd a (by omega)
    have pos : 0 < p := by have := hp.1; omega
    have smaller (x : Nat) (hx : 0 < x) : x < p*x := by
      have := Nat.mul_le_mul_right x (show 2 ≤ p from hp.1)
      omega
    have product (i : Nat) : (times u v).getD i 0 = (p*k : Nat) * (b : Int) * (m ++ [1]).getD i 0 := by
      apply Rat.intCast_inj.mp
      have e := getD_cast (Hom.integers Rat) (times u v) i
      rw [times_cast, hu, hv, times_scaled, eq] at e
      refine Eq.trans e.symm ?_
      rw [Rat.intCast_mul, Rat.intCast_mul]
      rfl
    letI : NeZero p := ⟨by omega⟩
    letI := Residue.field hp
    have zero (i : Nat) : (times (u.map (Hom.integers (Fin p)).map) (v.map (Hom.integers (Fin p)).map)).getD i 0 = 0 := by
      rw [← times_cast, getD_cast]
      apply (residue_zero _).mpr
      rw [product, Int.natCast_mul, Int.mul_assoc, Int.mul_assoc]
      exact Int.dvd_mul_right ..
    have positive (x : Nat) (h : 0 < p*x) : 0 < x := Nat.pos_of_mul_pos_left h
    rcases times_zero _ _ zero with l | r
    · have all (c) (hc : c ∈ u) : (p : Int) ∣ c :=
        (residue_zero c).mp (l _ (List.mem_map_of_mem hc))
      obtain ⟨w, hw⟩ := divide pos k u _ hu all
      have := positive k ha
      have := smaller k this
      exact ih k b (by omega) (by omega) hb w v hw hv
    · have all (c) (hc : c ∈ v) : (p : Int) ∣ c :=
        (residue_zero c).mp (r _ (List.mem_map_of_mem hc))
      have last : ((b : Int)) ∈ v := by
        have mem : (b : Rat) ∈ v.map (Hom.integers Rat).map := by
          rw [hv]
          exact List.mem_map.mpr ⟨1, by simp, Rat.mul_one _⟩
        obtain ⟨c, hc, e⟩ := List.mem_map.mp mem
        have : c = b := Rat.intCast_inj.mp e
        exact this ▸ hc
      obtain ⟨j, rfl⟩ := Int.ofNat_dvd.mp (all _ last)
      obtain ⟨w, hw⟩ := divide pos j v _ hv all
      have := positive j hb
      have := smaller j this
      exact ih (p*k) j (by omega) ha (by omega) u w hu hw

theorem Divides.integral {m : List Int} {g : List Rat} (pos : 0 < g.length)
    (lt : g.length < m.length) (h : Divides g (m.map (Hom.integers Rat).map ++ [1])) :
    ∃ w : List Int, w.map (Hom.integers Rat).map = g ∧ Divides w (m ++ [1]) := by
  obtain ⟨u, _, _, all⟩ := h.cofactor pos (by simpa using lt)
  have eq (i : Nat) : (times (g ++ [1]) (u ++ [1])).getD i 0 = (((m ++ [1]).getD i 0 : Int) : Rat) := by
    have e := coefficients_unique (times (g ++ [1]) (u ++ [1])) ((m ++ [1]).map (Hom.integers Rat).map)
      (fun k v => by
        rw [act_times, act_act, ← all, List.map_append]
        rfl) i
    rw [e, getD_cast]; rfl
  obtain ⟨a, x, ha, hx⟩ := denominator (g ++ [1])
  obtain ⟨b, y, hb, hy⟩ := denominator (u ++ [1])
  obtain ⟨w, hw⟩ := gauss m g u eq _ a b (Nat.le_refl _) ha hb x y hx hy
  obtain ⟨w, one, rfl, hg, h1⟩ := List.map_eq_append_iff.mp hw
  refine ⟨w, hg, ?_⟩
  apply ((Hom.integers Rat).divides_iff (fun a h => Rat.intCast_inj.mp h)).mp
  rw [hg, List.map_append]
  exact h
end
end Problema.Extension
