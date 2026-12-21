import Problema.Standard

namespace Problema.Factors

/-- Internally highest power first. The external columns are reversed once. -/
abbrev Poly := List Rat

def eval (x : Rat) : Poly → Rat
  | [] => 0
  | c :: p => c*x^p.length + eval x p

def trim : Poly → Poly
  | [] => []
  | c :: p => if c = 0 then trim p else c :: p

theorem eval_trim (x : Rat) (p : Poly) : eval x (trim p) = eval x p := by
  induction p with
  | nil => rfl
  | cons c p ih => by_cases h : c = 0 <;> simp [trim,h,ih,eval,Rat.zero_add]

private theorem shorter (p : Poly) : (trim p).length ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons c p ih => rw [trim]; split <;> simp <;> omega

private theorem fixed (p : Poly) : trim (trim p) = trim p := by
  induction p with
  | nil => rfl
  | cons c p ih => by_cases h : c = 0 <;> simp [trim,h,ih]

/-- Divide by X-a, with current leading coefficient b. -/
def synthetic (a : Rat) : Rat → Poly → Poly × Rat
  | b, [] => ([],b)
  | b, c :: cs =>
    let (q,r) := synthetic a (b*a+c) cs
    (b :: q,r)

private theorem syn_length (a b : Rat) (p : Poly) :
    (synthetic a b p).1.length = p.length := by
  induction p generalizing b with
  | nil => rfl
  | cons c p ih => simp [synthetic,ih]

theorem reconstruction (a b x : Rat) (p : Poly) :
    eval x (b :: p) = (x-a)*eval x (synthetic a b p).1 + (synthetic a b p).2 := by
  induction p generalizing b with
  | nil => simp [synthetic,eval,Rat.zero_add,Rat.add_zero]
  | cons c p ih =>
    specialize ih (b*a+c)
    rw [eval] at ih
    simp only [synthetic,eval,List.length_cons,syn_length,Rat.pow_succ]
    grind

theorem remainder (a b : Rat) (p : Poly) : (synthetic a b p).2 = eval a (b :: p) := by
  rw [reconstruction a]; grind

/-- A polynomial vanishing on a rational ray has only zero coefficients.
    Remove one root beyond the cutoff and apply induction to the quotient. -/
private theorem vanishing (p : Poly) (lo : Rat) (h : ∀ x, lo < x → eval x p = 0) :
    trim p = [] := by
  induction p using WellFounded.induction (measure (fun r : Poly => r.length)).wf generalizing lo with
  | h p ih =>
    match p with
    | [] => rfl
    | [b] =>
      have t := h (lo+1) (by grind)
      simp [eval,Rat.add_zero] at t
      simp [t,trim]
    | b :: c :: cs =>
      let a := lo + 1
      have ha : lo < a := by unfold a; grind
      have z := (remainder a b (c :: cs)).trans (h a ha)
      have q := ih (synthetic a b (c :: cs)).1 (by change _ < List.length (_ :: _ :: _); simp [syn_length]) a (by
        intro x hx
        have u := h x (by grind)
        rw [reconstruction a,z,Rat.add_zero] at u
        exact (Rat.mul_eq_zero.mp u).resolve_left (by grind))
      have hb : b = 0 := by
        simp only [synthetic,trim] at q
        split at q <;> simp_all only [List.cons_ne_nil]
      subst b
      rw [trim,ite_eq_left rfl]
      exact ih (c :: cs) (by change _ < List.length (_ :: _ :: _); simp) lo (fun x hx => by
        simpa [eval,Rat.zero_add] using h x hx)

/-- Add c times p to q, aligning leading powers and shifting p as needed. -/
def axpy (c : Rat) : Poly → Poly → Poly
  | a :: p, b :: q => (c*a+b) :: axpy c p q
  | _, q => q

private theorem length_axpy (c : Rat) (p q : Poly) : (axpy c p q).length = q.length := by
  induction p generalizing q with
  | nil => simp [axpy]
  | cons a p ih => cases q <;> simp [axpy,ih]

private theorem pow_add (x : Rat) (m n : Nat) : x^(m+n) = x^m * x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ x n,Rat.mul_assoc]

private theorem eval_axpy (x c : Rat) (p q : Poly) (h : p.length ≤ q.length) :
    eval x (axpy c p q) = c * eval x p * x^(q.length-p.length) + eval x q := by
  induction p generalizing q with
  | nil => simp [axpy,eval,Rat.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at h
      have pow : x^q.length = x^p.length * x^(q.length-p.length) := by
        rw [← pow_add,Nat.add_sub_of_le h]
      simp only [axpy,eval,length_axpy,ih q h,List.length_cons,Nat.succ_sub_succ_eq_sub]
      grind

private theorem equal_rows (p q : Poly) (len : p.length = q.length)
    (h : trim (axpy (-1) q p) = []) : p = q := by
  induction p generalizing q with
  | nil => simpa using len.symm
  | cons a p ih =>
    cases q with
    | nil => simp at len
    | cons b q =>
      rw [axpy,trim] at h
      split at h
      · rw [ih q (by simpa using len) h,show a = b by grind]
      · contradiction

private def pad (n : Nat) (p : Poly) := List.replicate (n - p.length) (0 : Rat) ++ p

private theorem strip (n : Nat) (p : Poly) : trim (pad n p) = trim p := by
  unfold pad
  induction n - p.length with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,trim,ih]

private theorem padded (n : Nat) (p : Poly) (h : p.length ≤ n) : (pad n p).length = n := by
  simp [pad]; omega

private def diff (p q : Poly) :=
  let n := max p.length q.length
  axpy (-1) (pad n q) (pad n p)

private theorem eval_diff (x : Rat) (p q : Poly) : eval x (diff p q) = eval x p - eval x q := by
  have E (n : Nat) (r : Poly) : eval x (pad n r) = eval x r := by
    rw [← eval_trim,strip,eval_trim]
  have hp := padded _ p (Nat.le_max_left p.length q.length)
  have hq := padded _ q (Nat.le_max_right p.length q.length)
  unfold diff
  dsimp only
  rw [eval_axpy _ _ _ _ (by omega),hp,hq,E,E,Nat.sub_self,Rat.pow_zero]
  grind

theorem identity (p q : Poly) : trim p = trim q ↔ ∀ x, eval x p = eval x q := by
  constructor
  · intro h x
    rw [← eval_trim x p,h,eval_trim]
  intro h
  have z := vanishing (diff p q) 0 (fun x _ => by rw [eval_diff,h]; grind)
  let n := max p.length q.length
  have e := equal_rows (pad n p) (pad n q)
    (by rw [padded _ p (Nat.le_max_left ..),padded _ q (Nat.le_max_right ..)]) z
  rw [← strip n p,e,strip]

/-- Multiply by a nonempty polynomial b :: d. -/
def times (b : Rat) (d : Poly) : Poly → Poly
  | [] => List.replicate d.length 0
  | c :: p => (c*b) :: axpy c d (times b d p)

private theorem length_times (b : Rat) (d p : Poly) :
    (times b d p).length = p.length + d.length := by
  induction p with
  | nil => simp [times]
  | cons c p ih => simp [times,length_axpy,ih]; omega

theorem product (b x : Rat) (d p : Poly) :
    eval x (times b d p) = eval x (b :: d) * eval x p := by
  induction p with
  | nil =>
    have t (n : Nat) : eval x (List.replicate n 0) = 0 := by
      induction n <;> simp_all [List.replicate_succ,eval,Rat.zero_add]
    simp [times,t,eval]
  | cons c p ih =>
    rw [times,eval,length_axpy,eval_axpy _ _ _ _ (by rw [length_times]; omega),
      length_times, Nat.add_sub_cancel,pow_add,ih,eval,eval]
    grind

def expand : List Poly → Poly
  | [] => [1]
  | [] :: _ => []
  | (b :: d) :: ps => times b d (expand ps)

theorem factorization (p : Poly) (ps : List Poly) :
    trim p = trim (expand ps) ↔ ∀ x, eval x p = (ps.map (eval x)).prod := by
  have E (x : Rat) : eval x (expand ps) = (ps.map (eval x)).prod := by
    induction ps with
    | nil => simp [expand,eval,Rat.add_zero]
    | cons q ps ih =>
      cases q with
      | nil => simp [expand,eval]
      | cons b d => rw [expand,product,ih,List.map_cons,List.prod_cons]
  simp only [identity,E]

/-- Long division from the leading term. Each step removes one position,
    without repeatedly normalizing interior zero coefficients. -/
def long (b : Rat) (d : Poly) : Nat → Poly → Poly × Poly
  | 0, p => ([],p)
  | _+1, [] => ([],[])
  | n+1, a :: p =>
    if d.length ≤ p.length then
      let c := a/b
      let (q,r) := long b d n (axpy (-c) d p)
      (c :: q,r)
    else ([],a :: p)

private theorem long_correct (b : Rat) (d : Poly) (hb : b ≠ 0) (n : Nat) (p : Poly)
    (len : p.length ≤ n) :
    (long b d n p).1.length = p.length - d.length ∧
    (long b d n p).2.length ≤ d.length ∧
    ∀ x, eval x p = eval x (b :: d) * eval x (long b d n p).1 + eval x (long b d n p).2 := by
  induction n generalizing p with
  | zero =>
    have : p = [] := by simpa using len
    simp [this,long,eval,Rat.zero_add]
  | succ n ih =>
    cases p with
    | nil => simp [long,eval,Rat.zero_add]
    | cons a p =>
      rw [long]
      split
      · rename_i h
        have L : (axpy (-(a/b)) d p).length = p.length := length_axpy ..
        obtain ⟨lenq,lenr,E⟩ := ih (axpy (-(a/b)) d p) (by simp at len; omega)
        rw [L] at lenq
        refine ⟨by simp; omega,lenr,fun x => ?_⟩
        specialize E x
        rw [eval_axpy _ _ _ _ h,eval] at E
        dsimp only
        rw [eval,eval,eval,lenq]
        have pow : x^p.length = x^d.length * x^(p.length-d.length) := by
          rw [← pow_add,Nat.add_sub_of_le h]
        have div := Rat.div_mul_cancel (a := a) hb
        grind
      · simp [eval,Rat.zero_add]; omega

/-- Canonical polynomials for the Euclidean quotient and remainder. -/
def divide (p d : Poly) : Poly × Poly :=
  match trim d with
  | [] => ([],[])
  | b :: ds =>
    let (q,r) := long b ds p.length p
    (trim q, trim r)

def Division (p d : Poly) (qr : Poly × Poly) : Prop :=
  trim qr.1 = qr.1 ∧ trim qr.2 = qr.2 ∧ qr.2.length < (trim d).length ∧
  ∀ x, eval x p = eval x d * eval x qr.1 + eval x qr.2

private theorem leading {b : Rat} {d : Poly} (h : trim (b :: d) = b :: d) : b ≠ 0 := by
  intro z
  rw [trim,ite_eq_left z] at h
  have := shorter d
  rw [h] at this
  simp at this; omega

theorem division (p d : Poly) (hd : trim d ≠ []) : Division p d (divide p d) := by
  cases h : trim d with
  | nil => contradiction
  | cons b ds =>
    have nz : b ≠ 0 := leading (by rw [← h,fixed])
    obtain ⟨_,bound,E⟩ := long_correct b ds nz _ p (Nat.le_refl _)
    simp only [Division,divide,h,fixed,eval_trim,true_and,List.length_cons]
    exact ⟨Nat.lt_succ_of_le (Nat.le_trans (shorter _) bound), fun x => by
      rw [← eval_trim x d,h]; exact E x⟩

private theorem high (d q r : Poly) (h : r.length < (trim d).length)
    (e : ∀ x, eval x r = eval x d * eval x q) : trim q = [] := by
  cases hd : trim d with
  | nil => simp [hd] at h
  | cons b ds =>
    have hb := fixed d
    rw [hd] at hb
    cases hq : trim q with
    | nil => rfl
    | cons c cs =>
      have hc := fixed q
      rw [hq] at hc
      have z : c*b ≠ 0 := fun u => (Rat.mul_eq_zero.mp u).elim (leading hc) (leading hb)
      have t := (identity r (times b ds (c :: cs))).mpr (fun x => by
        rw [product,e,← eval_trim x d,hd,← eval_trim x q,hq])
      rw [times,trim.eq_2 (c*b),ite_eq_right z] at t
      have := shorter r
      rw [t,List.length_cons,length_axpy,length_times] at this
      rw [hd,List.length_cons] at h
      omega

theorem division_unique (p d : Poly) (u v : Poly × Poly) (h : Division p d u)
    (k : Division p d v) : u = v := by
  obtain ⟨uq,ur,hu,E⟩ := h
  obtain ⟨vq,vr,hv,F⟩ := k
  have z := high d (diff u.1 v.1) (diff v.2 u.2) (by
    simp only [diff,length_axpy,pad,List.length_append,List.length_replicate]; omega)
    (fun x => by rw [eval_diff,eval_diff]; specialize E x; specialize F x; grind)
  have eq : u.1 = v.1 := by
    rw [← uq,← vq,identity]
    intro x
    have H := eval_trim x (diff u.1 v.1)
    rw [z,eval,eval_diff] at H
    grind
  apply Prod.ext eq
  rw [← ur,← vr,identity]
  intro x
  specialize E x
  specialize F x
  rw [eq] at E
  grind

theorem divides_iff (p d : Poly) (hd : trim d ≠ []) :
    (∃ q, ∀ x, eval x p = eval x d * eval x q) ↔ (divide p d).2 = [] := by
  obtain ⟨_,_,_,E⟩ := division p d hd
  constructor
  · rintro ⟨q,h⟩
    have H : Division p d (trim q,[]) := by
      refine ⟨fixed q,rfl,List.length_pos_iff.mpr hd,fun x => ?_⟩
      simp only [h,eval_trim,eval,Rat.add_zero]
    rw [division_unique _ _ _ _ (division p d hd) H]
  · intro h
    exact ⟨(divide p d).1,fun x => by rw [E,h,eval,Rat.add_zero]⟩

/-- Divisibility by a power of X-a, allowing an arbitrary rational cofactor. -/
def HasPower (p : Poly) (a : Rat) (k : Nat) :=
  ∃ q, ∀ x, eval x p = (x-a)^k * eval x q

private def linear (a : Rat) (q : Poly) : Nat → Poly
  | 0 => q
  | k+1 => times 1 [-a] (linear a q k)

private theorem linear_eval (x a : Rat) (q : Poly) (k : Nat) :
    eval x (linear a q k) = (x-a)^k * eval x q := by
  induction k with
  | zero => simp [linear]
  | succ k ih =>
    rw [linear,product,ih,Rat.pow_succ]
    simp only [eval,List.length_cons,List.length_nil,Rat.pow_succ,Rat.pow_zero]
    grind

theorem power_succ (b a : Rat) (p : Poly) (k : Nat) :
    HasPower (b :: p) a (k+1) ↔
      (synthetic a b p).2 = 0 ∧ HasPower (synthetic a b p).1 a k := by
  constructor
  · rintro ⟨q,h⟩
    have z : (synthetic a b p).2 = 0 := by
      rw [remainder,h,Rat.pow_succ]; grind
    refine ⟨z,q,fun x => ?_⟩
    have H := vanishing (diff (synthetic a b p).1 (linear a q k)) a (by
      intro y hy
      specialize h y
      rw [reconstruction a,z,Rat.pow_succ] at h
      rw [eval_diff,linear_eval]
      apply (Rat.mul_eq_zero.mp (show (y-a)*_ = 0 from ?_)).resolve_left (by grind)
      grind)
    have E := eval_trim x (diff (synthetic a b p).1 (linear a q k))
    rw [H,eval,eval_diff,linear_eval] at E
    grind
  · rintro ⟨z,q,h⟩
    exact ⟨q,fun x => by rw [reconstruction a,z,h,Rat.pow_succ]; grind⟩

def order (a : Rat) : Nat → Poly → Nat
  | 0, _ | _+1, [] => 0
  | n+1, b :: p =>
    let (q,r) := synthetic a b p
    if r = 0 then order a n q + 1 else 0

/-- Exact multiplicity is the greatest exponent admitting a polynomial cofactor. -/
theorem multiplicity (a : Rat) (n : Nat) (p : Poly) (h : trim p = p) (ne : p ≠ [])
    (len : p.length ≤ n) (k : Nat) : HasPower p a k ↔ k ≤ order a n p := by
  induction n generalizing p k with
  | zero => simp [ne] at len
  | succ n ih =>
    cases p with
    | nil => contradiction
    | cons b p =>
      cases k with
      | zero => exact iff_of_true ⟨b :: p,fun x => by simp⟩ (Nat.zero_le _)
      | succ k =>
        rw [power_succ,order]
        dsimp only
        by_cases z : (synthetic a b p).2 = 0
        · rw [ite_eq_left z,and_iff_right z,Nat.succ_le_succ_iff]
          have hb := leading h
          cases p with
          | nil => exact (hb z).elim
          | cons c cs =>
            exact ih _ (by simp [synthetic,trim,hb]) (by simp [synthetic])
              (by rw [syn_length]; simpa using len) k
        · simp [z]

abbrev Column := List (Option Rat)

def column (xs : Column) : Option Poly := (xs.mapM id).map List.reverse

def coefficient (p : Poly) (j : Nat) : Rat := p.reverse[j]?.getD 0

/-- Euclidean division agrees with evaluation even for the zero polynomial. -/
theorem linear_remainder (p : Poly) (a : Rat) :
    coefficient (divide p [1,-a]).2 0 = eval a p := by
  obtain ⟨_,_,len,E⟩ := division p [1,-a] (by simp [trim])
  have z : eval a [1,-a] = 0 := by simp [eval]; grind
  rw [E a,z,Rat.zero_mul,Rat.zero_add]
  generalize (divide p [1,-a]).2 = r at len ⊢
  cases r with
  | nil => rfl
  | cons c r =>
    cases r with
    | nil => simp [coefficient,eval,Rat.add_zero]
    | cons b bs =>
      change bs.length + 1 + 1 < 2 at len
      omega

inductive Query where
  | quotient (d : Column) (j : Nat)
  | remainder (d : Column) (j : Nat)
  | divisible (d : Column)
  | residue (a : Option Rat)
  | multiplicity (a : Option Rat)
  | reconstruct (ps : List Column)

open Classical in
noncomputable def directDivision (p d : Poly) : Poly × Poly :=
  if h : ∃ qr, Division p d qr then h.choose else ([],[])

def IsOrder (p : Poly) (a : Rat) (m : Nat) := ∀ k, HasPower p a k ↔ k ≤ m

open Classical in
noncomputable def directOrder (p : Poly) (a : Rat) : Nat :=
  if h : ∃ m, IsOrder p a m then h.choose else 0

private theorem direct_order (p : Poly) (a : Rat) (ne : trim p ≠ []) :
    directOrder (trim p) a = order a (trim p).length (trim p) := by
  have E : IsOrder (trim p) a (order a (trim p).length (trim p)) :=
    multiplicity a _ _ (fixed p) ne (Nat.le_refl _)
  have ex : ∃ m, IsOrder (trim p) a m := ⟨_,E⟩
  rw [directOrder,dite_eq_left ex]
  exact Nat.le_antisymm ((E _).mp ((ex.choose_spec _).mpr (Nat.le_refl _)))
    ((ex.choose_spec _).mp ((E _).mpr (Nat.le_refl _)))

def divisor (xs : Column) : Option Poly := (column xs).filter (fun d => trim d != [])

def residue (a : Rat) : Poly → Rat
  | [] => 0
  | b :: p => (synthetic a b p).2

open Classical in
noncomputable def Query.read (p : Poly) : Query → Option Rat
  | .quotient d j => (divisor d).map fun v => coefficient (directDivision p v).1 j
  | .remainder d j => (divisor d).map fun v => coefficient (directDivision p v).2 j
  | .divisible d => (divisor d).map fun v =>
      if ∃ q, ∀ x, eval x p = eval x v * eval x q then 1 else 0
  | .residue a => a.map fun x => eval x p
  | .multiplicity a => if trim p = [] then none else
      a.map fun x => (directOrder (trim p) x : Rat)
  | .reconstruct ps => (ps.mapM column).map fun ds =>
      if ∀ x, eval x p = (ds.map (eval x)).prod then 1 else 0

def Query.eval (p : Poly) : Query → Option Rat
  | .quotient d j => (divisor d).map fun v => coefficient (divide p v).1 j
  | .remainder d j => (divisor d).map fun v => coefficient (divide p v).2 j
  | .divisible d => (divisor d).map fun v => if (divide p v).2 = [] then 1 else 0
  | .residue a => a.map fun x => Factors.residue x p
  | .multiplicity a => if trim p = [] then none else
      a.map fun x => (order x (trim p).length (trim p) : Rat)
  | .reconstruct ps => (ps.mapM column).map fun ds => if trim p = trim (expand ds) then 1 else 0

theorem Query.correct (p : Poly) (q : Query) : q.read p = q.eval p := by
  have D (d : Column) (v : Poly) (h : divisor d = some v) : trim v ≠ [] := by
    simpa [divisor,Option.filter_eq_some_iff] using (Option.filter_eq_some_iff.mp h).2
  have E (d : Column) (v : Poly) (h : divisor d = some v) : directDivision p v = divide p v := by
    have good := division p v (D d v h)
    have ex : ∃ qr, Division p v qr := ⟨_,good⟩
    rw [directDivision,dite_eq_left ex]
    exact division_unique p v _ _ ex.choose_spec good
  cases q with
  | quotient d j | remainder d j =>
    rw [read,eval]
    cases h : divisor d with
    | none => rfl
    | some v => simp only [Option.map_some,E d v h]
  | divisible d =>
    rw [read,eval]
    cases h : divisor d with
    | none => rfl
    | some v => simp only [Option.map_some,divides_iff p v (D d v h)]
  | residue a =>
    cases p <;> simp only [read,eval,Factors.residue,Factors.remainder,Factors.eval]
  | multiplicity a =>
    by_cases h : trim p = []
    · simp [read,eval,h]
    · simp only [read,eval,direct_order p _ h]
  | reconstruct ps => simp only [read,eval,← factorization]

noncomputable def reading (cs : Column) (qs : List Query) :=
  match column cs with
  | none => []
  | some p => qs.map (Query.read p)

def solve (cs : Column) (qs : List Query) :=
  match column cs with
  | none => []
  | some p => qs.map (Query.eval p)

theorem exact (cs : Column) (qs : List Query) : reading cs qs = solve cs qs := by
  have E (p : Poly) : Query.read p = Query.eval p := funext (Query.correct p)
  simp only [reading,solve,E]

end Problema.Factors

namespace Problema.Standard.Factorizations

structure Input where
  polynomial : Factors.Column
  queries : List Factors.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Factors.reading i.polynomial i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Factors.solve i.polynomial i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Factors.exact i.polynomial i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Factorizations
