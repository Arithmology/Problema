import Problema.Standard

namespace Problema.PolynomialRoot

/-- Rational coefficients in ascending order, including any padding zeros. -/
def eval (x : Rat) : List Rat → Rat
  | [] => 0
  | c :: cs => c + x * eval x cs

def common : List Rat → Nat
  | [] => 1
  | c :: cs => c.den.lcm (common cs)

def scaled (d : Nat) (cs : List Rat) : List Int :=
  cs.map fun c => c.num * ↑(d / c.den)

def clearDen (cs : List Rat) := scaled (common cs) cs

private theorem covers (cs : List Rat) :
    common cs ≠ 0 ∧ ∀ c ∈ cs, c.den ∣ common cs := by
  induction cs with
  | nil => simp [common]
  | cons c cs ih =>
    refine ⟨Nat.lcm_ne_zero c.den_nz ih.1, ?_⟩
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih.2 q h) (Nat.dvd_lcm_right ..)

private theorem num (q : Rat) : q * q.den = q.num := by
  have h := q.num_divInt_den
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at h
  have cancel := Rat.div_mul_cancel (a := (q.num : Rat)) (b := q.den) (by simp [q.den_nz])
  rwa [h] at cancel

private theorem scaled_coeff (q : Rat) {d : Nat} (h : q.den ∣ d) :
    ((q.num * ↑(d / q.den) : Int) : Rat) = q * d := by
  rw [Rat.intCast_mul,Rat.intCast_natCast,← num q,Rat.mul_assoc,← Rat.natCast_mul,
    Nat.mul_div_cancel' h]

theorem clearDen_eval (cs : List Rat) (x : Rat) :
    eval x ((clearDen cs).map Int.cast) = eval x cs * common cs := by
  suffices ∀ d : Nat, (∀ c ∈ cs, c.den ∣ d) →
      eval x ((scaled d cs).map Int.cast) = eval x cs * d from this _ (covers cs).2
  induction cs with
  | nil => simp [scaled,eval,Rat.zero_mul]
  | cons c cs ih =>
    intro d h
    change eval x (↑(c.num * ↑(d / c.den) : Int) :: (scaled d cs).map Int.cast) = _
    rw [eval,eval,scaled_coeff _ (h c (by simp)),ih d (fun q hq => h q (by simp [hq])),
      Rat.add_mul,Rat.mul_assoc]

/-- Homogeneous Horner evaluation and the next power of the denominator. -/
def homogeneous (x : Rat) : List Int → Int × Int
  | [] => (0, 1)
  | c :: cs =>
    let (v, p) := homogeneous x cs
    (c * p + x.num * v, p * x.den)

private theorem powers (x : Rat) (cs : List Int) :
    (homogeneous x cs).2 = (x.den : Int)^cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [homogeneous,ih,List.length_cons,Int.pow_succ]

theorem homogeneous_eval (x : Rat) (cs : List Int) :
    ((homogeneous x cs).1 : Rat) * x.den = eval x (cs.map Int.cast) * (x.den : Rat)^cs.length := by
  induction cs with
  | nil => simp [homogeneous,eval,Rat.zero_mul]
  | cons c cs ih =>
    simp only [homogeneous,Rat.intCast_add,Rat.intCast_mul,powers,
      Rat.intCast_pow,Rat.intCast_natCast,List.map_cons,List.length_cons,Rat.pow_succ,eval]
    rw [Rat.add_mul, Rat.mul_assoc (x.num : Rat), ih, ← num x]
    grind

theorem root_test (x : Rat) (cs : List Int) :
    (homogeneous x cs).1 = 0 ↔ eval x (cs.map Int.cast) = 0 := by
  have h := congrArg (· = (0 : Rat)) (homogeneous_eval x cs)
  have ne : (x.den : Rat)^cs.length ≠ 0 := by
    rw [← Rat.natCast_pow,ne_eq,Rat.natCast_eq_zero_iff]
    exact Nat.ne_of_gt (Nat.pow_pos x.den_pos)
  simpa only [Rat.mul_eq_zero,ne,Rat.natCast_eq_zero_iff,x.den_nz,Rat.intCast_eq_zero_iff,
    or_false,eq_iff_iff] using h

/-- Absolute first nonzero coefficient, after removing any power of X. -/
def low : List Int → Nat
  | [] => 0
  | c :: cs => if c = 0 then low cs else c.natAbs

theorem low_zero (cs : List Int) : low cs = 0 ↔ ∀ c ∈ cs, c = 0 := by
  induction cs with
  | nil => simp [low]
  | cons c cs ih => by_cases h : c = 0 <;> simp [low,h,ih]

theorem numerator_dvd (x : Rat) (hx : x ≠ 0) (cs : List Int)
    (h : eval x (cs.map Int.cast) = 0) : x.num.natAbs ∣ low cs := by
  induction cs with
  | nil => exact Nat.dvd_zero _
  | cons c cs ih =>
    rw [low]
    split
    · rename_i hc
      simp only [List.map_cons,hc,Rat.intCast_zero,eval,Rat.zero_add,Rat.mul_eq_zero,
        hx,false_or] at h
      exact ih h
    · have eq := (root_test x (c :: cs)).mpr h
      simp only [homogeneous,powers] at eq
      have hd : x.num ∣ c * (x.den : Int)^cs.length := by
        exact ⟨-(homogeneous x cs).1, by rw [Int.mul_neg]; omega⟩
      have hd' := Int.natAbs_dvd_natAbs.mpr hd
      rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hd'
      exact (x.reduced.pow_right cs.length).dvd_of_dvd_mul_right hd'

private theorem snoc (x c : Rat) (cs : List Rat) :
    eval x (cs ++ [c]) = eval x cs + x^cs.length * c := by
  induction cs with
  | nil => simp [eval,Rat.zero_add,Rat.mul_zero,Rat.add_zero]
  | cons a cs ih =>
    rw [List.cons_append,eval,ih,eval,List.length_cons,Rat.pow_succ]
    grind

theorem reciprocal (x : Rat) (hx : x ≠ 0) (cs : List Rat) :
    eval x cs * (x⁻¹)^cs.length = x⁻¹ * eval x⁻¹ cs.reverse := by
  induction cs with
  | nil => simp [eval,Rat.mul_zero]
  | cons c cs ih =>
    rw [List.reverse_cons,snoc,List.length_reverse,eval,List.length_cons,Rat.pow_succ]
    have := Rat.mul_inv_cancel x hx
    grind

/-- Rational root theorem for any degree, including zero padding at both ends. -/
theorem divisibility (cs : List Int) (x : Rat) (hx : x ≠ 0)
    (h : eval x (cs.map Int.cast) = 0) :
    x.num.natAbs ∣ low cs ∧ x.den ∣ low cs.reverse := by
  refine ⟨numerator_dvd x hx cs h, ?_⟩
  have ne : x⁻¹ ≠ 0 := by
    intro he
    have := Rat.mul_inv_cancel x hx
    simp [he,Rat.mul_zero] at this
  have eq := reciprocal x hx (cs.map Int.cast)
  rw [h,Rat.zero_mul,← List.map_reverse,eq_comm,Rat.mul_eq_zero,or_iff_right ne] at eq
  have hd := numerator_dvd x⁻¹ ne cs.reverse eq
  simpa only [Rat.num_inv,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_sign_of_ne_zero
    (mt Rat.num_eq_zero.mp hx),Nat.one_mul] using hd

/-- Pair small divisors with their complements, testing only up to the square root. -/
def divisors (n : Nat) : List Nat :=
  (List.range n.sqrt).flatMap fun i =>
    let k := i+1
    if n % k = 0 then if k*k = n then [k] else [k,n/k] else []

theorem divisor_mem {d n : Nat} (hn : n ≠ 0) (h : d ∣ n) : d ∈ divisors n := by
  have pair (k : Nat) (hk : k ∣ n) (le : k ≤ n.sqrt) :
      k ∈ divisors n ∧ n/k ∈ divisors n := by
    cases k with
    | zero => simp [hn] at hk
    | succ k =>
      have mem : k ∈ List.range n.sqrt := List.mem_range.mpr le
      constructor <;> refine List.mem_flatMap.mpr ⟨k,mem,?_⟩ <;>
        simp only [Nat.mod_eq_zero_of_dvd hk,↓reduceIte]
      · split <;> simp
      · split
        · rename_i hsq
          exact List.mem_singleton.mpr (Nat.div_eq_of_eq_mul_left (by omega) hsq.symm)
        · simp
  by_cases le : d ≤ n.sqrt
  · exact (pair d h le).1
  have small : n/d ≤ n.sqrt := by
    apply Nat.le_of_not_gt
    intro bad
    have hlt := Nat.lt_succ_sqrt n
    have hle := Nat.mul_le_mul (Nat.lt_of_not_ge le) bad
    rw [Nat.mul_div_cancel' h] at hle
    omega
  have hm := (pair (n/d) (Nat.div_dvd_of_dvd h) small).2
  rwa [Nat.div_div_self h hn] at hm

def candidates (integral : Bool) (cs : List Int) : List Rat :=
  let ds := if integral then [1] else divisors (low cs.reverse)
  0 :: (divisors (low cs)).flatMap fun (a : Nat) =>
    ds.flatMap fun b =>
      if a.gcd b = 1 then [mkRat a b, mkRat (-a : Int) b] else []

def inDomain (integral : Bool) (x : Rat) : Bool := !integral || x.den == 1

theorem candidates_complete (cs : List Int) (nz : low cs ≠ 0) (integral : Bool)
    (x : Rat) (hd : inDomain integral x) (h : eval x (cs.map Int.cast) = 0) :
    x ∈ candidates integral cs := by
  by_cases hx : x = 0
  · simp [candidates,hx]
  have rev : low cs.reverse ≠ 0 := by
    simpa [low_zero] using nz
  obtain ⟨hn,he⟩ := divisibility cs x hx h
  refine List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
    ⟨x.num.natAbs,divisor_mem nz hn,List.mem_flatMap.mpr ⟨x.den,?_,?_⟩⟩))
  · cases integral
    · exact divisor_mem rev he
    · simpa [inDomain] using hd
  · have reduced : x.num.natAbs.gcd x.den = 1 := x.reduced
    rw [ite_eq_left reduced]
    have sign : (x.num.natAbs : Int) = x.num ∨ -(x.num.natAbs : Int) = x.num := by omega
    rcases sign with hp | hm
    · exact List.mem_cons.mpr (.inl (by rw [hp,Rat.mkRat_self]))
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (by rw [hm,Rat.mkRat_self])))

def allZero (cs : List Rat) := cs.all (· == 0)

theorem low_clear (cs : List Rat) : low (clearDen cs) = 0 ↔ allZero cs := by
  have one (q : Rat) (hq : q ∈ cs) : q.num * ↑(common cs / q.den) = (0 : Int) ↔ q = 0 := by
    rw [← Rat.intCast_eq_zero_iff,scaled_coeff q ((covers cs).2 q hq),
      Rat.mul_eq_zero,Rat.natCast_eq_zero_iff,or_iff_left (covers cs).1]
  simp only [low_zero,clearDen,scaled,List.forall_mem_map,allZero,List.all_eq_true,beq_iff_eq]
  exact forall_congr' fun q => forall_congr' fun hq => one q hq

theorem test_clear (cs : List Rat) (x : Rat) :
    (homogeneous x (clearDen cs)).1 = 0 ↔ eval x cs = 0 := by
  rw [root_test,clearDen_eval,Rat.mul_eq_zero,Rat.natCast_eq_zero_iff,or_iff_left (covers cs).1]

/-- The finite list query is partial at the zero polynomial. -/
def roots (integral : Bool) (cs : List Rat) : List Rat :=
  if allZero cs then [] else
    (candidates integral (clearDen cs)).filter fun x => inDomain integral x && eval x cs == 0

/-- Membership is exactly the unrestricted polynomial equation over the selected domain. -/
theorem roots_iff (integral : Bool) (cs : List Rat) (x : Rat) :
    x ∈ roots integral cs ↔ allZero cs = false ∧ inDomain integral x ∧ eval x cs = 0 := by
  unfold roots
  cases h : allZero cs
  · simp only [Bool.false_eq_true,↓reduceIte,List.mem_filter,Bool.and_eq_true,beq_iff_eq,
      true_and]
    refine and_iff_right_of_imp ?_
    intro ⟨hd,he⟩
    exact candidates_complete _ (by simp [low_clear,h]) integral x hd
      ((root_test x _).mp ((test_clear cs x).mpr he))
  · simp

/-- Infinite in either domain means escaping every finite list. -/
theorem infinite_iff (integral : Bool) (cs : List Rat) :
    allZero cs ↔ ∀ xs : List Rat, ∃ x ∉ xs, inDomain integral x ∧ eval x cs = 0 := by
  constructor
  · intro h xs
    have bound : ∃ n : Nat, ∀ x ∈ xs, x.num.natAbs < n := by
      induction xs with
      | nil => exact ⟨0,by simp⟩
      | cons x xs ih =>
        obtain ⟨n,hn⟩ := ih
        refine ⟨max (x.num.natAbs+1) n, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have := hn y hy
          omega
    obtain ⟨n,hn⟩ := bound
    refine ⟨n,fun hx => ?_,by simp [inDomain],?_⟩
    · have := hn n hx
      simp at this
    · clear hn
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        simp only [allZero,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
        rw [eval,h.1,ih h.2,Rat.mul_zero,Rat.zero_add]
  · intro h
    obtain ⟨x,hx,hd,he⟩ := h (roots integral cs)
    cases hz : allZero cs with
    | true => rfl
    | false => exact False.elim (hx ((roots_iff ..).mpr ⟨hz,hd,he⟩))

inductive Kind where
  | rational
  | integral
  | infinite
  deriving DecidableEq

abbrev Query := Kind × List (Option Rat)

def interpret (k : Kind) (cs : List Rat) : List Rat :=
  if k = .infinite then [if allZero cs then 1 else 0] else roots (k == .integral) cs

def compute (k : Kind) (cs : List Rat) : List Rat :=
  let p := clearDen cs
  if k = .infinite then [if low p = 0 then 1 else 0]
  else if low p = 0 then []
  else
    let integral := k == Kind.integral
    (candidates integral p).filter fun x =>
      inDomain integral x && (homogeneous x p).1 == 0

theorem computed (k : Kind) (cs : List Rat) : interpret k cs = compute k cs := by
  have eq (x : Rat) : ((homogeneous x (clearDen cs)).1 == 0) = (eval x cs == 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,test_clear]
  simp only [interpret,compute,roots,low_clear,eq]

def results (f : Kind → List Rat → List Rat) (qs : List Query) : List (Option Rat) :=
  qs.flatMap fun (k,ts) => match ts.mapM id with
    | none => []
    | some cs => (f k cs).map some

def reading (qs : List Query) := results interpret qs
def solve (qs : List Query) := results compute qs

theorem exact (qs : List Query) : reading qs = solve qs := by
  rw [reading,solve,show interpret = compute from funext fun k => funext (computed k)]

end Problema.PolynomialRoot

namespace Problema.Standard.PolynomialRoots

structure Input where
  queries : List PolynomialRoot.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (PolynomialRoot.reading i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (PolynomialRoot.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (PolynomialRoot.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.PolynomialRoots
