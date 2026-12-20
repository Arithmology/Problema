import Problema.Standard

namespace Problema.TrigIdentity

/-- Rational complex numbers, also used for Fourier coefficients. -/
@[ext] structure C where
  re : Rat
  im : Rat
  deriving DecidableEq

namespace C
instance : OfNat C 0 := ⟨⟨0,0⟩⟩
instance : OfNat C 1 := ⟨⟨1,0⟩⟩
instance : Add C := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Sub C := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul C := ⟨fun x y =>
  ⟨x.re*y.re - x.im*y.im, x.re*y.im + x.im*y.re⟩⟩

def bar (z : C) : C := ⟨z.re,-z.im⟩
def real (a : Rat) : C := ⟨a,0⟩

@[simp] private theorem mul_re (x y : C) : (x*y).re = x.re*y.re - x.im*y.im := rfl
@[simp] private theorem mul_im (x y : C) : (x*y).im = x.re*y.im + x.im*y.re := rfl
@[simp] private theorem add_re (x y : C) : (x+y).re = x.re+y.re := rfl
@[simp] private theorem add_im (x y : C) : (x+y).im = x.im+y.im := rfl
@[simp] private theorem sub_re (x y : C) : (x-y).re = x.re-y.re := rfl
@[simp] private theorem sub_im (x y : C) : (x-y).im = x.im-y.im := rfl
@[simp] private theorem zero_re : (0 : C).re = 0 := rfl
@[simp] private theorem zero_im : (0 : C).im = 0 := rfl
@[simp] private theorem one_re : (1 : C).re = 1 := rfl
@[simp] private theorem one_im : (1 : C).im = 0 := rfl

private theorem comm (x y : C) : x*y = y*x := by ext <;> simp <;> grind
private theorem assoc (x y z : C) : x*y*z = x*(y*z) := by
  ext <;> simp <;> grind
private theorem swap (x y z w : C) : x*y*(z*w) = x*z*(y*w) := by
  rw [assoc,← assoc y,comm y z,assoc z,assoc]
private theorem distrib (x y z : C) : x*(y+z) = x*y + x*z := by
  ext <;> simp <;> grind
private theorem right (x y z : C) : (x+y)*z = x*z + y*z := by
  rw [comm,distrib,comm z x,comm z y]
private theorem diff (x y z : C) : (x-y)*z = x*z - y*z := by
  ext <;> simp <;> grind
private theorem plus (x y z : C) : x + (y + z) = (x+y)+z := by
  ext <;> simp <;> grind
private theorem move (x y z : C) : x + (y + z) = y + (x+z) := by
  ext <;> simp <;> grind
private theorem minus (x y z w : C) : (x-y)+(z-w) = (x+z)-(y+w) := by
  ext <;> simp <;> grind
private theorem sub_zero (x y : C) : x-y = 0 ↔ x = y := by
  simp [C.ext_iff] <;> grind
@[simp] private theorem bar_mul (x y : C) : (x*y).bar = x.bar * y.bar := by
  ext <;> simp [bar] <;> grind
@[simp] private theorem conj (x : C) : x.bar.bar = x := by simp [bar]
@[simp] private theorem bar_one : (1 : C).bar = 1 := by decide +kernel
@[simp] private theorem zero_add (x : C) : 0 + x = x := by
  ext <;> simp [Rat.zero_add] <;> grind
@[simp] private theorem add_zero (x : C) : x + 0 = x := by
  ext <;> simp [Rat.add_zero] <;> grind
@[simp] private theorem one_mul (x : C) : 1*x = x := by
  ext <;> simp [Rat.add_zero] <;> grind
@[simp] private theorem mul_one (x : C) : x*1 = x := by rw [comm,one_mul]
@[simp] private theorem zero_mul (x : C) : 0*x = 0 := by
  ext <;> simp [Rat.add_zero] <;> grind
@[simp] private theorem mul_zero (x : C) : x*0 = 0 := by rw [comm,zero_mul]

private theorem cancel {x y : C} (h : x ≠ 0) (e : x*y = 0) : y = 0 := by
  have sq (v : Rat) : 0 ≤ v*v := by
    rcases (Rat.le_total : 0 ≤ v ∨ v ≤ 0) with hv|hv
    · exact Rat.mul_nonneg hv hv
    · have h' : 0 ≤ -v := by grind
      have := Rat.mul_nonneg h' h'
      grind
  have nz : x.re*x.re+x.im*x.im ≠ 0 := by
    intro hz
    have r := sq x.re
    have i := sq x.im
    have hr : x.re*x.re = 0 := by grind
    have hi : x.im*x.im = 0 := by grind
    exact h (C.ext ((Rat.mul_eq_zero.mp hr).elim id id) ((Rat.mul_eq_zero.mp hi).elim id id))
  have eq : x.bar*x*y = 0 := by rw [assoc,e,mul_zero]
  have z : x.bar*x = real (x.re*x.re+x.im*x.im) := by
    ext <;> simp [bar,real] <;> grind
  rw [z] at eq
  simp [C.ext_iff,real,Rat.mul_eq_zero,nz,Rat.add_zero,show ∀ x : Rat, x-0 = x by grind] at eq
  exact C.ext eq.1 eq.2

def powC (z : C) : Nat → C
  | 0 => 1
  | n+1 => powC z n * z

end C

open C

/-- An angle is a rational point (cos θ, sin θ) on the unit circle. -/
abbrev Angle := {z : C // z * z.bar = 1}
abbrev Point := Nat → Angle

def origin : Angle := ⟨1,by decide +kernel⟩
def turn (a b : Angle) : Angle :=
  ⟨a.val*b.val,by rw [bar_mul,swap,a.property,b.property,one_mul]⟩

theorem addition (a b : Angle) :
    (turn a b).val.re = a.val.re*b.val.re - a.val.im*b.val.im ∧
    (turn a b).val.im = a.val.re*b.val.im + a.val.im*b.val.re := ⟨rfl,rfl⟩

def tone (z : Angle) : Int → C
  | .ofNat n => z.val.powC n
  | .negSucc n => (z.val.powC (n+1)).bar

private theorem tone_neg (z : Angle) (k : Int) : tone z (-k) = (tone z k).bar := by
  cases k with
  | ofNat k => cases k with
    | zero => exact bar_one.symm
    | succ k => rfl
  | negSucc k => exact (conj _).symm

private theorem tone_pred (z : Angle) (k : Int) : tone z (k-1) = tone z k * z.val.bar := by
  cases k with
  | ofNat k =>
    cases k with
    | zero =>
      change (z.val.powC 1).bar = z.val.powC 0 * z.val.bar
      simp [powC]
    | succ k =>
      have e : Int.ofNat (k+1) - 1 = Int.ofNat k := by
        change (↑(k+1 : Nat) : Int)-1 = ↑k
        omega
      rw [e,tone,tone]
      rw [powC,assoc,z.property,mul_one]
  | negSucc n => exact bar_mul _ _

private theorem tone_succ (z : Angle) (k : Int) : tone z (k+1) = tone z k * z.val := by
  rw [← Int.neg_neg (k+1),show -(k+1) = -k-1 by omega,tone_neg,tone_pred,
      tone_neg,bar_mul,conj,conj]

theorem tone_add (z : Angle) (k l : Int) : tone z (k+l) = tone z k * tone z l := by
  cases l with
  | ofNat n =>
    induction n with
    | zero =>
      rw [show k + Int.ofNat 0 = k by exact Int.add_zero k,
        show tone z (.ofNat 0) = 1 by rfl,mul_one]
    | succ n ih =>
      rw [show Int.ofNat (n+1) = Int.ofNat n + 1 by rfl,← Int.add_assoc,tone_succ,ih,
        assoc,tone_succ]
  | negSucc n =>
    induction n with
    | zero =>
      rw [show k + Int.negSucc 0 = k-1 by rfl,tone_pred]
      simp [tone,powC]
    | succ n ih =>
      rw [show Int.negSucc (n+1) = Int.negSucc n - 1 by rfl,
        show k+(Int.negSucc n-1) = k+Int.negSucc n-1 by omega,
        tone_pred,ih,assoc,tone_pred]

private theorem tone_turn (a b : Angle) (k : Int) :
    tone (turn a b) k = tone a k * tone b k := by
  have hp (n : Nat) : (a.val*b.val).powC n = a.val.powC n * b.val.powC n := by
    induction n with
    | zero => simp [powC]
    | succ n ih => rw [powC,ih,swap,powC,powC]
  cases k with
  | ofNat n => exact hp n
  | negSucc n => simp only [tone,turn,hp,bar_mul]

private theorem tone_origin (k : Int) : tone origin k = 1 := by
  have hp (n : Nat) : (1 : C).powC n = 1 := by induction n <;> simp_all [powC]
  cases k <;> simp [tone,origin,hp]

/-- Every positive power of (3+4i)/5 has nonzero imaginary part.
    After clearing 5ⁿ the two numerators stay 3 and 4 modulo 5. -/
def generator : Angle := ⟨⟨3/5,4/5⟩,by decide +kernel⟩

private theorem aperiodic (n : Nat) : (generator.val.powC (n+1)).im ≠ 0 := by
  have inv (k : Nat) : ∃ a b : Int,
      (generator.val.powC (k+1)).re * 5^(k+1) = ↑(5*a+3) ∧
      (generator.val.powC (k+1)).im * 5^(k+1) = ↑(5*b+4) := by
    induction k with
    | zero => exact ⟨0,0,by decide +kernel⟩
    | succ k ih =>
      obtain ⟨a,b,ha,hb⟩ := ih
      refine ⟨3*a-4*b-2,4*a+3*b+4,?_⟩
      have hr : generator.val.re * 5 = 3 := by decide +kernel
      have hi : generator.val.im * 5 = 4 := by decide +kernel
      rw [powC,Rat.pow_succ _ (k+1)]
      simp only [mul_re,mul_im,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,
        Rat.intCast_ofNat] at ha hb ⊢
      constructor <;> grind
  obtain ⟨_,b,_,h⟩ := inv n
  intro e
  rw [e,Rat.zero_mul,eq_comm,Rat.intCast_eq_zero_iff] at h
  omega

theorem separate_frequencies (a b : Int) (h : tone generator a = tone generator b) : a = b := by
  have one : tone generator (a + -b) = 1 := by
    rw [tone_add,h,← tone_add,Int.add_right_neg]
    rfl
  suffices a + -b = 0 by omega
  revert one
  generalize a + -b = k
  intro one
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact (aperiodic n (congrArg C.im one)).elim
  | negSucc n =>
    have e : -(generator.val.powC (n+1)).im = 0 := congrArg C.im one
    exact (aperiodic n (by grind)).elim

/-- The kth harmonic is the product of the signed powers in k. -/
def wave : List Int → Point → C
  | [], _ => 1
  | k :: ks, x => tone (x 0) k * wave ks (fun i => x (i+1))

theorem wave_unit (ks : List Int) (x : Point) :
    wave ks x * (wave ks x).bar = 1 := by
  induction ks generalizing x with
  | nil => simp [wave]
  | cons k ks ih =>
    rw [wave,bar_mul,swap,← tone_neg,← tone_add,Int.add_right_neg,ih,mul_one]
    rfl

theorem pythagorean (ks : List Int) (x : Point) :
    (wave ks x).re ^ 2 + (wave ks x).im ^ 2 = 1 := by
  have h := congrArg C.re (wave_unit ks x)
  simp [bar] at h
  grind

private theorem wave_origin (ks : List Int) : wave ks (fun _ => origin) = 1 := by
  induction ks <;> simp_all [wave,tone_origin]

private theorem wave_turn (ks : List Int) (x y : Point) :
    wave ks (fun i => turn (x i) (y i)) = wave ks x * wave ks y := by
  induction ks generalizing x y with
  | nil => simp [wave]
  | cons k ks ih =>
    rw [wave,wave,wave,tone_turn,ih (fun i => x (i+1)) (fun i => y (i+1)),swap]

private theorem wave_neg (ks : List Int) (x : Point) :
    wave (ks.map Neg.neg) x = (wave ks x).bar := by
  induction ks generalizing x <;> simp_all [wave,tone_neg]

private theorem wave_add (as bs : List Int) (len : as.length = bs.length) (x : Point) :
    wave (List.zipWith (· + ·) as bs) x = wave as x * wave bs x := by
  induction as generalizing bs x with
  | nil => cases bs <;> simp_all [wave]
  | cons i is ih =>
    cases bs with
    | nil => simp at len
    | cons j js =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [List.zipWith_cons_cons,wave,wave,wave,tone_add,ih _ len,swap]

abbrev Key (n : Nat) := {ks : List Int // ks.length = n}
abbrev Table (n : Nat) := List (Key n × C)
variable {n : Nat}

def DC (n : Nat) : Key n := ⟨List.replicate n 0, by simp⟩
def opposite (k : Key n) : Key n := ⟨k.val.map Neg.neg, by simp [k.property]⟩
def combine (j k : Key n) : Key n :=
  ⟨List.zipWith (· + ·) j.val k.val,by simp [j.property,k.property]⟩

private theorem wave_dc (n : Nat) (x : Point) : wave (DC n).val x = 1 := by
  unfold DC
  have z (a : Angle) : tone a 0 = 1 := rfl
  induction n generalizing x <;> simp_all [wave,List.replicate_succ]

private theorem separate {j k : Key n} (h : j ≠ k) : ∃ x, wave j.val x ≠ wave k.val x := by
  have aux (a b : List Int) (len : a.length = b.length)
      (e : ∀ x, wave a x = wave b x) : a = b := by
    induction a generalizing b with
    | nil => cases b <;> simp_all
    | cons i is ih =>
      cases b with
      | nil => simp at len
      | cons l ls =>
        have head := e (fun t => if t = 0 then generator else origin)
        simp only [wave,ite_true,Nat.succ_ne_zero,ite_false,wave_origin,mul_one] at head
        rw [separate_frequencies _ _ head]
        congr 1
        apply ih _ (by simpa using len)
        intro x
        have ex := e (fun t => Nat.casesOn t origin x)
        change tone origin i * wave is x = tone origin l * wave ls x at ex
        simpa [tone_origin] using ex
  exact Classical.not_forall.mp (fun eq => h (Subtype.ext (aux _ _
    (j.property.trans k.property.symm) eq)))

def value : Table n → Point → C
  | [], _ => 0
  | (k,c) :: ps, x => c * wave k.val x + value ps x

def insert (p : Key n × C) : Table n → Table n
  | [] => [p]
  | q :: qs => if p.1 = q.1 then (p.1,p.2+q.2) :: qs else q :: insert p qs

def group (a : Table n) := a.foldr insert []

theorem group_exact (a : Table n) (x : Point) : value (group a) x = value a x := by
  have one (p : Key n × C) (b : Table n) :
      value (insert p b) x = p.2 * wave p.1.val x + value b x := by
    induction b with
    | nil => rfl
    | cons q qs ih =>
      rw [insert]
      split
      · rename_i h
        rw [value,h,right,value,plus]
      · rw [value,ih,value,move]
  induction a with
  | nil => rfl
  | cons p ps ih =>
    change value (insert p (group ps)) x = _
    rw [one,ih]
    rfl

theorem distinct (a : Table n) : ((group a).map Prod.fst).Nodup := by
  have one (p : Key n × C) (b : Table n) (h : (b.map Prod.fst).Nodup) :
      ((insert p b).map Prod.fst).Nodup ∧
      ∀ k ∈ (insert p b).map Prod.fst, k = p.1 ∨ k ∈ b.map Prod.fst := by
    induction b with
    | nil => simp [insert]
    | cons q qs ih =>
      simp only [List.map_cons,List.nodup_cons] at h
      obtain ⟨tail,mem⟩ := ih h.2
      rw [insert]
      split
      · rename_i eq
        simp [eq,h]
      · rename_i ne
        refine ⟨List.nodup_cons.mpr ⟨?_,tail⟩,?_⟩
        · intro hj
          exact h.1 ((mem _ hj).resolve_left (Ne.symm ne))
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact .inr (List.mem_cons_self ..)
          · exact (mem _ hk).imp_right (List.mem_cons_of_mem _)
  induction a with
  | nil => exact List.nodup_nil
  | cons p ps ih => exact (one p _ ih).1

private theorem zero_value (a : Table n) (h : ∀ p ∈ a, p.2 = 0) (x : Point) :
    value a x = 0 := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    rw [value,h p (by simp),zero_mul,zero_add]
    exact ih fun t ht => h t (by simp [ht])

private def eliminate (k : Key n) (y : Point) (a : Table n) : Table n :=
  a.map fun p => (p.1,(wave p.1.val y - wave k.val y) * p.2)

private theorem elimination (k : Key n) (y : Point) (a : Table n) (x : Point) :
    value (eliminate k y a) x =
      value a (fun i => turn (y i) (x i)) - wave k.val y * value a x := by
  induction a with
  | nil => simp [eliminate,value,(sub_zero (0 : C) 0).mpr rfl]
  | cons p ps ih =>
    rw [eliminate,List.map_cons,value,← eliminate,ih,value,value,wave_turn,distrib]
    rw [assoc,diff,minus,← assoc,comm (wave p.1.val y) p.2,assoc]

/-- Linear independence on the full product of rational unit circles.
    Translating a relation and subtracting a multiple removes its head. -/
theorem independent (a : Table n) (d : (a.map Prod.fst).Nodup)
    (h : ∀ x, value a x = 0) : ∀ p ∈ a, p.2 = 0 := by
  cases a with
  | nil => simp
  | cons p ps =>
    simp only [List.map_cons,List.nodup_cons] at d
    have tail (q : Key n × C) (hq : q ∈ ps) : q.2 = 0 := by
      have ne : q.1 ≠ p.1 := fun e => d.1 (e ▸ List.mem_map_of_mem hq)
      obtain ⟨y,hy⟩ := separate ne
      have aux (x : Point) : value (eliminate p.1 y ps) x = 0 := by
        have eq := elimination p.1 y (p :: ps) x
        rw [h,h,eliminate,List.map_cons,value,(sub_zero ..).mpr rfl,zero_mul,zero_mul,
          zero_add,mul_zero,(sub_zero ..).mpr rfl] at eq
        exact eq
      have len : (eliminate p.1 y ps).map Prod.fst = ps.map Prod.fst := by
        rw [eliminate,List.map_map]; rfl
      have e := independent (eliminate p.1 y ps) (by rw [len]; exact d.2) aux _
        (List.mem_map_of_mem hq)
      exact cancel (fun hz => hy ((sub_zero ..).mp hz)) e
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · have eq := h (fun _ => origin)
      rw [value,wave_origin,mul_one,zero_value _ tail,add_zero] at eq
      exact eq
    · exact tail _ hm
termination_by a.length
decreasing_by subst a; simp [eliminate]

def product (a b : Table n) : Table n :=
  a.flatMap fun p => b.map fun q => (combine p.1 q.1,p.2*q.2)

private theorem append_exact (a b : Table n) (x : Point) :
    value (a++b) x = value a x + value b x := by
  induction a with
  | nil => simp [value]
  | cons p ps ih => rw [List.cons_append,value,ih,plus,value]

theorem convolution (a b : Table n) (x : Point) : value (product a b) x = value a x * value b x := by
  induction a with
  | nil => simp [value,product]
  | cons p ps ih =>
    have step : value (b.map fun q => (combine p.1 q.1,p.2*q.2)) x =
        p.2 * wave p.1.val x * value b x := by
      clear ih
      induction b with
      | nil => simp [value]
      | cons q qs tail =>
        rw [List.map_cons,value,tail,value,distrib,combine,wave_add _ _ (p.1.property.trans
          q.1.property.symm),swap p.2 q.2]
    rw [product,List.flatMap_cons,append_exact,step,← product,ih,value,right]

def checkZero (a : Table n) := (group a).all (fun t => decide (t.2 = 0))

theorem checkZero_iff (a : Table n) : checkZero a ↔ ∀ x, value a x = 0 := by
  simp only [checkZero,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h x => by rw [← group_exact]; exact zero_value _ h x,
    fun h => independent _ (distinct a) (fun x => by rw [group_exact,h])⟩

inductive Expr (n : Nat) where
  | const (a : Rat)
  | cos (k : Key n)
  | sin (k : Key n)
  | add (p q : Expr n)
  | mul (p q : Expr n)
  | pow (p : Expr n) (d : Nat)

def Expr.neg (p : Expr n) := Expr.mul (.const (-1)) p
def Expr.sub (p q : Expr n) := p.add q.neg

/-- Direct interpretation using the angle addition formulas. -/
def Expr.eval (x : Point) : Expr n → Rat
  | .const a => a
  | .cos k => (wave k.val x).re
  | .sin k => (wave k.val x).im
  | .add p q => p.eval x + q.eval x
  | .mul p q => p.eval x * q.eval x
  | .pow p d => p.eval x ^ d

private def raise (a : Table n) : Nat → Table n
  | 0 => [(DC n,1)]
  | d+1 => group (product (raise a d) a)

/-- Laurent polynomials in the unit complex coordinates. Opposite
    frequencies realize conjugation because each coordinate is unit. -/
def Expr.normalize : Expr n → Table n
  | .const a => [(DC n,real a)]
  | .cos k => [(k,⟨1/2,0⟩),(opposite k,⟨1/2,0⟩)]
  | .sin k => [(k,⟨0,-(1/2)⟩),(opposite k,⟨0,1/2⟩)]
  | .add p q => group (p.normalize ++ q.normalize)
  | .mul p q => group (product p.normalize q.normalize)
  | .pow p d => raise p.normalize d

private theorem half : (1/2 : Rat)+(1/2 : Rat) = 1 := by decide +kernel

theorem Expr.normalization (p : Expr n) (x : Point) :
    value p.normalize x = real (p.eval x) := by
  induction p with
  | const a => simp [normalize,value,wave_dc,eval]
  | cos k | sin k =>
    rw [normalize,value,value,value,add_zero,opposite,wave_neg,eval]
    have := half
    ext <;> simp [real,bar] <;> grind
  | add p q l r =>
    rw [normalize,group_exact,append_exact,l,r,eval]
    ext <;> simp [real,Rat.add_zero]
  | mul p q l r =>
    rw [normalize,group_exact,convolution,l,r,eval]
    ext <;> simp [real] <;> grind
  | pow p k ih =>
    rw [normalize,eval]
    induction k with
    | zero => simp [raise,value,wave_dc]; rfl
    | succ k step =>
      rw [raise,group_exact,convolution,step,ih,Rat.pow_succ]
      ext <;> simp [real] <;> grind

def Expr.agrees (p q : Expr n) := checkZero (p.sub q).normalize

theorem Expr.identity_iff (p q : Expr n) : p.agrees q ↔ ∀ x, p.eval x = q.eval x := by
  simp only [agrees,checkZero_iff,normalization,sub,neg,eval,real,C.ext_iff,zero_im,zero_re]
  grind

theorem Expr.counterexample (p q : Expr n) :
    p.agrees q = false ↔ ∃ x, p.eval x ≠ q.eval x := by
  rw [← Classical.not_forall,← identity_iff]
  simp

/-- At the origin every harmonic has cos = 1, sin = 0, even for
    very large frequencies. -/
def Expr.atOrigin : Expr n → Rat
  | .const a => a
  | .cos _ => 1
  | .sin _ => 0
  | .add p q => p.atOrigin + q.atOrigin
  | .mul p q => p.atOrigin * q.atOrigin
  | .pow p k => p.atOrigin ^ k

theorem Expr.atOrigin_eq (p : Expr n) : p.atOrigin = p.eval (fun _ => origin) := by
  induction p <;> simp_all [atOrigin,eval,wave_origin]

/-- A constant difference is uniquely determined by the origin. -/
def Expr.offset (p q : Expr n) : Option Rat :=
  let c := p.atOrigin - q.atOrigin
  if p.agrees (q.add (.const c)) then some c else none

theorem Expr.offset_iff (p q : Expr n) (r : Rat) :
    p.offset q = some r ↔ ∀ x, p.eval x - q.eval x = r := by
  simp only [offset,atOrigin_eq]
  split
  · rename_i h
    rw [identity_iff] at h
    simp only [eval] at h
    constructor
    · intro he x
      specialize h x
      grind
    · intro he
      rw [he]
  · rename_i h
    rw [identity_iff] at h
    simp only [eval] at h
    refine ⟨by simp,fun he => False.elim (h ?_)⟩
    intro x
    rw [he]
    specialize he x
    grind

abbrev Pair := List (Option Rat)

def angle : Pair → Option Angle
  | [some c,some s] =>
    let z : C := ⟨c,s⟩
    if h : z * z.bar = 1 then some ⟨z,h⟩ else none
  | _ => none

theorem unit_circle (c s : Rat) :
    (angle [some c,some s]).isSome ↔ c*c+s*s = 1 := by
  rw [angle]
  dsimp only
  split <;> rename_i h <;> simp [C.ext_iff,bar] at h ⊢ <;> grind

def point (n : Nat) (xs : List Pair) : Option Point :=
  if xs.length = n then (xs.mapM angle).map fun ys i => ys[i]?.getD origin else none

inductive Query (n : Nat) where
  | identity (q : Option (Expr n))
  | offset (q : Option (Expr n))
  | evaluate (xs : List Pair)

open scoped Classical in
noncomputable def Query.read (p : Expr n) : Query n → Option Rat
  | .identity q => q.map fun t => if ∀ x, p.eval x = t.eval x then 1 else 0
  | .offset q => q.bind fun t =>
    if h : ∃ c, ∀ x, p.eval x - t.eval x = c then some (Classical.choose h) else none
  | .evaluate xs => (point n xs).map fun x => p.eval x

def Query.run (p : Expr n) : Query n → Option Rat
  | .identity q => q.map fun t => if p.agrees t then 1 else 0
  | .offset q => q.bind p.offset
  | .evaluate xs => (point n xs).map fun x => (value p.normalize x).re

theorem Query.exact (p : Expr n) (q : Query n) : q.read p = q.run p := by
  cases q with
  | identity t =>
    cases t with
    | none => rfl
    | some t =>
      simp only [read,run,Option.map_some]
      split
      · rename_i h
        rw [ite_eq_left ((p.identity_iff t).mpr h)]
      · rename_i h
        rw [ite_eq_right (fun e => h ((p.identity_iff t).mp e))]
  | offset t =>
    cases t with
    | none => rfl
    | some t =>
      simp only [read,run,Option.bind_some]
      split
      · rename_i h
        exact ((p.offset_iff t _).mpr (Classical.choose_spec h)).symm
      · rename_i h
        cases e : p.offset t with
        | none => rfl
        | some r => exact (h ⟨r,(p.offset_iff t _).mp e⟩).elim
  | evaluate xs => simp only [read,run,Expr.normalization,real]

noncomputable def reading (n : Nat) (p : Option (Expr n)) (qs : List (Query n)) :=
  match p with
  | none => []
  | some t => qs.map (Query.read t)

def solve (n : Nat) (p : Option (Expr n)) (qs : List (Query n)) :=
  match p with
  | none => []
  | some t => qs.map (Query.run t)

theorem exact (n : Nat) (p : Option (Expr n)) (qs : List (Query n)) :
    reading n p qs = solve n p qs := by
  cases p with
  | none => rfl
  | some t => rw [reading,solve,show Query.read t = Query.run t from funext (Query.exact t)]

end Problema.TrigIdentity

namespace Problema.Standard.TrigIdentities

structure Input where
  dimension : Nat
  source : Option (TrigIdentity.Expr dimension)
  queries : List (TrigIdentity.Query dimension)
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (TrigIdentity.reading i.dimension i.source i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (TrigIdentity.solve i.dimension i.source i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (TrigIdentity.exact i.dimension i.source i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.TrigIdentities
