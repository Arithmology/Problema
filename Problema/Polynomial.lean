import Problema.Standard

namespace Problema.Polynomial

/-- Exponents of the n indeterminates, in coordinate order. -/
abbrev Key (n : Nat) := {k : List Nat // k.length = n}
abbrev Table (n : Nat) := List (Key n × Rat)
abbrev Point := Nat → Rat

variable {n : Nat}

def unitKey (n : Nat) : Key n := ⟨List.replicate n 0, by simp⟩

def times (a b : Key n) : Key n :=
  ⟨List.zipWith (· + ·) a.val b.val, by simp [a.property,b.property]⟩

def weight : List Nat → Point → Rat
  | [], _ => 1
  | k :: ks, x => x 0 ^ k * weight ks (fun i => x (i+1))

private theorem weight_unit (n : Nat) (x : Point) : weight (unitKey n).val x = 1 := by
  unfold unitKey
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,weight,ih]

private theorem pow_add (x : Rat) (a b : Nat) : x ^ (a+b) = x ^ a * x ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ x b,Rat.mul_assoc]

private theorem mul_pow (x y : Rat) (k : Nat) : (x*y) ^ k = x ^ k * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.pow_succ]; grind

private theorem weight_times (a b : Key n) (x : Point) :
    weight (times a b).val x = weight a.val x * weight b.val x := by
  have aux (u v : List Nat) (p : Point) (h : u.length = v.length) :
      weight (List.zipWith (· + ·) u v) p = weight u p * weight v p := by
    induction u generalizing v p with
    | nil => cases v <;> simp_all [weight]
    | cons k ks ih =>
      cases v with
      | nil => simp at h
      | cons j js =>
        simp only [List.length_cons,Nat.succ.injEq] at h
        rw [List.zipWith_cons_cons,weight,weight,weight,pow_add,ih _ _ h]
        grind
  exact aux _ _ _ (a.property.trans b.property.symm)

def test (a : Table n) (f : Key n → Rat) : Rat :=
  (a.map fun t => t.2 * f t.1).sum

def coefficient (a : Table n) (k : Key n) : Rat :=
  test a fun j => if j = k then 1 else 0

def atPoint (a : Table n) (x : Point) := test a (fun k => weight k.val x)

def insert (p : Key n × Rat) : Table n → Table n
  | [] => if p.2 = 0 then [] else [p]
  | q :: qs =>
    if p.1 = q.1 then
      if p.2 + q.2 = 0 then qs else (p.1,p.2 + q.2) :: qs
    else q :: insert p qs

def group (a : Table n) := a.foldr insert []

theorem group_exact (a : Table n) (f : Key n → Rat) : test (group a) f = test a f := by
  have one (p : Key n × Rat) (b : Table n) :
      test (insert p b) f = p.2 * f p.1 + test b f := by
    induction b with
    | nil => rw [insert]; split <;> simp_all [test,Rat.zero_add]
    | cons q qs ih =>
      rw [insert]
      split
      · rename_i h
        split
        · rename_i e
          simp only [test,List.map_cons,List.sum_cons,h,← Rat.add_assoc,← Rat.add_mul,e,
            Rat.zero_mul,Rat.zero_add]
        · simp only [test,List.map_cons,List.sum_cons,h,Rat.add_mul,Rat.add_assoc]
      · change q.2 * f q.1 + test (insert p qs) f = _
        rw [ih,Rat.add_left_comm]
        rfl
  induction a with
  | nil => rfl
  | cons p ps ih =>
    change test (insert p (group ps)) f = _
    rw [one,ih]
    rfl

def negate (a : Table n) : Table n := a.map fun p => (p.1,-p.2)

def product (a b : Table n) : Table n :=
  a.flatMap fun p => b.map fun q => (times p.1 q.1,p.2*q.2)

private theorem test_add (a b : Table n) (f : Key n → Rat) :
    test (a ++ b) f = test a f + test b f := by
  induction a with
  | nil => simp [test,Rat.zero_add]
  | cons p ps ih =>
    simp only [test,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Rat.add_assoc]

private theorem test_neg (a : Table n) (f : Key n → Rat) : test (negate a) f = -test a f := by
  induction a with
  | nil => simp [test,negate]
  | cons p ps ih =>
    simp only [test,negate,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    grind

private theorem test_mul (a b : Table n) (f : Key n → Rat) :
    test (product a b) f = test a (fun j => test b (fun k => f (times j k))) := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    have one : test (b.map (fun q => (times p.1 q.1,p.2*q.2))) f =
        p.2 * test b (fun k => f (times p.1 k)) := by
      clear ih
      induction b with
      | nil => simp [test]
      | cons q qs step =>
        simp only [test,List.map_cons,List.sum_cons] at step ⊢
        rw [step,Rat.mul_add,Rat.mul_assoc]
    rw [product,List.flatMap_cons,test_add,one,← product,ih]
    rfl

private theorem test_scale (a : Table n) (r : Rat) (f : Key n → Rat) :
    test a (fun k => r * f k) = r * test a f := by
  induction a with
  | nil => simp [test]
  | cons p ps ih =>
    simp only [test,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    grind

private theorem eval_mul (a b : Table n) (x : Point) :
    atPoint (product a b) x = atPoint a x * atPoint b x := by
  simp only [atPoint,test_mul,weight_times,test_scale]
  rw [Rat.mul_comm]
  rw [← test_scale]
  simp [Rat.mul_comm]

/-- Direct algebraic syntax, independent of coefficient collection. -/
inductive Expr (n : Nat) where
  | const (r : Rat)
  | monomial (k : Key n)
  | add (p q : Expr n)
  | mul (p q : Expr n)
  | pow (p : Expr n) (degree : Nat)

def Expr.sub (p q : Expr n) := p.add (.mul (.const (-1)) q)

def Expr.eval (x : Point) : Expr n → Rat
  | .const r => r
  | .monomial k => weight k.val x
  | .add p q => p.eval x + q.eval x
  | .mul p q => p.eval x * q.eval x
  | .pow p k => p.eval x ^ k

private def power (reduce : Table n → Table n) (a : Table n) : Nat → Table n
  | 0 => [(unitKey n,1)]
  | k+1 => reduce (product (power reduce a k) a)

/-- Full distributive expansion, keeping multiplicities. -/
def Expr.expand : Expr n → Table n
  | .const r => [(unitKey n,r)]
  | .monomial k => [(k,1)]
  | .add p q => p.expand ++ q.expand
  | .mul p q => product p.expand q.expand
  | .pow p k => power id p.expand k

/-- Sparse expansion, combining like terms and removing cancellations
    after every operation, including each step of a power. -/
def Expr.normalize : Expr n → Table n
  | .const r => group [(unitKey n,r)]
  | .monomial k => [(k,1)]
  | .add p q => group (p.normalize ++ q.normalize)
  | .mul p q => group (product p.normalize q.normalize)
  | .pow p k => power group p.normalize k

/-- A nonzero coefficient at each listed key, with no repeated keys. -/
def Sparse : Table n → Prop
  | [] => True
  | p :: ps => p.2 ≠ 0 ∧ p.1 ∉ ps.map Prod.fst ∧ Sparse ps

private theorem insert_sparse (p : Key n × Rat) (a : Table n) (h : Sparse a) :
    Sparse (insert p a) ∧ ∀ k ∈ (insert p a).map Prod.fst, k = p.1 ∨ k ∈ a.map Prod.fst := by
  induction a with
  | nil => rw [insert]; split <;> simp_all [Sparse]
  | cons q qs ih =>
    rw [Sparse] at h
    obtain ⟨tail,mem⟩ := ih h.2.2
    rw [insert]
    split
    · rename_i eq
      split
      · refine ⟨h.2.2, fun _ hj => .inr ?_⟩
        exact List.mem_cons_of_mem _ hj
      · rename_i ne
        refine ⟨⟨ne,by rw [eq]; exact h.2.1,h.2.2⟩,?_⟩
        simp [eq]
    · rename_i ne
      refine ⟨⟨h.1,?_,tail⟩,?_⟩
      · intro hj
        exact h.2.1 ((mem _ hj).resolve_left (Ne.symm ne))
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact .inr (List.mem_cons_self ..)
        · exact (mem _ hk).imp_right (List.mem_cons_of_mem _)

private theorem group_sparse (a : Table n) : Sparse (group a) := by
  induction a with
  | nil => trivial
  | cons p ps ih => exact (insert_sparse p _ ih).1

theorem Expr.sparse (p : Expr n) : Sparse p.normalize := by
  cases p with
  | const | add | mul => exact group_sparse _
  | monomial => simp [normalize,Sparse]
  | pow p k =>
    cases k with
    | zero => simp [normalize,power,Sparse]
    | succ k => exact group_sparse _

theorem Expr.evaluate (p : Expr n) (x : Point) : atPoint p.expand x = p.eval x := by
  induction p with
  | const | monomial => simp [expand,eval,atPoint,test,weight_unit,Rat.add_zero]
  | add p q l r => simp only [expand,eval,atPoint,test_add] at l r ⊢; rw [l,r]
  | mul p q l r => rw [expand,eval,eval_mul,l,r]
  | pow p k ih =>
    rw [expand,eval]
    induction k with
    | zero => simp [power,atPoint,test,weight_unit,Rat.add_zero]
    | succ k step => rw [power,id_eq,eval_mul,step,ih,Rat.pow_succ]

theorem Expr.preserve (p : Expr n) (f : Key n → Rat) :
    test p.expand f = test p.normalize f := by
  induction p generalizing f with
  | const => rw [expand,normalize,group_exact]
  | monomial => rfl
  | add p q l r => rw [expand,normalize,group_exact,test_add,test_add,l,r]
  | mul p q l r => simp only [expand,normalize,group_exact,test_mul,l,r]
  | pow p k ih =>
    rw [expand,normalize]
    induction k generalizing f with
    | zero => rfl
    | succ k step => simp only [power,id_eq,group_exact,test_mul,step,ih]

theorem Expr.coefficients (p : Expr n) (k : Key n) :
    coefficient p.expand k = coefficient p.normalize k := p.preserve _

theorem Expr.normalization (p : Expr n) (x : Point) :
    atPoint p.normalize x = p.eval x := by
  rw [← p.evaluate]
  exact (p.preserve _).symm

/- Distinct monomials can be separated by a rational point. Scaling an
   evaluation at this point eliminates one monomial without changing the
   others' exponents. This gives a finite proof of linear independence. -/

private theorem point_mul (a : List Nat) (x y : Point) :
    weight a (fun i => x i * y i) = weight a x * weight a y := by
  induction a generalizing x y with
  | nil => simp [weight]
  | cons k ks ih =>
    rw [weight,weight,weight,mul_pow,ih (fun i => x (i+1)) (fun i => y (i+1))]
    grind

private theorem one_pow (i : Nat) : (1 : Rat)^i = 1 := by
  induction i <;> simp_all [Rat.pow_succ]

private theorem weight_one (a : List Nat) : weight a (fun _ => 1) = 1 := by
  induction a with
  | nil => rfl
  | cons i is ih => simp only [weight,one_pow,ih,Rat.mul_one]

private theorem separate {j k : Key n} (h : j ≠ k) :
    ∃ x, weight j.val x ≠ weight k.val x := by
  have aux (a b : List Nat) (len : a.length = b.length)
      (e : ∀ x, weight a x = weight b x) : a = b := by
    induction a generalizing b with
    | nil => cases b <;> simp_all
    | cons i is ih =>
      cases b with
      | nil => simp at len
      | cons l ls =>
        have head := e (fun t => if t = 0 then 2 else 1)
        simp only [weight,ite_true,Nat.succ_ne_zero,ite_false,weight_one,Rat.mul_one] at head
        have eq : i = l := by
          apply (Nat.pow_right_inj (a := 2) (by decide)).mp
          apply Int.natCast_inj.mp
          rw [Int.natCast_pow,Int.natCast_pow]
          have en := congrArg Rat.num head
          rw [Rat.num_pow,Rat.num_pow] at en
          exact en
        subst l
        congr 1
        apply ih _ (by simpa using len)
        intro x
        have tail := e (fun | 0 => 1 | t+1 => x t)
        simpa only [weight,one_pow,Rat.one_mul] using tail
  apply Classical.byContradiction
  intro ε
  exact h (Subtype.ext (aux _ _ (j.property.trans k.property.symm)
    (fun x => Classical.byContradiction fun ne => ε ⟨x,ne⟩)))

private theorem congr_test (a : Table n) (f g : Key n → Rat)
    (eq : ∀ k ∈ a.map Prod.fst, f k = g k) : test a f = test a g := by
  unfold test
  apply congrArg List.sum
  apply List.map_congr_left
  intro p h
  rw [eq _ (List.mem_map_of_mem h)]

private theorem test_diff (a : Table n) (f g : Key n → Rat) :
    test a (fun k => f k - g k) = test a f - test a g := by
  induction a with
  | nil => simp [test]; grind
  | cons p ps ih =>
    simp only [test,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    grind

private theorem mul_cancel_zero {x y : Rat} (h : x ≠ y) (z : Rat)
    (eq : (x-y)*z = 0) : z = 0 :=
  (Rat.mul_eq_zero.mp eq).resolve_left (by grind)

theorem independent (a : Table n) (h : ∀ x, atPoint a x = 0) (k : Key n) :
    coefficient a k = 0 := by
  have aux (ks : List (Key n)) (f : Key n → Rat)
      (z : ∀ j ∈ a.map Prod.fst, j ≠ k → j ∉ ks → f j = 0)
      (ev : ∀ x, test a (fun j => f j * weight j.val x) = 0) :
      f k * coefficient a k = 0 := by
    induction ks generalizing f with
    | nil =>
      rw [coefficient,← test_scale,congr_test _ _ _ (g := fun j => f j * weight j.val (fun _ => 1)),ev]
      intro j hj
      by_cases e : j = k
      · simp [e,weight_one]
      · simp [e,z _ hj e (by simp)]
    | cons i is ih =>
      by_cases eq : k = i
      · subst i
        exact ih f (fun j hj ne out => z j hj ne (by simp [ne,out])) ev
      obtain ⟨y,ne⟩ := separate eq
      apply mul_cancel_zero ne
      rw [← Rat.mul_assoc]
      apply ih (fun j => (weight j.val y - weight i.val y) * f j)
      · intro j hj jk out
        by_cases ji : j = i
        · rw [ji]; grind
        · rw [z _ hj jk (by simp [ji,out]),Rat.mul_zero]
      · intro x
        have eqf : (fun j : Key n => (weight j.val y - weight i.val y) * f j * weight j.val x) =
            (fun j => f j * weight j.val (fun t => y t * x t) -
              weight i.val y * (f j * weight j.val x)) := by
          funext j
          rw [point_mul]
          grind
        rw [eqf,test_diff,test_scale,ev,ev,Rat.mul_zero]
        grind
  simpa only [Rat.one_mul] using aux (a.map Prod.fst) (fun _ => 1)
    (fun _ h _ ne => (ne h).elim) (fun x => by simpa only [atPoint,Rat.one_mul] using h x)

private theorem test_zero (a : Table n) (h : ∀ k, coefficient a k = 0)
    (f : Key n → Rat) : test a f = 0 := by
  have aux (ks : List (Key n)) (g : Key n → Rat)
      (z : ∀ j ∈ a.map Prod.fst, j ∉ ks → g j = 0) : test a g = 0 := by
    induction ks generalizing g with
    | nil =>
      rw [congr_test _ g (fun _ => 0) (fun j hj => z j hj (by simp))]
      clear h z
      induction a with
      | nil => rfl
      | cons p ps ih =>
        simp only [test,List.map_cons,List.sum_cons,Rat.mul_zero,Rat.zero_add] at ih ⊢
        exact ih
    | cons k ks ih =>
      have hz := ih (fun j => g j - g k * (if j = k then 1 else 0)) (by
        intro j hj out
        by_cases e : j = k
        · simp only [e,ite_true,Rat.mul_one]; grind
        · rw [ite_eq_right e,Rat.mul_zero,z _ hj (by simp [e,out])]; grind)
      rw [test_diff,test_scale,← coefficient,h] at hz
      grind
  exact aux _ f (fun _ hj out => (out hj).elim)

theorem identity (a b : Table n) :
    (∀ k, coefficient a k = coefficient b k) ↔ (∀ x, atPoint a x = atPoint b x) := by
  have sub (f : Key n → Rat) : test (a ++ negate b) f = test a f - test b f := by
    rw [test_add,test_neg,Rat.sub_eq_add_neg]
  constructor
  · intro h x
    have e := test_zero (a ++ negate b) (fun k => by
      rw [coefficient,sub,← coefficient,← coefficient,h]; grind) (fun k => weight k.val x)
    rw [sub] at e
    unfold atPoint
    grind
  · intro h k
    have e := independent (a ++ negate b) (fun x => by
      rw [atPoint,sub,← atPoint,← atPoint,h]; grind) k
    rw [coefficient,sub] at e
    unfold coefficient
    grind

def agrees (a b : Table n) : Bool :=
  ((a ++ b).map Prod.fst).all fun k => coefficient a k == coefficient b k

private theorem absent (a : Table n) (k : Key n) (h : k ∉ a.map Prod.fst) :
    coefficient a k = 0 := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    specialize ih h.2
    simpa only [coefficient,test,List.map_cons,List.sum_cons,ite_eq_right (Ne.symm h.1),
      Rat.mul_zero,Rat.zero_add] using ih

theorem agrees_iff (a b : Table n) :
    agrees a b ↔ (∀ k, coefficient a k = coefficient b k) := by
  simp only [agrees,List.all_eq_true,beq_iff_eq,List.map_append,List.mem_append]
  refine ⟨fun h k => ?_, fun h k _ => h k⟩
  by_cases e : k ∈ a.map Prod.fst ∨ k ∈ b.map Prod.fst
  · exact h k e
  · rw [absent a k (not_or.mp e).1,absent b k (not_or.mp e).2]

theorem Expr.identity_iff (p q : Expr n) :
    agrees p.normalize q.normalize ↔ ∀ x, p.eval x = q.eval x := by
  simp only [agrees_iff,identity,normalization]

/-- Distinct nonzero coefficients in rational order. -/
private def spectrum (a : Table n) :=
  Fraction.domain (a.map fun t =>
    let r := coefficient a t.1
    if r = 0 then none else some r)

private def place (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: place x ys

private theorem place_perm (x : Rat) (ys : List Rat) : (place x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [place]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

private theorem ordered (xs : List Rat) :
    (xs.foldr place []).Pairwise (· ≤ ·) ∧ (xs.foldr place []).Perm xs := by
  have step (x : Rat) (ys : List Rat) (h : ys.Pairwise (· ≤ ·)) :
      (place x ys).Pairwise (· ≤ ·) := by
    induction ys with
    | nil => simp [place]
    | cons y ys ih =>
      have hy := List.pairwise_cons.mp h
      rw [place]
      split
      · rename_i le
        refine List.pairwise_cons.mpr ⟨?_,h⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le
        · exact Rat.le_trans le (hy.1 _ hz)
      · rename_i gt
        refine List.pairwise_cons.mpr ⟨?_,ih hy.2⟩
        intro z hz
        rcases List.mem_cons.mp ((place_perm x ys).mem_iff.mp hz) with rfl | hz
        · exact Rat.le_of_lt (Rat.not_le.mp gt)
        · exact hy.1 _ hz
  induction xs with
  | nil => simp
  | cons x xs ih => exact ⟨step x _ ih.1,(place_perm x _).trans (ih.2.cons x)⟩

def coefficients (a : Table n) := (spectrum a).values.foldr place []

private theorem spectrum_mem (a : Table n) (r : Rat) :
    r ∈ (spectrum a).values ↔ r ≠ 0 ∧ ∃ k, coefficient a k = r := by
  rw [(spectrum a).mem]
  change some r ∈ a.map _ ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨p,_,eq⟩
    dsimp only at eq
    split at eq
    · contradiction
    · rename_i h
      cases eq
      exact ⟨h,p.1,rfl⟩
  · rintro ⟨h,k,rfl⟩
    have mem : k ∈ a.map Prod.fst := Classical.byContradiction fun ne => h (absent _ _ ne)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact ⟨p,hp,ite_eq_right h⟩

theorem coefficients_exact (p : Expr n) :
    coefficients p.expand = coefficients p.normalize := by
  have l := ordered (spectrum p.expand).values
  have r := ordered (spectrum p.normalize).values
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => Rat.le_antisymm) l.1 r.1 ?_
  refine l.2.trans (List.Perm.trans ?_ r.2.symm)
  apply (List.perm_ext_iff_of_nodup (spectrum p.expand).distinct (spectrum p.normalize).distinct).mpr
  intro r
  simp only [spectrum_mem,p.coefficients]

inductive Query (n : Nat) where
  | coefficient (k : Key n)
  | coefficients
  | identity (q : Option (Expr n))
  | evaluate (xs : List (Option Rat))

private def point (n : Nat) (xs : List (Option Rat)) : Option Point :=
  if xs.length = n then (xs.mapM id).map fun ys i => ys[i]?.getD 0 else none

def Query.read (p : Expr n) : Query n → List (Option Rat)
  | .coefficient k => [some (Polynomial.coefficient p.expand k)]
  | .coefficients => (Polynomial.coefficients p.expand).map some
  | .identity q => [q.map fun r => if agrees p.expand r.expand then 1 else 0]
  | .evaluate xs => [(point n xs).map fun x => p.eval x]

def Query.run (a : Table n) : Query n → List (Option Rat)
  | .coefficient k => [some (Polynomial.coefficient a k)]
  | .coefficients => (Polynomial.coefficients a).map some
  | .identity q => [q.map fun r => if agrees a r.normalize then 1 else 0]
  | .evaluate xs => [(point n xs).map (atPoint a)]

theorem Query.identity_exact (p q : Expr n) :
    Query.read p (.identity (some q)) = [some 1] ↔ ∀ x, p.eval x = q.eval x := by
  have h : agrees p.expand q.expand ↔ ∀ x, p.eval x = q.eval x := by
    simp only [agrees_iff,Polynomial.identity,Expr.evaluate]
  simp [Query.read,h]

def reading (n : Nat) (p : Option (Expr n)) (qs : List (Query n)) :=
  match p with
  | none => []
  | some t => qs.flatMap (Query.read t)

def solve (n : Nat) (p : Option (Expr n)) (qs : List (Query n)) :=
  match p with
  | none => []
  | some t => qs.flatMap (Query.run t.normalize)

theorem exact (n : Nat) (p : Option (Expr n)) (qs : List (Query n)) :
    reading n p qs = solve n p qs := by
  cases p with
  | none => rfl
  | some t =>
    have h : Query.read t = Query.run t.normalize := by
      funext q
      cases q with
      | coefficient k => rw [Query.read,Query.run,t.coefficients]
      | coefficients => rw [Query.read,Query.run,coefficients_exact]
      | evaluate xs => simp only [Query.read,Query.run,← t.normalization]
      | identity r =>
        cases r with
        | none => rfl
        | some s =>
          have iff : agrees t.expand s.expand ↔ agrees t.normalize s.normalize := by
            simp only [agrees_iff,t.coefficients,s.coefficients]
          simp only [Query.read,Query.run,Option.map_some,iff]
    rw [reading,solve,h]

end Problema.Polynomial

namespace Problema.Standard.Polynomials

structure Input where
  n : Nat
  expression : Option (Polynomial.Expr n)
  queries : List (Polynomial.Query n)
  bound : Option Rat

def reference (i : Input) :=
  Rationals.values (Polynomial.reading i.n i.expression i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Polynomial.solve i.n i.expression i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Polynomial.exact i.n i.expression i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Polynomials
