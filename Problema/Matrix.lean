import Problema.Standard
import Problema.LinearSystem

namespace Problema.Matrix

abbrev Table (m n : Nat) := Fin m → Fin n → Rat

section
variable {m n k l : Nat}

def sum (f : Fin n → Rat) := (List.ofFn f).sum

def unit (n : Nat) : Table n n := fun i j => if i = j then 1 else 0
def mul (a : Table m n) (b : Table n k) : Table m k :=
  fun i j => sum fun t => a i t * b t j
def scale (x : Rat) (a : Table m n) : Table m n := fun i j => x * a i j

private theorem sum_succ (f : Fin (n+1) → Rat) :
    sum f = f 0 + sum (fun i => f i.succ) := by
  simp only [sum, List.ofFn_succ, List.sum_cons]

private theorem sum_zero (n : Nat) : sum (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, ih, Rat.zero_add]

private theorem sum_add (f g : Fin n → Rat) :
    sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => simp [sum, Rat.zero_add]
  | succ n ih => rw [sum_succ, sum_succ f, sum_succ g, ih]; grind

private theorem sum_swap (f : Fin m → Fin n → Rat) :
    sum (fun i => sum (f i)) = sum (fun j => sum (fun i => f i j)) := by
  induction m with
  | zero => simpa [sum] using (sum_zero n).symm
  | succ m ih =>
    rw [sum_succ, ih (fun i => f i.succ)]
    simp only [sum_succ (n := m), sum_add]

private theorem sum_mul (f : Fin n → Rat) (x : Rat) :
    sum f * x = sum (fun i => f i * x) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum_succ, Rat.add_mul, ih, sum_succ]

private theorem mul_sum (x : Rat) (f : Fin n → Rat) :
    x * sum f = sum (fun i => x * f i) := by
  rw [Rat.mul_comm, sum_mul]
  simp only [Rat.mul_comm _ x]

theorem associative (a : Table m n) (b : Table n k) (c : Table k l) :
    mul (mul a b) c = mul a (mul b c) := by
  funext i j
  simp only [mul, sum_mul, mul_sum, Rat.mul_assoc]
  apply sum_swap

private theorem sum_unit (i : Fin n) (f : Fin n → Rat) :
    sum (fun t => unit n i t * f t) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [sum_succ]
    cases i using Fin.cases with
    | zero => simp [unit, Ne.symm (Fin.succ_ne_zero _), sum_zero, Rat.add_zero]
    | succ i => simpa [unit, Fin.succ_ne_zero, Rat.zero_add] using ih i (fun j => f j.succ)

theorem left_unit (a : Table m n) : mul (unit m) a = a := by
  funext i j
  exact sum_unit i (fun t => a t j)

theorem right_unit (a : Table m n) : mul a (unit n) = a := by
  funext i j
  unfold mul
  rw [← sum_unit j (a i)]
  simp only [unit, Rat.mul_comm (a i _), eq_comm (b := j)]

def power (a : Table n n) : Nat → Table n n
  | 0 => unit n
  | e+1 => mul (power a e) a

theorem power_add (a : Table n n) (x y : Nat) :
    power a (x+y) = mul (power a x) (power a y) := by
  induction y with
  | zero => rw [Nat.add_zero, power, right_unit]
  | succ y ih => rw [Nat.add_succ, power, ih, associative, power]

/-- Materialize products once so a composed expression reuses their entries. -/
abbrev Rows (m n : Nat) := Vector (Vector Rat n) m

def tabulate (a : Table m n) : Rows m n := Vector.ofFn fun i => Vector.ofFn (a i)
def lookup (rows : Rows m n) : Table m n := fun i j => rows[i.val][j.val]

theorem tabulate_exact (a : Table m n) : lookup (tabulate a) = a := by
  funext i j
  simp [lookup, tabulate]

def product (a : Table m n) (b : Table n k) : Rows m k :=
  tabulate fun i j => (List.ofFn fun t => a i t * b t j).foldl (· + ·) 0

theorem product_exact (a : Table m n) (b : Table n k) : mul a b = lookup (product a b) := by
  rw [product, tabulate_exact]
  funext i j
  exact List.sum_eq_foldl

/-- Binary powering over exact products. -/
def fast (a : Table n n) (e : Nat) : Rows n n :=
  if h : e = 0 then tabulate (unit n)
  else
    let half := lookup (fast a (e / 2))
    let square := product half half
    if e % 2 = 0 then square else product (lookup square) a
termination_by e
decreasing_by omega

theorem fast_exact (a : Table n n) (e : Nat) : power a e = lookup (fast a e) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rw [fast]
    split
    · subst e; rw [tabulate_exact, power]
    · dsimp only
      split <;> simp only [← ih (e/2) (by omega), ← product_exact, ← power_add]
      · exact congrArg (power a) (by omega)
      · rw [← power]; exact congrArg (power a) (by omega)

/-- First-row cofactor expansion for orders at most three. -/
def det : {n : Nat} → n ≤ 3 → Table n n → Rat
  | 0, _, _ => 1
  | 1, _, a => a 0 0
  | 2, _, a => a 0 0 * a 1 1 - a 0 1 * a 1 0
  | 3, _, a =>
    a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) -
    a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0) +
    a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0)
  | _+4, h, _ => by omega

private def pair (x y : Rat) (i : Fin 2) := if i.val = 0 then x else y
private def triple (x y z : Rat) (i : Fin 3) :=
  if i.val = 0 then x else if i.val = 1 then y else z

def adj : {n : Nat} → n ≤ 3 → Table n n → Table n n
  | 0, _, _ => unit 0
  | 1, _, _ => unit 1
  | 2, _, a => fun i j =>
    pair (pair (a 1 1) (-a 0 1) j) (pair (-a 1 0) (a 0 0) j) i
  | 3, _, a => fun i j =>
    triple
      (triple (a 1 1*a 2 2-a 1 2*a 2 1) (a 0 2*a 2 1-a 0 1*a 2 2)
        (a 0 1*a 1 2-a 0 2*a 1 1) j)
      (triple (a 1 2*a 2 0-a 1 0*a 2 2) (a 0 0*a 2 2-a 0 2*a 2 0)
        (a 0 2*a 1 0-a 0 0*a 1 2) j)
      (triple (a 1 0*a 2 1-a 1 1*a 2 0) (a 0 1*a 2 0-a 0 0*a 2 1)
        (a 0 0*a 1 1-a 0 1*a 1 0) j) i
  | _+4, h, _ => by omega

theorem det_unit (h : n ≤ 3) : det h (unit n) = 1 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide +kernel +revert

theorem det_mul (h : n ≤ 3) (a b : Table n n) :
    det h (mul a b) = det h a * det h b := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    simp [det, mul, sum, List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> grind

theorem adjugate (h : n ≤ 3) (a : Table n n) :
    mul a (adj h a) = scale (det h a) (unit n) ∧
    mul (adj h a) a = scale (det h a) (unit n) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    simp [funext_iff, Fin.forall_fin_succ, mul, sum, List.ofFn_succ, adj, det,
      pair, triple, scale, unit, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> grind

def IsInverse (a b : Table n n) := mul a b = unit n ∧ mul b a = unit n

theorem inverse_unique {a b c : Table n n} (hb : IsInverse a b) (hc : IsInverse a c) :
    b = c := by
  rw [← right_unit b, ← hc.1, ← associative, hb.2, left_unit]

theorem nonsingular (h : n ≤ 3) {a b : Table n n} (hb : mul a b = unit n) :
    det h a ≠ 0 := by
  intro hz
  have hd := det_mul h a b
  rw [hb, det_unit, hz, Rat.zero_mul] at hd
  contradiction

def invert (h : n ≤ 3) (a : Table n n) : Option (Table n n) :=
  if det h a = 0 then none else some (scale (det h a)⁻¹ (adj h a))

private theorem scale_mul (x : Rat) (a : Table m n) (b : Table n k) :
    mul (scale x a) b = scale x (mul a b) := by
  funext i j
  simp only [scale, mul, mul_sum, Rat.mul_assoc]

private theorem mul_scale (x : Rat) (a : Table m n) (b : Table n k) :
    mul a (scale x b) = scale x (mul a b) := by
  funext i j
  simp only [scale, mul, mul_sum, ← Rat.mul_assoc, Rat.mul_comm _ x]

theorem inverse_iff (h : n ≤ 3) (a b : Table n n) :
    invert h a = some b ↔ IsInverse a b := by
  unfold invert
  split
  · exact ⟨by simp, fun hb => absurd (by assumption) (nonsingular h hb.1)⟩
  · rename_i hn
    have hg : IsInverse a (scale (det h a)⁻¹ (adj h a)) := by
      unfold IsInverse
      rw [mul_scale, scale_mul, (adjugate h a).1, (adjugate h a).2]
      simp only [and_self]
      funext i j
      simp only [scale, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hn, Rat.one_mul]
    exact ⟨fun hb => Option.some.inj hb ▸ hg, fun hb => congrArg some (inverse_unique hg hb)⟩

theorem singular_iff (h : n ≤ 3) (a : Table n n) :
    det h a = 0 ↔ ¬ ∃ b, IsInverse a b := by
  simp only [← inverse_iff h, invert]
  split <;> simp [*]

open Classical in
noncomputable def inverse (a : Table n n) : Option (Table n n) :=
  if h : ∃ b, IsInverse a b then some (Classical.choose h) else none

theorem inverse_exact (h : n ≤ 3) (a : Table n n) :
    inverse a = invert h a := by
  unfold inverse
  split
  · rename_i he
    exact ((inverse_iff h _ _).mpr (Classical.choose_spec he)).symm
  · rename_i he
    rw [invert, ite_eq_left ((singular_iff h a).mpr he)]


/-! ### Every order -/

/-- The entry at a row and column, zero outside the table. -/
def element (a : Table m n) (i j : Nat) : Rat :=
  if h : i < m ∧ j < n then a ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Expansion along row r. Choosing c from pre ++ c :: post leaves pre ++ post,
    in order, to the minor. Signs alternate, starting with plus. -/
def cofactors (a : Table m n) (r : Nat) (minor : List Nat → Rat) :
    List Nat → List Nat → Rat
  | _, [] => 0
  | pre, c :: post => element a r c * minor (pre ++ post) - cofactors a r minor (pre ++ [c]) post

/-- Cofactor expansion along the first of the rows, over the columns in order. -/
def expand (a : Table m n) : List Nat → List Nat → Rat
  | [], _ => 1
  | r :: rs, cs => cofactors a r (expand a rs) [] cs

/-- First-row cofactor expansion of a square table of any order. -/
def determinant (a : Table n n) : Rat := expand a (List.range n) (List.range n)

theorem det_eq (h : n ≤ 3) (a : Table n n) : det h a = determinant a := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    simp [det, determinant, expand, cofactors, element, List.range_succ] <;> grind

/-- Values indexed by a membership list of columns. -/
inductive Trie where
  | leaf (x : Rat)
  | node (absent present : Trie)

def Trie.get : Trie → List Bool → Rat
  | .leaf x, _ => x
  | .node _ t, true :: bs => t.get bs
  | .node t _, false :: bs => t.get bs
  | .node _ _, [] => 0

/-- Columns i, i+1, ... are each absent or present in turn. -/
def Trie.build (f : List Nat → Rat) (i : Nat) : Nat → Trie
  | 0 => .leaf (f [])
  | k+1 => .node (build f (i+1) k) (build (fun cs => f (i :: cs)) (i+1) k)

/-- The membership list of increasing columns among i, i+1, ... -/
def key (i : Nat) : Nat → List Nat → List Bool
  | 0, _ => []
  | k+1, [] => false :: key (i+1) k []
  | k+1, c :: cs =>
    if c = i then true :: key (i+1) k cs else false :: key (i+1) k (c :: cs)

theorem Trie.get_build (f : List Nat → Rat) (i k : Nat) (cs : List Nat)
    (hs : cs.Pairwise (· < ·)) (hb : ∀ c ∈ cs, i ≤ c ∧ c < i + k) :
    (Trie.build f i k).get (key i k cs) = f cs := by
  induction k generalizing f i cs with
  | zero =>
    cases cs with
    | nil => rfl
    | cons c _ => have := hb c (List.mem_cons_self ..); omega
  | succ k ih =>
    cases cs with
    | nil => exact ih f (i+1) [] hs (by simp)
    | cons c cs =>
      have hc := hb c (List.mem_cons_self ..)
      rw [List.pairwise_cons] at hs
      by_cases e : c = i
      · subst e
        simp only [key, eq_self, ↓reduceIte, build, get]
        refine ih (fun cs => f (c :: cs)) (c+1) cs hs.2 fun d hd => ?_
        have := hs.1 d hd; have := hb d (List.mem_cons_of_mem _ hd); omega
      · simp only [key, e, ↓reduceIte, build, get]
        refine ih f (i+1) (c :: cs) (List.pairwise_cons.mpr hs) fun d hd => ?_
        rcases List.mem_cons.mp hd with rfl | hd
        · omega
        · have := hs.1 d hd; have := hb d (List.mem_cons_of_mem _ hd); omega

/-- Minors of the last k rows for every choice of k columns. Each is built
    from the stored minors of one row fewer. The let names them once, so
    compiled code shares them as the kernel does. -/
def minors (a : Table n n) : Nat → Trie
  | 0 => .leaf 1
  | k+1 =>
    let t := minors a k
    .build (cofactors a (n-(k+1)) (fun cs => t.get (key 0 n cs)) []) 0 n

/-- The determinant from all 2ⁿ stored minors. -/
def memo (a : Table n n) : Rat := (minors a n).get (key 0 n (List.range n))

private theorem cofactors_congr (a : Table m n) (r : Nat) (f g : List Nat → Rat)
    (cs : List Nat) (h : ∀ ds, ds.Sublist cs → ds.length + 1 = cs.length → f ds = g ds) :
    ∀ pre post, pre ++ post = cs → cofactors a r f pre post = cofactors a r g pre post := by
  intro pre post
  induction post generalizing pre with
  | nil => intro; rfl
  | cons c post ih =>
    intro e
    have s : (pre ++ post).Sublist cs := e ▸ (List.sublist_cons_self c post).append_left pre
    have l : (pre ++ post).length + 1 = cs.length := by rw [← e]; simp; omega
    simp only [cofactors, h _ s l, ih (pre ++ [c]) (by rw [← e]; simp)]

theorem minors_exact (a : Table n n) (k : Nat) (hk : k ≤ n) (cs : List Nat)
    (hs : cs.Pairwise (· < ·)) (hb : ∀ c ∈ cs, c < n) (hl : cs.length = k) :
    (minors a k).get (key 0 n cs) = expand a (List.range' (n-k) k) cs := by
  induction k generalizing cs with
  | zero => rfl
  | succ k ih =>
    rw [minors, Trie.get_build _ _ _ _ hs (fun c hc => ⟨Nat.zero_le _, by simpa using hb c hc⟩),
      List.range'_succ, (by omega : n - (k+1) + 1 = n - k), expand]
    refine cofactors_congr _ _ _ _ cs (fun ds hd hl' => ?_) [] cs rfl
    exact ih (by omega) ds (hs.sublist hd) (fun c hc => hb c (hd.subset hc)) (by omega)

theorem determinant_exact (a : Table n n) : determinant a = memo a := by
  rw [memo, minors_exact a n (Nat.le_refl n) _ List.pairwise_lt_range
    (fun _ => List.mem_range.mp) List.length_range, Nat.sub_self, ← List.range_eq_range']
  rfl

open LinearSystem in
/-- The system a x = e_k, one equation for each row of a. -/
def system (a : Table n n) (k : Fin n) : List Row :=
  List.ofFn fun i => ⟨List.ofFn (a i), unit n i k⟩

open LinearSystem in
/-- Solve for every column of the inverse. Each system must be consistent
    and leave no column free. -/
def eliminate (a : Table n n) : Option (Table n n) :=
  let forms := List.ofFn fun k => compile n (system a k)
  if forms.all fun f => f.ok && f.mask.count true == 0 then
    let columns := forms.map fun f => f.back 1 []
    some fun i k => (columns.getD k.val []).getD i.val 0
  else none

section
open LinearSystem

private theorem dot_ofFn (f g : Fin n → Rat) :
    dot (List.ofFn f) (List.ofFn g) = sum fun t => f t * g t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, List.ofFn_succ, dot, ih, sum_succ (fun t => f t * g t)]

private theorem dot_replicate (v : Vec) (k : Nat) : dot v (List.replicate k 0) = 0 := by
  induction v generalizing k with
  | nil => rfl
  | cons x v ih =>
    cases k with
    | zero => rfl
    | succ k => rw [List.replicate_succ, dot, ih, Rat.mul_zero, Rat.add_zero]

private theorem ofFn_getD (x : Vec) (h : x.length = n) :
    List.ofFn (fun i : Fin n => x.getD i.val 0) = x := by
  apply List.ext_getElem (by simp [h])
  intro i h₁ h₂
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

private theorem fits_iff (a : Table n n) (k : Fin n) (t : Rat) (x : Fin n → Rat) :
    Fits n (system a k) t (List.ofFn x) ↔ ∀ i, (sum fun s => a i s * x s) = unit n i k * t := by
  simp only [Fits, system, List.length_ofFn, List.mem_ofFn, true_and]
  constructor
  · intro h i
    rw [← dot_ofFn]
    exact h _ ⟨i, rfl⟩
  · rintro h _ ⟨i, rfl⟩
    rw [dot_ofFn]
    exact h i

private theorem all_ofFn (f : Fin n → Form) (p : Form → Bool) :
    (List.ofFn f).all p = true ↔ ∀ k, p (f k) = true := by
  simp [List.all_eq_true, List.mem_ofFn]

private theorem null_eq (rs : List Row) (h : (compile n rs).mask.count true = 0) {x : Vec}
    (hx : Fits n rs 0 x) : x = List.replicate n 0 := by
  have assigned (y : Vec) : Assigned n rs [] y := fun i hi => by
    have := (free_iff n rs i).mp hi
    exact absurd (List.mem_of_getElem? this) (List.count_eq_zero.mp h)
  have zero : Fits n rs 0 (List.replicate n 0) :=
    ⟨List.length_replicate .., fun r _ => by rw [dot_replicate, Rat.mul_zero]⟩
  rw [((parametrization n rs 0 [] x).mp ⟨hx, assigned x⟩).2,
    ((parametrization n rs 0 [] _).mp ⟨zero, assigned _⟩).2]

private theorem sum_mul_sub (f g h : Fin n → Rat) :
    (sum fun s => f s * (g s - h s)) = (sum fun s => f s * g s) - sum fun s => f s * h s := by
  induction n with
  | zero => exact Rat.sub_self.symm
  | succ n ih =>
    rw [sum_succ, sum_succ (fun s => f s * g s), sum_succ (fun s => f s * h s), ih]
    grind

theorem eliminate_some {a b : Table n n} (h : eliminate a = some b) : IsInverse a b := by
  dsimp only [eliminate] at h
  split at h
  · rename_i hall
    rw [all_ofFn] at hall
    have hk (k : Fin n) := by simpa using hall k
    have entry (i k : Fin n) : b i k = ((compile n (system a k)).back 1 []).getD i.val 0 := by
      rw [← Option.some.inj h]
      simp [List.getD_eq_getElem?_getD]
    have sol (k : Fin n) := ((parametrization n (system a k) 1 [] _).mpr ⟨.inl (hk k).1, rfl⟩).1
    have col (k : Fin n) : List.ofFn (fun i => b i k) = (compile n (system a k)).back 1 [] := by
      simp only [entry]
      exact ofFn_getD _ (sol k).1
    have hab : mul a b = unit n := by
      funext i k
      have s := sol k
      rw [← col k, fits_iff] at s
      have e := s i
      rw [Rat.mul_one] at e
      exact e
    refine ⟨hab, ?_⟩
    funext t j
    have hv : Fits n (system a j) 0 (List.ofFn fun s => mul b a s j - unit n s j) := by
      rw [fits_iff]
      intro i
      rw [Rat.mul_zero, sum_mul_sub]
      have e₁ := congrFun (congrFun (associative a b a) i) j
      rw [hab, left_unit] at e₁
      change mul a (mul b a) i j - mul a (unit n) i j = 0
      rw [← e₁, right_unit, Rat.sub_self]
    have := congrArg (fun l => l.getD t.val 0) (null_eq _ (hk j).2 hv)
    simp [List.getD_eq_getElem?_getD] at this
    grind
  · contradiction

theorem eliminate_none {a : Table n n} (h : eliminate a = none) : ¬ ∃ b, IsInverse a b := by
  rintro ⟨b, hab, hba⟩
  dsimp only [eliminate] at h
  split at h
  · contradiction
  · rename_i hall
    apply hall
    rw [all_ofFn]
    intro k
    have u : Unique n (system a k) := by
      refine ⟨List.ofFn fun i => b i k, ?_, fun y hy => ?_⟩
      · rw [fits_iff]
        intro i
        rw [Rat.mul_one]
        exact congrFun (congrFun hab i) k
      · have hl := hy.1
        rw [← ofFn_getD y hl] at hy ⊢
        rw [fits_iff] at hy
        congr 1
        funext t
        let c : Table n 1 := fun s _ => y.getD s.val 0
        have e := congrFun (congrFun (associative b a c) t) 0
        rw [hba, left_unit] at e
        simp only [mul, c, hy, Rat.mul_one] at e
        rw [e]
        exact congrFun (congrFun (right_unit b) t) k
    obtain ⟨ok, cnt⟩ := (unique_iff n _).mp u
    simp [ok, cnt]

end

theorem inverse_eliminate (a : Table n n) : inverse a = eliminate a := by
  unfold inverse
  split
  · rename_i he
    cases hx : eliminate a with
    | none => exact absurd he (eliminate_none hx)
    | some b => exact congrArg some (inverse_unique (Classical.choose_spec he) (eliminate_some hx))
  · rename_i he
    cases hx : eliminate a with
    | none => rfl
    | some b => exact absurd ⟨b, eliminate_some hx⟩ he

/-- A literal is defined only when all entries are defined and its shape is exact. -/
def literal (m n : Nat) (xs : List (List (Option Rat))) : Option (Table m n) := do
  let ys : List (List Rat) ← xs.mapM fun row => row.mapM id
  if h : ys.length = m ∧ ∀ r ∈ ys, r.length = n then
    some fun i j =>
      have hi : i.val < ys.length := h.1.symm ▸ i.isLt
      have hj : j.val < List.length ys[i.val] := by
        rw [h.2 _ (List.getElem_mem hi)]
        exact j.isLt
      ys[i.val][j.val]
  else none

end

inductive Expr : Nat → Nat → Type where
  | literal (m n : Nat) (xs : List (List (Option Rat))) : Expr m n
  | unit (n : Nat) : Expr n n
  | add (a b : Expr m n) : Expr m n
  | sub (a b : Expr m n) : Expr m n
  | scale (x : Option Rat) (a : Expr m n) : Expr m n
  | transpose (a : Expr m n) : Expr n m
  | mul (a : Expr m n) (b : Expr n k) : Expr m k
  | power (a : Expr n n) (e : Nat) : Expr n n
  | inverse (a : Expr n n) : Expr n n

noncomputable def Expr.read : Expr m n → Option (Table m n)
  | .literal m n xs => Matrix.literal m n xs
  | .unit n => some (Matrix.unit n)
  | .add a b => do
    let x ← a.read
    let y ← b.read
    return fun i j => x i j + y i j
  | .sub a b => do
    let x ← a.read
    let y ← b.read
    return fun i j => x i j - y i j
  | .scale x a => do return Matrix.scale (← x) (← a.read)
  | .transpose a => do
    let x ← a.read
    return fun i j => x j i
  | .mul a b => do return Matrix.mul (← a.read) (← b.read)
  | .power a e => do return Matrix.power (← a.read) e
  | .inverse a => a.read.bind Matrix.inverse

def Expr.eval : Expr m n → Option (Table m n)
  | .literal m n xs => Matrix.literal m n xs
  | .unit n => some (Matrix.unit n)
  | .add a b => do
    let x ← a.eval
    let y ← b.eval
    return fun i j => x i j + y i j
  | .sub a b => do
    let x ← a.eval
    let y ← b.eval
    return fun i j => x i j - y i j
  | .scale x a => do return Matrix.scale (← x) (← a.eval)
  | .transpose a => do
    let x ← a.eval
    return fun i j => x j i
  | .mul a b => do return lookup (product (← a.eval) (← b.eval))
  | .power a e => do return lookup (fast (← a.eval) e)
  | .inverse a => do
    let x ← eliminate (← a.eval)
    return lookup (tabulate x)

theorem Expr.correct (a : Expr m n) : a.read = a.eval := by
  induction a <;> simp only [read, eval, *, fast_exact, product_exact]
  rename_i n a _
  simp only [tabulate_exact, show Matrix.inverse = eliminate from funext inverse_eliminate]
  cases a.eval <;> simp

inductive Query where
  | entry (a : Expr m n) (i : Fin m) (j : Fin n)
  | entries (a : Expr m n)
  | trace (a : Expr n n)
  | determinant (a : Expr n n)

def entries (a : Table m n) : List Rat := (List.ofFn fun i => List.ofFn (a i)).flatten

noncomputable def Query.read : Query → List (Option Rat)
  | .entry a i j => [a.read.map fun x => x i j]
  | .entries a => (a.read.toList.flatMap Matrix.entries).map some
  | .trace a => [a.read.map fun x => sum fun i => x i i]
  | .determinant a => [a.read.map Matrix.determinant]

def Query.eval : Query → List (Option Rat)
  | .entry a i j => [a.eval.map fun x => x i j]
  | .entries a => (a.eval.toList.flatMap Matrix.entries).map some
  | .trace a => [a.eval.map fun x => sum fun i => x i i]
  | .determinant a => [a.eval.map memo]

theorem Query.correct (q : Query) : q.read = q.eval := by
  cases q <;> simp only [read, eval, Expr.correct]
  rw [show Matrix.determinant = memo from funext determinant_exact]

noncomputable def reading (qs : List Query) := qs.flatMap Query.read
def solve (qs : List Query) := qs.flatMap Query.eval

theorem exact (qs : List Query) : reading qs = solve qs := by
  rw [reading, solve, show Query.read = Query.eval from funext Query.correct]

end Problema.Matrix

namespace Problema.Standard.Matrices

structure Input where
  queries : List Matrix.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Matrix.reading i.queries) i.bound

def run (i : Input) := Rationals.solve (Fraction.domain (Matrix.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Matrix.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Matrices
