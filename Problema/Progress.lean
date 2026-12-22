import Problema.Family

/- Costs of legal completions under fixed rules. A hidden continuation can
   have many costs or none at all. No sentinel marks an undisclosed proof. -/
namespace Problema.Progress

abbrev Costs := Nat → Prop

def Distance (p : Costs) (n : Nat) := Certified (Ask.optimize p Int.ofNat) n

theorem distance_iff {p : Costs} {n : Nat} :
    Distance p n ↔ p n ∧ Coverage (fun k => p k ∧ k < n) none := by
  constructor
  · rintro ⟨_,ok,least⟩
    exact ⟨ok,fun ⟨k,h,lt⟩ => Nat.not_lt.mpr (Int.ofNat_le.mp (least k h)) lt⟩
  · rintro ⟨ok,no⟩
    have h : (Ask.optimize p Int.ofNat).valid n :=
      ⟨ok,fun k hk => Int.ofNat_le.mpr (Nat.le_of_not_gt fun lt => no ⟨k,hk,lt⟩)⟩
    exact ⟨⟨n,h⟩,h⟩

/-- Each old completion admits a new one saving at least g. Negative g
    bounds a possible loss. The claim alone never asserts existence. -/
def Saves (p q : Costs) (g : Int) :=
  ∀ n, p n → ∃ m, q m ∧ (m : Int) + g ≤ n

variable {p q r : Costs} {g h : Int} {I : Type}

theorem Saves.trans (a : Saves p q g) (b : Saves q r h) : Saves p r (g+h) := by
  intro n hn
  obtain ⟨m,hm,_⟩ := a n hn
  obtain ⟨k,hk,_⟩ := b m hm
  exact ⟨k,hk,by omega⟩

theorem Saves.impossible (a : Saves p q g) (no : Coverage q none) : Coverage p none := by
  rintro ⟨n,hn⟩
  obtain ⟨m,hm,_⟩ := a n hn
  exact no ⟨m,hm⟩

theorem saves_iff {x y : Nat} (a : Distance p x) (b : Distance q y) :
    Saves p q g ↔ (y : Int) + g ≤ x := by
  constructor
  · intro step
    obtain ⟨m,hm,_⟩ := step x a.validity.1
    have := Int.ofNat_le.mp (b.validity.2 m hm)
    omega
  · intro bound n hn
    have := Int.ofNat_le.mp (a.validity.2 n hn)
    exact ⟨y,b.validity.1,by omega⟩

private theorem attained (h : ∃ n, p n) : ∃ x, Distance p x := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases cheaper : ∃ k, p k ∧ k < n
    · obtain ⟨k,hk,lt⟩ := cheaper
      exact ih k lt hk
    exact ⟨n,distance_iff.mpr ⟨hn,cheaper⟩⟩

/-- Knowing just that a completion exists suffices to compare the two
    actual minima. Neither the completion nor its cost is a public input. -/
theorem Saves.realized (a : Saves p q g) (existsOld : ∃ n, p n) :
    ∃ x y, Distance p x ∧ Distance q y ∧ g ≤ (x : Int) - y := by
  obtain ⟨x,hx⟩ := attained existsOld
  obtain ⟨m,hm,_⟩ := a x hx.validity.1
  obtain ⟨y,hy⟩ := attained ⟨m,hm⟩
  have := (saves_iff hx hy).mp a
  exact ⟨x,y,hx,hy,by omega⟩

/-- A common exit denotes the entire remaining state, including all
    obligations and reusable work. The legal prefix may have alternatives. -/
def Via (entry rest : I → Costs) : Costs :=
  fun n => ∃ i x y, entry i x ∧ rest i y ∧ n = x + y

/-- A sharp comparison without opening the rest of the proof. If one
    exit violates the claim, leave just that exit completable at zero cost. -/
theorem robust_iff {a b : I → Costs} :
    (∀ rest, Saves (Via a rest) (Via b rest) g) ↔ ∀ i, Saves (a i) (b i) g := by
  constructor
  · intro all i n hn
    obtain ⟨_,⟨j,m,k,hm,⟨rfl,rfl⟩,eq⟩,le⟩ :=
      all (fun j k => j = i ∧ k = 0) n ⟨i,n,0,hn,⟨rfl,rfl⟩,rfl⟩
    exact ⟨m,hm,by omega⟩
  · rintro each rest _ ⟨i,x,y,hx,hy,rfl⟩
    obtain ⟨m,ok,_⟩ := each i x hx
    exact ⟨m+y,⟨i,m,y,ok,hy,rfl⟩,by omega⟩

theorem prices_iff {a b : I → Costs} {u v : I → Nat}
    (ha : ∀ i, Distance (a i) (u i)) (hb : ∀ i, Distance (b i) (v i)) :
    (∀ rest, Saves (Via a rest) (Via b rest) g) ↔ ∀ i, (v i : Int) + g ≤ u i :=
  robust_iff.trans (forall_congr' fun i => saves_iff (ha i) (hb i))

variable {n : Nat}

private def pick (f : Fin (n+1) → Int) :=
  Domain.best f 0 (List.finRange (n+1))

private theorem pick_le (f : Fin (n+1) → Int) (i) : f (pick f) ≤ f i :=
  (Domain.best_spec f (List.finRange (n+1)) 0).2 i (List.mem_cons_of_mem _ (List.mem_finRange i))

/-- The worst saving over all hidden continuations. Negate the reverse
    guarantee for the other endpoint. -/
def guarantee (u v : Fin (n+1) → Nat) :=
  let diff := fun i => (u i : Int) - v i
  diff (pick diff)

theorem guarantee_iff {a b : Fin (n+1) → Costs} {u v : Fin (n+1) → Nat}
    (ha : ∀ i, Distance (a i) (u i)) (hb : ∀ i, Distance (b i) (v i)) :
    (∀ rest, Saves (Via a rest) (Via b rest) g) ↔ g ≤ guarantee u v := by
  rw [prices_iff ha hb]
  let diff := fun i => (u i : Int) - v i
  change _ ↔ g ≤ diff (pick diff)
  constructor
  · intro h
    have := h (pick diff)
    unfold diff at *
    omega
  · intro h i
    have := Int.le_trans h (pick_le diff i)
    unfold diff at *
    omega

theorem interval {a b : Fin (n+1) → Costs} {u v : Fin (n+1) → Nat}
    (ha : ∀ i, Distance (a i) (u i)) (hb : ∀ i, Distance (b i) (v i))
    {rest : Fin (n+1) → Costs} {x y : Nat} (hx : Distance (Via a rest) x)
    (hy : Distance (Via b rest) y) :
    guarantee u v ≤ (x : Int) - y ∧ (x : Int) - y ≤ -guarantee v u := by
  have := (saves_iff hx hy).mp ((guarantee_iff ha hb).mpr (Int.le_refl _) rest)
  have := (saves_iff hy hx).mp ((guarantee_iff hb ha).mpr (Int.le_refl _) rest)
  omega

/-- If the shift is exact, both directions transfer. This statement remains
    meaningful when neither side has a finite minimum. -/
theorem shift {x d : Nat} (a : Saves p q d) (b : Saves q p (-(d : Int))) :
    Distance p (x+d) ↔ Distance q x := by
  simp only [distance_iff,Coverage]
  constructor
  · rintro ⟨yes,no⟩
    obtain ⟨m,hm,le⟩ := a _ yes
    have bound (k) (hk : q k) : x ≤ k := by
      obtain ⟨j,hj,_⟩ := b _ hk
      exact Nat.le_of_not_gt fun lt => no ⟨j,hj,by omega⟩
    have := bound m hm
    exact ⟨(show m=x by omega) ▸ hm,fun ⟨k,hk,lt⟩ => Nat.not_lt.mpr (bound k hk) lt⟩
  · rintro ⟨yes,no⟩
    obtain ⟨m,hm,le⟩ := b _ yes
    have bound (k) (hk : p k) : x+d ≤ k := by
      obtain ⟨j,hj,_⟩ := a _ hk
      exact Nat.le_of_not_gt fun lt => no ⟨j,hj,by omega⟩
    have := bound m hm
    exact ⟨(show m=x+d by omega) ▸ hm,fun ⟨k,hk,lt⟩ => Nat.not_lt.mpr (bound k hk) lt⟩

/- A finite table of minimum entry costs. Each method reaches every exit.
   Information can identify a class of exits without revealing a proof.
   A constant observation models a decision made with no such help. -/
namespace Direction

variable {m d : Nat} {O : Type}

private def peak (f : Fin (n+1) → Nat) :=
  (List.ofFn f).max (by simp)

private theorem peak_le {f : Fin (n+1) → Nat} {b : Nat} :
    peak f ≤ b ↔ ∀ i, f i ≤ b := by
  rw [peak,List.max_le_iff]; simp only [List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]

abbrev Prices (m n : Nat) := Fin (m+1) → Fin (n+1) → Nat

structure Test (n : Nat) (O : Type) where
  observe : Fin (n+1) → O
  fee : Nat

variable (price : Prices m n) (test : Test n O)

/-- Loss against the best alternative for this exit, including the test fee. -/
def loss (i : Fin (n+1)) (a : Fin (m+1)) :=
  peak fun j => price a i + test.fee - price j i

def risk (policy : O → Fin (m+1)) :=
  peak fun i => loss price test i (policy (test.observe i))

-- If the signal concerns an optimal exit, compare to that completion.
-- The response may use any exit. A single viable exit makes the bound sharp.
theorem risk_iff (policy : O → Fin (m+1)) (r : Nat) :
    risk price test policy ≤ r ↔
      ∀ (rest : Fin (n+1) → Costs) i k, rest i k → ∀ a,
        ∃ j l, rest j l ∧ price (policy (test.observe i)) j + l + test.fee ≤ price a i + k + r := by
  simp only [risk,loss,peak_le]
  constructor
  · intro h rest i k ok a
    have := h i a
    exact ⟨i,k,ok,by omega⟩
  · intro h i a
    obtain ⟨j,l,⟨rfl,rfl⟩,le⟩ := h (fun j l => j=i ∧ l=0) i 0 ⟨rfl,rfl⟩ a
    omega

variable [DecidableEq O]

private def localRisk (o : O) (a : Fin (m+1)) :=
  peak fun i => if test.observe i = o then loss price test i a else 0

def respond (o : O) := pick fun a => (localRisk price test o a : Int)

theorem optimal (policy : O → Fin (m+1)) :
    risk price test (respond price test) ≤ risk price test policy := by
  apply peak_le.mpr
  intro i
  have bound : localRisk price test (test.observe i) (policy (test.observe i)) ≤
      risk price test policy := by
    apply peak_le.mpr
    intro j
    split
    · rename_i e
      rw [← e]
      exact peak_le.mp (Nat.le_refl (risk price test policy)) j
    · exact Nat.zero_le _
  have h := Nat.le_trans
    (Int.ofNat_le.mp (pick_le (fun a => (localRisk price test (test.observe i) a : Int)) _)) bound
  simpa only [ite_true,respond] using peak_le.mp h i

def score := risk price test (respond price test)

/-- A signal must be correct for some globally cheapest completion. The
    response consumes only the observation, even if several exits tie. -/
theorem informed {rest : Fin (n+1) → Costs} {o : O} {x : Nat}
    (best : Distance (fun t => ∃ a i k, rest i k ∧ t = price a i + k) x)
    (signal : ∃ a i k, rest i k ∧ x = price a i + k ∧ test.observe i = o) :
    Saves (fun t => ∃ a i k, rest i k ∧ t = price a i + k)
      (fun t => ∃ j l, rest j l ∧ t = price (respond price test o) j + l + test.fee)
      (-(score price test : Int)) := by
  intro t ht
  have lower := Int.ofNat_le.mp (best.validity.2 t ht)
  obtain ⟨a,i,k,ok,rfl,rfl⟩ := signal
  obtain ⟨j,l,h,le⟩ := (risk_iff price test (respond price test) _).mp
    (Nat.le_refl _) rest i k ok a
  exact ⟨_,⟨j,l,h,rfl⟩,by unfold score; omega⟩

/-- Minimize worst extra cost across all proposed tests and all responses.
    Include a free constant test to give the option of no discovery. -/
def choose (tests : Fin (d+1) → Test n O) :=
  pick fun j => (score price (tests j) : Int)

theorem valuable (tests : Fin (d+1) → Test n O) :
    Certified (Ask.optimize (fun _ => True) (fun j => (score price (tests j) : Int)))
      (choose price tests) ∧
    ∀ j policy, score price (tests (choose price tests)) ≤ risk price (tests j) policy := by
  have best (j) : score price (tests (choose price tests)) ≤ score price (tests j) :=
    Int.ofNat_le.mp (pick_le (fun i => (score price (tests i) : Int)) j)
  have ok := fun j (_ : True) => Int.ofNat_le.mpr (best j)
  exact ⟨⟨⟨_,trivial,ok⟩,trivial,ok⟩,fun j policy => Nat.le_trans (best j) (optimal _ _ policy)⟩

end Direction
end Problema.Progress
