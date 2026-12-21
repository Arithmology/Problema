import Problema.Standard

namespace Problema.Conjecture

/-- A positive guard enables the implication from the entire body to its head.
    An enabled clause with empty body is a fact. -/
structure Rule (n : Nat) where
  guard : Option Rat
  head : Fin n
  body : List (Fin n)

abbrev Theory (n : Nat) := List (Rule n)
abbrev Context (n : Nat) := List (Fin n)

variable {n : Nat}

def Rule.Active (r : Rule n) := ∃ w, r.guard = some w ∧ 0 < w

/-- Semantics quantifies over arbitrary truth assignments. -/
def Model (t : Theory n) (h : Context n) (v : Fin n → Prop) : Prop :=
  (∀ a ∈ h, v a) ∧ ∀ r ∈ t, r.Active → (∀ a ∈ r.body, v a) → v r.head

def Entails (t : Theory n) (h : Context n) (g : Fin n) : Prop :=
  ∀ v, Model t h v → v g

def Minimal (t : Theory n) (h : Context n) (g : Fin n) : Prop :=
  Entails t h g ∧ ∀ s ⊆ h, Entails t s g → h ⊆ s

/-- Natural deduction for definite clauses with a height budget. Assumptions
    cost zero. A fact or a rule application adds one level. -/
inductive Derivation (t : Theory n) (h : Context n) : Nat → Fin n → Prop
  | assumption {k : Nat} {a : Fin n} (m : a ∈ h) : Derivation t h k a
  | infer {k : Nat} (r : Rule n) (declared : r ∈ t) (active : r.Active)
      (proofs : ∀ a ∈ r.body, Derivation t h k a) : Derivation t h (k+1) r.head

variable {t : Theory n} {h : Context n} {g : Fin n} {k : Nat}

theorem Derivation.raise (p : Derivation t h k g) : Derivation t h (k+1) g := by
  induction p with
  | assumption m => exact .assumption m
  | infer r m a _ ih => exact .infer r m a ih

theorem Derivation.sound (p : Derivation t h k g) : Entails t h g := by
  intro v hv
  induction p with
  | assumption m => exact hv.1 _ m
  | infer r m a _ ih => exact hv.2 r m a ih

theorem weaken {s : Context n} (sub : h ⊆ s) (p : Entails t h g) : Entails t s g :=
  fun v hv => p v ⟨fun a ha => hv.1 a (sub ha),hv.2⟩

/-- A whole proof frontier fits in one natural number. -/
def mask (xs : Context n) : Nat := xs.foldr (fun a z => 2 ^ a.val ||| z) 0

def fire (t : Theory n) (m : Nat) : Nat :=
  t.foldr (fun r z =>
    if r.guard.any (0 < ·) && r.body.all (fun a => m.testBit a.val) then
      2 ^ r.head.val ||| z
    else z) 0

def search (t : Theory n) (h : Context n) : Nat → Nat
  | 0 => mask h
  | k+1 => mask h ||| fire t (search t h k)

def proved (t : Theory n) (h : Context n) (k : Nat) (a : Fin n) : Bool :=
  (search t h k).testBit a.val

theorem mask_exact (s : Context n) (a : Fin n) : (mask s).testBit a.val ↔ a ∈ s := by
  induction s with
  | nil => simp [mask]
  | cons b s ih =>
    change (2 ^ b.val ||| mask s).testBit a.val = true ↔ _
    simp [Nat.testBit_or,Nat.testBit_two_pow,ih,Fin.val_inj]
    rw [eq_comm (a := b) (b := a)]

theorem fire_exact (t : Theory n) (m : Nat) (a : Fin n) :
    (fire t m).testBit a.val ↔
      ∃ r ∈ t, r.Active ∧ (∀ b ∈ r.body, m.testBit b.val) ∧ r.head = a := by
  induction t with
  | nil => simp [fire]
  | cons r t ih =>
    change (if r.guard.any (0 < ·) && r.body.all (fun b => m.testBit b.val) then
        2 ^ r.head.val ||| fire t m else fire t m).testBit a.val = true ↔ _
    split <;> simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      Fin.val_inj,ih,List.mem_cons,Rule.Active,Bool.and_eq_true,Option.any_eq_true,
      List.all_eq_true] at * <;> grind

/-- Each bit witnesses a derivation within the stated budget, and every such
    proof is found, including alternative proofs with different heights. -/
theorem search_exact (t : Theory n) (h : Context n) (k : Nat) (a : Fin n) :
    proved t h k a ↔ Derivation t h k a := by
  induction k generalizing a with
  | zero =>
    rw [proved,search,mask_exact]
    exact ⟨.assumption,fun p => by cases p; assumption⟩
  | succ k ih =>
    rw [proved,search,Nat.testBit_or,Bool.or_eq_true,mask_exact,fire_exact]
    constructor
    · rintro (m | ⟨r,m,e,b,rfl⟩)
      · exact .assumption m
      · exact .infer r m e (fun x hx => (ih x).mp (b x hx))
    · intro p
      cases p with
      | assumption m => exact .inl m
      | infer r m e b => exact .inr ⟨r,m,e,fun x hx => (ih x).mpr (b x hx),rfl⟩

def frontier (t : Theory n) (h : Context n) (k : Nat) : Context n :=
  (List.finRange n).filter (proved t h k)

theorem frontier_exact (t : Theory n) (h : Context n) (k : Nat) (a : Fin n) :
    a ∈ frontier t h k ↔ Derivation t h k a := by
  simp [frontier,search_exact]

private theorem grows (p : ¬Model t h (Derivation t h k)) :
    (frontier t h k).length < (frontier t h (k+1)).length := by
  have fresh : ∃ a, Derivation t h (k+1) a ∧ ¬Derivation t h k a := by
    apply Classical.byContradiction
    intro no
    apply p
    refine ⟨fun _ m => .assumption m,fun r m e b => ?_⟩
    exact Classical.byContradiction fun absent => no ⟨r.head,.infer r m e b,absent⟩
  obtain ⟨a,yes,no⟩ := fresh
  have nd : (a :: frontier t h k).Nodup := List.nodup_cons.mpr
    ⟨fun m => no ((frontier_exact ..).mp m),(List.nodup_finRange n).filter _⟩
  apply nd.length_le_of_subset (l₂ := frontier t h (k+1))
  intro x hx
  rw [frontier_exact]
  rcases List.mem_cons.mp hx with rfl | m
  · exact yes
  · exact ((frontier_exact ..).mp m).raise

/-- Each unsuccessful saturation round adds a new atom. At the alphabet
    size, the derivable atoms therefore form a model. -/
theorem saturated (t : Theory n) (h : Context n) : Model t h (Derivation t h n) := by
  have bound (k : Nat) (p : ¬Model t h (Derivation t h k)) :
      k < (frontier t h (k+1)).length := by
    suffices k ≤ (frontier t h k).length from Nat.lt_of_le_of_lt this (grows p)
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have prior : ¬Model t h (Derivation t h k) := by
        intro hv
        apply p
        refine ⟨fun _ m => .assumption m, fun r m e b => ?_⟩
        exact (hv.2 r m e (fun a ha => (b a ha).sound _ hv)).raise
      exact Nat.lt_of_le_of_lt (ih prior) (grows prior)
  apply Classical.byContradiction
  intro p
  have lim : (frontier t h (n+1)).length ≤ n := by
    simpa [frontier] using List.length_filter_le (proved t h (n+1)) (List.finRange n)
  exact Nat.not_lt_of_ge lim (bound n p)

theorem completeness (t : Theory n) (h : Context n) (g : Fin n) :
    Entails t h g ↔ Derivation t h n g :=
  ⟨fun p => p _ (saturated t h), Derivation.sound⟩

def entails (t : Theory n) (h : Context n) (g : Fin n) := proved t h n g

theorem entails_exact (t : Theory n) (h : Context n) (g : Fin n) :
    entails t h g ↔ Entails t h g := (search_exact ..).trans (completeness ..).symm

def depth (t : Theory n) (h : Context n) (g : Fin n) :=
  (List.range (n+1)).find? (fun k => proved t h k g)

theorem shortest (t : Theory n) (h : Context n) (g : Fin n) (d : Nat) :
    depth t h g = some d ↔ Derivation t h d g ∧ ∀ j < d, ¬Derivation t h j g := by
  simp only [depth,List.find?_eq_some_iff_getElem,List.getElem_range,
    List.length_range,search_exact,Bool.not_eq_eq_eq_not,Bool.not_true]
  constructor
  · rintro ⟨p,i,_,rfl,hj⟩
    exact ⟨p,fun j lt hj' => by have := hj j lt; simp [(search_exact ..).mpr hj'] at this⟩
  · rintro ⟨p,no⟩
    have le : d ≤ n := Nat.le_of_not_gt fun gt => no n gt ((completeness ..).mp p.sound)
    exact ⟨p,d,Nat.lt_succ_of_le le,rfl,fun j lt => by simpa [← search_exact] using no j lt⟩

def countermodel (t : Theory n) (h : Context n) (g : Fin n) : Option Nat :=
  if entails t h g then none else some (mask (frontier t h n))

theorem countermodel_exact (t : Theory n) (h : Context n) (g : Fin n) (m : Nat) :
    countermodel t h g = some m →
      Model t h (fun a => m.testBit a.val) ∧ ¬m.testBit g.val ∧
        ∀ v, Model t h v → ∀ a : Fin n, m.testBit a.val → v a := by
  intro eq
  unfold countermodel at eq
  split at eq
  · contradiction
  · rename_i fail
    cases eq
    have e : (fun a : Fin n => (mask (frontier t h n)).testBit a.val = true) =
        Derivation t h n := by
      funext a
      exact propext ((mask_exact ..).trans (frontier_exact ..))
    rw [e]
    simp only [mask_exact,frontier_exact]
    exact ⟨saturated ..,fun p => fail ((search_exact ..).mpr p),fun v hv _ p => p.sound v hv⟩

theorem proof_or_countermodel (t : Theory n) (h : Context n) (g : Fin n) :
    (∃ d, depth t h g = some d) ↔ countermodel t h g = none := by
  simp only [shortest,countermodel,ite_eq_left_iff,
    Option.some_ne_none,imp_false,Classical.not_not,entails_exact]
  constructor
  · rintro ⟨d,p,_⟩
    exact p.sound
  · intro p
    cases eq : depth t h g with
    | some d => exact ⟨d,(shortest ..).mp eq⟩
    | none =>
      rw [depth,List.find?_eq_none] at eq
      exact False.elim (eq n (List.mem_range.mpr (Nat.lt_succ_self _)) ((entails_exact ..).mpr p))

/-- Generate all conjunctions over a hypothesis pool. The order of the pool
    fixes the order of presentation, without changing semantic minimality. -/
def candidates : Context n → List (Context n)
  | [] => [[]]
  | a :: xs =>
    let tail := candidates xs
    tail ++ tail.map (a :: ·)

theorem candidates_exact (pool s : Context n) :
    s ∈ candidates pool ↔ s.Sublist pool := by
  induction pool generalizing s with
  | nil => simp [candidates]
  | cons a xs ih =>
    simp only [candidates,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
    grind

def minimal (t : Theory n) (s : Context n) (g : Fin n) : Bool :=
  entails t s g && s.all fun a => !entails t (s.filter (· != a)) g

/-- Single deletions suffice to test minimality against every subcontext. -/
theorem minimal_exact (t : Theory n) (s : Context n) (g : Fin n) :
    minimal t s g ↔ Minimal t s g := by
  simp only [minimal,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,
    Bool.eq_false_iff,ne_eq,entails_exact,Minimal]
  constructor
  · rintro ⟨p,necessary⟩
    refine ⟨p,fun h sub q a ha => ?_⟩
    apply Classical.byContradiction
    intro absent
    apply necessary a ha
    apply weaken _ q
    intro x hx
    exact List.mem_filter.mpr ⟨sub hx, by simp; exact fun e => absent (e ▸ hx)⟩
  · rintro ⟨p,least⟩
    refine ⟨p,fun a ha q => ?_⟩
    have m := least (s.filter (· != a)) List.filter_sublist.subset q ha
    simp at m

def explanations (t : Theory n) (pool : Context n) (g : Fin n) :=
  (candidates pool).filter (fun s => minimal t s g)

theorem explanations_exact (t : Theory n) (pool : Context n) (g : Fin n) (s : Context n) :
    s ∈ explanations t pool g ↔ s.Sublist pool ∧ Minimal t s g := by
  rw [explanations,List.mem_filter,candidates_exact,minimal_exact]

/-- Each generated implication admits a shortest proof. Removing any one
    hypothesis exposes a countermodel of the weakened premise set. -/
theorem explanation_evidence {pool s : Context n} (m : s ∈ explanations t pool g) :
    (∃ d, depth t s g = some d) ∧
      ∀ a ∈ s, ∃ code, countermodel t (s.filter (· != a)) g = some code := by
  have valid := (List.mem_filter.mp m).2
  simp only [minimal,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_eq_eq_not,
    Bool.not_true] at valid
  refine ⟨(proof_or_countermodel ..).mpr ?_, fun a ha => ?_⟩
  · simp [countermodel,valid.1]
  · simp [countermodel,valid.2 a ha]

inductive Query (n : Nat) where
  | explain (pool : Context n) (goal : Fin n)
  | theorems (h : Context n)
  | follows (h : Context n) (goal : Fin n)
  | height (h : Context n) (goal : Fin n)
  | refute (h : Context n) (goal : Fin n)

def scalar (x : Nat) : Option Rat := some x

open scoped Classical in
noncomputable def Query.read (t : Theory n) : Query n → List (Option Rat)
  | .explain pool g =>
    ((candidates pool).filter fun s => decide (Minimal t s g)).map (scalar ∘ mask)
  | .theorems h =>
    ((List.finRange n).filter fun a => decide (Entails t h a)).map (scalar ∘ Fin.val)
  | .follows h g => [some (if Entails t h g then 1 else 0)]
  | .height h g =>
    [((List.range (n+1)).find? fun d => decide (Derivation t h d g)).bind scalar]
  | .refute h g =>
    [if Entails t h g then none
     else scalar (mask ((List.finRange n).filter fun a => decide (Entails t h a)))]

def Query.eval (t : Theory n) : Query n → List (Option Rat)
  | .explain pool g => (explanations t pool g).map (scalar ∘ mask)
  | .theorems h => (frontier t h n).map (scalar ∘ Fin.val)
  | .follows h g => [some (if entails t h g then 1 else 0)]
  | .height h g => [(depth t h g).bind scalar]
  | .refute h g => [(countermodel t h g).bind scalar]

theorem Query.exact (t : Theory n) (q : Query n) : q.read t = q.eval t := by
  classical
  have em (s : Context n) (a : Fin n) : decide (Entails t s a) = proved t s n a :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (entails_exact ..).symm)
  have mi (s : Context n) (a : Fin n) : decide (Minimal t s a) = minimal t s a :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (minimal_exact ..).symm)
  have de (s : Context n) (a : Fin n) (d : Nat) :
      decide (Derivation t s d a) = proved t s d a :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (search_exact ..).symm)
  cases q with
  | explain => simp only [read,eval,explanations,mi]
  | height => simp only [read,eval,depth,de]
  | theorems => simp only [read,eval,frontier,em]
  | follows => simp only [read,eval,entails_exact]
  | refute =>
    simp only [read,eval,countermodel,frontier,em,entails_exact]
    split <;> rfl

noncomputable def reading (n : Nat) (t : Theory n) (qs : List (Query n)) :=
  qs.flatMap (Query.read t)

def solve (n : Nat) (t : Theory n) (qs : List (Query n)) := qs.flatMap (Query.eval t)

theorem exact (n : Nat) (t : Theory n) (qs : List (Query n)) :
    reading n t qs = solve n t qs := by
  rw [reading,solve,funext (Query.exact t)]

end Problema.Conjecture

namespace Problema.Standard.Conjectures

structure Input where
  n : Nat
  theory : Conjecture.Theory n
  queries : List (Conjecture.Query n)
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Conjecture.reading i.n i.theory i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Conjecture.solve i.n i.theory i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Conjecture.exact i.n i.theory i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Conjectures
