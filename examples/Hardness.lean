import Problema.Family

/- Costs belong to the mathematical question. The checker need not measure
   its own work or assume that a search found a shortest answer. -/
namespace Hardness
open Problema

section
variable {A B : Type} {p : A → Prop} {c : A → Nat} {k : Nat}

def Exact (p : A → Prop) (c : A → Nat) (k : Nat) :=
  ∃ x, Certified (Ask.optimize p (fun y => (c y : Int))) x ∧ c x = k

theorem exact_iff : Exact p c k ↔
    (∃ x, Certified (Ask.one p) x ∧ c x = k) ∧ Coverage (fun x => p x ∧ c x < k) none := by
  constructor
  · rintro ⟨x, ⟨_, hx, best⟩, rfl⟩
    refine ⟨⟨x, ⟨⟨x,hx⟩,hx⟩, rfl⟩, ?_⟩
    rintro ⟨y,hy,lt⟩
    exact (Nat.not_lt.mpr (Int.ofNat_le.mp (best y hy))) lt
  · rintro ⟨⟨x,hx,rfl⟩, no⟩
    have h : p x ∧ ∀ y, p y → (c x : Int) ≤ c y :=
      ⟨hx.validity, fun y hy => Int.ofNat_le.mpr (Nat.le_of_not_gt fun lt => no ⟨y,hy,lt⟩)⟩
    exact ⟨x, ⟨⟨x,h⟩,h⟩, rfl⟩

theorem Exact.bound (h : Exact p c k) {x : A} (hx : p x) : k ≤ c x :=
  Nat.le_of_not_gt fun lt => (exact_iff.mp h).2 ⟨x,hx,lt⟩

theorem Exact.witness (h : Exact p c k) : ∃ x, p x ∧ c x = k := by
  obtain ⟨x,hx,e⟩ := (exact_iff.mp h).1
  exact ⟨x,hx.validity,e⟩

theorem minimum (w : ∃ x, p x ∧ c x = k) (lb : ∀ x, p x → k ≤ c x) : Exact p c k := by
  obtain ⟨x,hx,e⟩ := w
  refine exact_iff.mpr ⟨⟨x,⟨⟨x,hx⟩,hx⟩,e⟩,?_⟩
  rintro ⟨y,hy,lt⟩
  exact (Nat.not_lt.mpr (lb y hy)) lt

/-- Pairing preserves the two obligations. The chosen cost determines the optimum. -/
theorem paired {q : B → Prop} {d : B → Nat} {j : Nat} (h : Exact p c k) (g : Exact q d j)
    (f : Nat → Nat → Nat) (mono : ∀ {u v s t}, u ≤ s → v ≤ t → f u v ≤ f s t) :
    Exact (Certified ((Ask.one p).both (Ask.one q))) (fun xy => f (c xy.1) (d xy.2)) (f k j) := by
  obtain ⟨x,hx,rfl⟩ := (exact_iff.mp h).1
  obtain ⟨y,hy,rfl⟩ := (exact_iff.mp g).1
  apply minimum ⟨(x,y),(both_iff _ _ _ _).mpr ⟨hx,hy⟩,rfl⟩
  intro xy good
  obtain ⟨a,b⟩ := (both_iff _ _ xy.1 xy.2).mp good
  exact mono (h.bound a.validity) (g.bound b.validity)

end

namespace Rotation

inductive Term where
  | atom (letter : Char)
  | mul (left right : Term)
  deriving DecidableEq

local infixl:70 " ⋄ " => Term.mul

def word : Term → List Char
  | .atom a => [a]
  | .mul l r => word l ++ word r

inductive Step : Term → Term → Prop where
  | right (x y z) : Step ((x ⋄ y) ⋄ z) (x ⋄ (y ⋄ z))
  | left (x y z) : Step (x ⋄ (y ⋄ z)) ((x ⋄ y) ⋄ z)
  | first {x y} (z) : Step x y → Step (x ⋄ z) (y ⋄ z)
  | second {x y} (z) : Step x y → Step (z ⋄ x) (z ⋄ y)

theorem Step.symm {x y} (s : Step x y) : Step y x := by
  induction s with
  | right => exact .left _ _ _
  | left => exact .right _ _ _
  | first z _ ih => exact .first z ih
  | second z _ ih => exact .second z ih

theorem Step.preserves {x y} (s : Step x y) : word x = word y := by
  induction s <;> simp_all [word]

def moves : Term → List Term
  | .atom _ => []
  | .mul l r =>
    (match l with
     | .mul a b => [a ⋄ (b ⋄ r)]
     | _ => []) ++
    (match r with
     | .mul b c => [(l ⋄ b) ⋄ c]
     | _ => []) ++
    (moves l).map (· ⋄ r) ++ (moves r).map (l ⋄ ·)

theorem moves_iff (x y) : y ∈ moves x ↔ Step x y := by
  constructor
  · induction x generalizing y with
    | atom => simp [moves]
    | mul l r ih jh =>
      simp only [moves, List.mem_append, List.mem_map]
      rintro (((h|h)|⟨z,h,rfl⟩)|⟨z,h,rfl⟩)
      · cases l <;> simp at h
        rw [h]; exact .right _ _ _
      · cases r <;> simp at h
        rw [h]; exact .left _ _ _
      · exact .first _ (ih _ h)
      · exact .second _ (jh _ h)
  · intro s
    induction s with
    | right | left => simp [moves]
    | first _ _ ih => simp [moves, ih]
    | second _ _ ih => simp [moves, ih]

-- The start is implicit. Each entry is the result of one rotation.
def Chain (x y : Term) : List Term → Prop
  | [] => x = y
  | z :: zs => Step x z ∧ Chain z y zs

def within (x y : Term) : Nat → Bool
  | 0 => decide (x = y)
  | n+1 => decide (x = y) || (moves x).any (fun z => within z y n)

theorem within_iff (x y n) :
    within x y n = true ↔ ∃ xs, Chain x y xs ∧ xs.length ≤ n := by
  induction n generalizing x with
  | zero => simp [within, Chain]
  | succ n ih =>
    simp only [within, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, moves_iff, ih]
    constructor
    · rintro (eq | ⟨z,h,zs,hz,le⟩)
      · exact ⟨[],eq,Nat.zero_le _⟩
      · exact ⟨z::zs,⟨h,hz⟩,Nat.succ_le_succ le⟩
    · rintro ⟨_|⟨z,zs⟩,h,le⟩
      · exact .inl h
      · exact .inr ⟨z,h.1,zs,h.2,Nat.le_of_succ_le_succ le⟩

theorem reverse_chain {x y xs} (h : Chain x y xs) :
    ∃ ys, Chain y x ys ∧ ys.length = xs.length := by
  suffices ∀ z zs, Chain x z zs → ∃ ys, Chain y z ys ∧ ys.length = xs.length + zs.length by
    simpa using this x [] rfl
  induction xs generalizing x with
  | nil => simp [Chain] at h; subst y; exact fun _ zs hz => ⟨zs,hz,by simp⟩
  | cons u us ih =>
    intro z zs hz
    obtain ⟨ys,hy,e⟩ := ih h.2 z (x::zs) ⟨h.1.symm,hz⟩
    exact ⟨ys,hy,by simp at *; omega⟩

-- Split at every possible outer product. Fuel bounds the height.
def forms : Nat → List Char → List Term
  | _, [a] => [.atom a]
  | 0, _ => []
  | n+1, xs =>
    (List.range (xs.length - 1)).flatMap fun i =>
      (forms n (xs.take (i+1))).flatMap fun l =>
        (forms n (xs.drop (i+1))).map (l ⋄ ·)

theorem word_pos (t) : 0 < (word t).length := by
  induction t <;> simp [word] <;> omega

theorem included (t n) (h : (word t).length ≤ n + 1) : t ∈ forms n (word t) := by
  induction t generalizing n with
  | atom a => cases n <;> simp [forms, word]
  | mul l r ih jh =>
    have hl := word_pos l
    have hr := word_pos r
    simp only [word, List.length_append] at h
    cases n with
    | zero => omega
    | succ n =>
      have many : ∀ a, word l ++ word r ≠ [a] := by
        intro a he
        have := congrArg List.length he
        simp at this
        omega
      rw [word, forms]
      case x_2 => exact many
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.length_append]
      refine ⟨(word l).length - 1, by omega, l, ?_, r, ?_, rfl⟩
      · rw [Nat.sub_add_cancel hl, List.take_left]
        exact ih n (by omega)
      · rw [Nat.sub_add_cancel hl, List.drop_left]
        exact jh n (by omega)

def a := Term.atom 'a'
def b := Term.atom 'b'
def c := Term.atom 'c'
def d := Term.atom 'd'
def e := Term.atom 'e'
def letters := ['a','b','c','d','e']
def five := forms 4 letters
def base := a ⋄ b ⋄ c ⋄ d ⋄ e
def refs := five.filter (· != base)
def lhs := a ⋄ ((b ⋄ c) ⋄ (d ⋄ e))
def rhs := ((a ⋄ b) ⋄ (c ⋄ d)) ⋄ e
def path := [(a ⋄ (b ⋄ c)) ⋄ (d ⋄ e), ((a ⋄ b) ⋄ c) ⋄ (d ⋄ e), base, rhs]

theorem catalog : five.Nodup ∧ five.length = 14 ∧ refs.length = 13 ∧
    ∀ t, t ∈ five ↔ word t = letters := by
  refine ⟨by decide, by decide, by decide, fun t => ⟨?_,?_⟩⟩
  · intro ht
    have all : five.all (fun z => decide (word z = letters)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp all t ht)
  · intro ht
    unfold five
    rw [← ht]
    exact included t 4 (by rw [ht]; decide)

theorem four : Exact (Chain lhs rhs) List.length 4 := by
  have good : Chain lhs rhs path :=
    ⟨.left _ _ _, .first _ (.left _ _ _), .left _ _ _, .first _ (.right _ _ _), rfl⟩
  refine minimum ⟨path,good,rfl⟩ ?_
  intro xs h
  have no : within lhs rhs 3 = false := by decide
  apply Nat.le_of_not_gt
  intro lt
  have := (within_iff lhs rhs 3).mpr ⟨xs,h,by omega⟩
  simp [no] at this

theorem strict (t) (ht : t ∈ refs) :
    ∃ xs, Chain base t xs ∧ ∀ ys, Chain lhs rhs ys → xs.length < ys.length := by
  have check : refs.all (fun z => within base z 3) = true := by decide
  obtain ⟨xs,hx,le⟩ := (within_iff _ _ _).mp (List.all_eq_true.mp check _ ht)
  exact ⟨xs,hx,fun _ hy => Nat.lt_of_le_of_lt le (four.bound hy)⟩

set_option maxHeartbeats 4000000 in
theorem diameter : Certified (Ask.prove (∀ x y, word x = letters → word y = letters →
    ∃ xs, Chain x y xs ∧ xs.length ≤ 4)) () := by
  have check : five.all (fun x => five.all (fun y => within x y 4)) = true := by decide
  have upper : ∀ x y, word x = letters → word y = letters →
      ∃ xs, Chain x y xs ∧ xs.length ≤ 4 := by
    intro x y hx hy
    have row := List.all_eq_true.mp check x ((catalog.2.2.2 x).mpr hx)
    exact (within_iff x y 4).mp (List.all_eq_true.mp row y ((catalog.2.2.2 y).mpr hy))
  exact ⟨upper,upper⟩

def oneStep := Chain base rhs
theorem one : Exact oneStep List.length 1 := by
  apply minimum ⟨[rhs], ⟨.first _ (.right _ _ _),rfl⟩, rfl⟩
  rintro (_|xs) h
  · exact absurd (show base = rhs from h) (by decide)
  · simp

def joint (q : List Term → Prop) := Certified ((Ask.one (Chain lhs rhs)).both (Ask.one q))

theorem work : Exact (joint oneStep) (fun w => w.1.length + w.2.length) 5 :=
  paired four one Nat.add (fun h g => Nat.add_le_add h g)

theorem rounds : Exact (joint oneStep) (fun w => max w.1.length w.2.length) 4 :=
  paired four one max (by intros; omega)

theorem zero : Exact (Chain base base) List.length 0 :=
  minimum ⟨[],show Chain base base [] from rfl,rfl⟩ (fun _ _ => Nat.zero_le _)

theorem noGain : Exact (joint (Chain base base)) (fun w => w.1.length + w.2.length) 4 :=
  paired four zero Nat.add (fun h g => Nat.add_le_add h g)

end Rotation

namespace Cases

-- F a i means assignment a violates the original clause with label i.
-- We only need the truth condition of a clause, so arbitrary rules work too.
abbrev Rules (V I : Type) := (V → Bool) → I → Prop
def Models {V I} (F : Rules V I) (a : V → Bool) := ∀ i, ¬ F a i

inductive Tree (V I : Type) where
  | leaf (label : I)
  | ask (bit : V) (low high : Tree V I)

variable {V I J : Type}

namespace Tree

def run : Tree V I → (V → Bool) → I
  | .leaf i, _ => i
  | .ask v l r, a => if a v then r.run a else l.run a

def leaves : Tree V I → Nat
  | .leaf _ => 1
  | .ask _ l r => l.leaves + r.leaves

def depth : Tree V I → Nat
  | .leaf _ => 0
  | .ask _ l r => max l.depth r.depth + 1

theorem positive (t : Tree V I) : 0 < t.leaves := by
  induction t <;> simp only [leaves] <;> omega

-- Lift old queries past a fresh selector and relabel the input clauses.
def lift (f : I → J) : Tree V I → Tree (Option V) J
  | .leaf i => .leaf (f i)
  | .ask v l r => .ask (some v) (l.lift f) (r.lift f)

@[simp] theorem run_lift (t : Tree V I) (f : I → J) (a) :
    (t.lift f).run a = f (t.run (fun v => a (some v))) := by
  induction t <;> simp [lift,run, *] <;> split <;> rfl

@[simp] theorem leaves_lift (t : Tree V I) (f : I → J) : (t.lift f).leaves = t.leaves := by
  induction t <;> simp [lift,leaves, *]

@[simp] theorem depth_lift (t : Tree V I) (f : I → J) : (t.lift f).depth = t.depth := by
  induction t <;> simp [lift,depth, *]

def extend (b : Bool) (a : V → Bool) : Option V → Bool
  | none => b
  | some v => a v

-- A tree may query the selector repeatedly. Bypass every such query.
def fixBit (b : Bool) (f : I → J) : Tree (Option V) I → Tree V J
  | .leaf i => .leaf (f i)
  | .ask none l r => if b then r.fixBit b f else l.fixBit b f
  | .ask (some v) l r => .ask v (l.fixBit b f) (r.fixBit b f)

theorem fix_spec (t : Tree (Option V) I) (b : Bool) (f : I → J) :
    (t.fixBit b f).leaves ≤ t.leaves ∧ (t.fixBit b f).depth ≤ t.depth ∧
    ∀ a, (t.fixBit b f).run a = f (t.run (extend b a)) := by
  induction t with
  | leaf => exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ => rfl⟩
  | ask v l r hl hr =>
    obtain ⟨_,_,el⟩ := hl
    obtain ⟨_,_,er⟩ := hr
    cases v with
    | none => cases b <;> simp [fixBit,leaves,depth,run,extend,el,er] <;> omega
    | some v =>
      simp only [fixBit,leaves,depth,run,extend,el,er]
      exact ⟨by omega,by omega,fun a => by by_cases h : a v = true <;> simp [h]⟩

end Tree
open Tree

def Refutes (F : Rules V I) (t : Tree V I) := ∀ a, F a (t.run a)

theorem sound {F : Rules V I} {t} (h : Refutes F t) : Coverage (Models F) none := by
  rintro ⟨a,ok⟩
  exact ok _ (h a)

def choice (F : Rules V I) (G : Rules V J) : Rules (Option V) (I ⊕ J)
  | a, .inl i => a none = false ∧ F (fun v => a (some v)) i
  | a, .inr j => a none = true ∧ G (fun v => a (some v)) j

variable {F : Rules V I} {G : Rules V J}

theorem feasible : (∃ a, Models (choice F G) a) ↔ (∃ a, Models F a) ∨ ∃ a, Models G a := by
  constructor
  · rintro ⟨a,h⟩
    cases e : a none with
    | false => exact .inl ⟨_,fun i hi => h (.inl i) ⟨e,hi⟩⟩
    | true => exact .inr ⟨_,fun j hj => h (.inr j) ⟨e,hj⟩⟩
  · rintro (⟨a,h⟩|⟨a,h⟩)
    · exact ⟨extend false a,fun i => by cases i <;> simp [choice,extend] <;> exact h _⟩
    · exact ⟨extend true a,fun i => by cases i <;> simp [choice,extend] <;> exact h _⟩

def join (l : Tree V I) (r : Tree V J) : Tree (Option V) (I ⊕ J) :=
  .ask none (l.lift Sum.inl) (r.lift Sum.inr)

theorem join_valid {l r} (hl : Refutes F l) (hr : Refutes G r) :
    Refutes (choice F G) (join l r) := by
  intro a
  cases h : a none <;> simp [join,run,h,choice]
  · exact hl _
  · exact hr _

-- Restrict both ways. P tracks the still reachable environments before
-- the first selector query. Discarding an unreachable branch can only help.
private theorem split_tree (i : I) (j : J) (t : Tree (Option V) (I ⊕ J))
    (P : (V → Bool) → Prop) (reach : ∃ a, P a)
    (ok : ∀ a, P a → ∀ b, choice F G (extend b a) (t.run (extend b a))) :
    ∃ l : Tree V I, ∃ r : Tree V J,
      l.leaves + r.leaves ≤ t.leaves ∧ max l.depth r.depth + 1 ≤ t.depth ∧
      ∀ a, P a → F a (l.run a) ∧ G a (r.run a) := by
  induction t generalizing P with
  | leaf label =>
    obtain ⟨a,ha⟩ := reach
    have both := And.intro (ok a ha false) (ok a ha true)
    cases label <;> simp [run,choice,extend] at both
  | ask v x y ix iy =>
    cases v with
    | none =>
      let f : I ⊕ J → I := Sum.elim id (fun _ => i)
      let g : I ⊕ J → J := Sum.elim (fun _ => j) id
      obtain ⟨_,_,ex⟩ := x.fix_spec false f
      obtain ⟨_,_,ey⟩ := y.fix_spec true g
      refine ⟨x.fixBit false f,y.fixBit true g,by simp only [leaves]; omega,
        by simp only [depth]; omega,?_⟩
      intro a ha
      rw [ex,ey]
      have h := ok a ha false
      have k := ok a ha true
      simp only [run,extend, Bool.false_eq_true, ite_false, ite_true] at h k
      constructor
      · cases e : x.run (extend false a) <;> rw [e] at h <;> simp_all [choice,extend,f]
      · cases e : y.run (extend true a) <;> rw [e] at k <;> simp_all [choice,extend,g]
    | some v =>
      have lo a (ha : P a ∧ a v = false) := fun b => show
          choice F G (extend b a) (x.run (extend b a)) by
        simpa [run,extend,ha.2] using ok a ha.1 b
      have hi a (ha : P a ∧ a v = true) := fun b => show
          choice F G (extend b a) (y.run (extend b a)) by
        simpa [run,extend,ha.2] using ok a ha.1 b
      simp only [leaves,depth]
      by_cases low : ∃ a, P a ∧ a v = false
      · obtain ⟨l,r,_,_,hl⟩ := ix _ low lo
        by_cases high : ∃ a, P a ∧ a v = true
        · obtain ⟨u,w,_,_,hh⟩ := iy _ high hi
          refine ⟨.ask v l u,.ask v r w,by simp only [leaves]; omega,
            by simp only [depth]; omega,?_⟩
          intro a ha
          cases e : a v
          · simpa [run,e] using hl a ⟨ha,e⟩
          · simpa [run,e] using hh a ⟨ha,e⟩
        · exact ⟨l,r,by omega,by omega,fun a ha =>
            hl a ⟨ha,Bool.eq_false_iff.mpr (fun e => high ⟨a,ha,e⟩)⟩⟩
      · have all a (ha : P a) : a v = true := by
          cases e : a v
          · exact False.elim (low ⟨a,ha,e⟩)
          · rfl
        obtain ⟨l,r,_,_,hh⟩ := iy P reach (fun a ha => hi a ⟨ha,all a ha⟩)
        exact ⟨l,r,by omega,by omega,hh⟩

def Profile (F : Rules V I) (l d : Nat) :=
  Exact (Refutes F) leaves l ∧ Exact (Refutes F) depth d

/-- Two independent minima. We never assume one tree optimizes both. -/
theorem compose {l r d e} (a : Profile F l d) (b : Profile G r e) :
    Profile (choice F G) (l + r) (max d e + 1) := by
  obtain ⟨x,hx,xl⟩ := a.1.witness
  obtain ⟨y,hy,yl⟩ := b.1.witness
  have restrict (t) (ht : Refutes (choice F G) t) :
      ∃ u v, Refutes F u ∧ Refutes G v ∧
        u.leaves + v.leaves ≤ t.leaves ∧ max u.depth v.depth + 1 ≤ t.depth := by
    obtain ⟨u,v,lu,du,ok⟩ := split_tree (F := F) (G := G)
      (x.run (fun _ => false)) (y.run (fun _ => false)) t (fun _ => True)
      ⟨fun _ => false,trivial⟩ (fun _ _ _ => ht _)
    exact ⟨u,v,fun w => (ok w trivial).1,fun w => (ok w trivial).2,lu,du⟩
  constructor
  · apply minimum ⟨join x y,join_valid hx hy,by simp [join,leaves,xl,yl]⟩
    intro t ht
    obtain ⟨u,v,hu,hv,le,_⟩ := restrict t ht
    exact Nat.le_trans (Nat.add_le_add (a.1.bound hu) (b.1.bound hv)) le
  · obtain ⟨s,hs,sd⟩ := a.2.witness
    obtain ⟨w,hw,wd⟩ := b.2.witness
    apply minimum ⟨join s w,join_valid hs hw,by simp [join,depth,sd,wd]⟩
    intro t ht
    obtain ⟨u,v,hu,hv,_,le⟩ := restrict t ht
    have := a.2.bound hu
    have := b.2.bound hv
    omega

theorem strict {l r d e} (a : Profile F l d) (b : Profile G r e) :
    ∀ t, Refutes (choice F G) t → max l r < t.leaves ∧ max d e < t.depth := by
  obtain ⟨x,_,hx⟩ := a.1.witness
  obtain ⟨y,_,hy⟩ := b.1.witness
  intro t ht
  have := x.positive
  have := y.positive
  have := (compose a b).1.bound ht
  exact ⟨by omega,(compose a b).2.bound ht⟩

-- A fresh coordinate at each successor, starting with no coordinates.
def Bits : Nat → Type
  | 0 => Empty
  | n+1 => Option (Bits n)

theorem exhaust (n) (R : Rules (Bits n) I) (no : Coverage (Models R) none) :
    ∃ t, Refutes R t ∧ t.leaves = 2^n ∧ t.depth = n := by
  induction n with
  | zero =>
    let a : Bits 0 → Bool := fun _ => false
    have fail : ∃ i, R a i := Classical.byContradiction fun h =>
      no ⟨a,fun i hi => h ⟨i,hi⟩⟩
    obtain ⟨i,h⟩ := fail
    refine ⟨.leaf i,?_,rfl,rfl⟩
    intro b
    have eq : b = a := funext fun v => Empty.elim v
    exact eq.symm ▸ h
  | succ n ih =>
    change Rules (Option (Bits n)) I at R
    change ∃ t : Tree (Option (Bits n)) I,
      Refutes R t ∧ t.leaves = 2^(n+1) ∧ t.depth = n+1
    have child (b : Bool) := ih (fun a => R (extend b a)) (by
      rintro ⟨a,h⟩; exact no ⟨extend b a,h⟩)
    obtain ⟨l,hl,ll,ld⟩ := child false
    obtain ⟨r,hr,rl,rd⟩ := child true
    refine ⟨.ask none (l.lift id) (r.lift id),?_,?_,?_⟩
    · intro a
      change Option (Bits n) → Bool at a
      have eta : extend (a none) (fun v => a (some v)) = a := by
        funext v; cases v <;> rfl
      generalize h : a none = b at eta
      cases b
      · simpa only [run,h, Bool.false_eq_true,ite_false,run_lift,id_eq] using
          (show R a (l.run (fun v => a (some v))) from eta ▸ hl (fun v => a (some v)))
      · simpa only [run,h,ite_true,run_lift,id_eq] using
          (show R a (r.run (fun v => a (some v))) from eta ▸ hr (fun v => a (some v)))
    · simp [leaves,ll,rl,Nat.pow_succ,Nat.mul_two]
    · simp [depth,ld,rd]

-- Any nonempty collection of natural costs attains a minimum.
private theorem attainable {X : Type} (p : X → Prop) (cost : X → Nat) (x) (hx : p x) :
    ∃ k, Exact p cost k := by
  generalize he : cost x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : ∃ y, p y ∧ cost y < n
    · obtain ⟨y,hy,lt⟩ := h
      exact ih _ lt y hy rfl
    · exact ⟨n,minimum ⟨x,hx,he⟩ (fun y hy => Nat.le_of_not_gt fun lt => h ⟨y,hy,lt⟩)⟩

theorem ceiling {n} (R : Rules (Bits n) I) (no : Coverage (Models R) none) :
    ∃ l d, Profile R l d ∧ l ≤ 2^n ∧ d ≤ n := by
  obtain ⟨t,ht,hl,hd⟩ := exhaust n R no
  obtain ⟨l,h⟩ := attainable _ leaves _ ht
  obtain ⟨d,g⟩ := attainable _ depth _ ht
  exact ⟨l,d,⟨h,g⟩,hl ▸ h.bound ht,hd ▸ g.bound ht⟩

def Labels : Nat → Type
  | 0 => Unit
  | n+1 => Labels n ⊕ Labels n

-- Start with one empty clause. Each choice gives both possible signs of
-- the new bit, doubling the statement as well as the optimal leaf count.
def full : (n : Nat) → Rules (Bits n) (Labels n)
  | 0 => fun _ _ => True
  | n+1 => choice (full n) (full n)

theorem maximum (n) : Profile (full n) (2^n) n := by
  induction n with
  | zero =>
    have h : Refutes (full 0) (.leaf ()) := fun _ => trivial
    exact ⟨minimum ⟨_,h,rfl⟩ (fun t _ => t.positive),
      minimum ⟨_,h,rfl⟩ (fun _ _ => Nat.zero_le _)⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    have step := compose ih ih
    rw [Nat.max_self] at step
    exact step

theorem maximal (n) : Coverage (Models (full n)) none ∧ Profile (full n) (2^n) n ∧
    ∀ (J : Type) (R : Rules (Bits n) J), Coverage (Models R) none →
      ∃ l d, Profile R l d ∧ l ≤ 2^n ∧ d ≤ n := by
  obtain ⟨_,h,_⟩ := (maximum n).1.witness
  exact ⟨sound h,maximum n,fun _ R => ceiling R⟩

theorem emptyList : ∃ a, Models (V := Bits 0) (I := Empty) (fun _ _ => True) a :=
  ⟨fun _ => false, fun i => Empty.elim i⟩

-- A pair of opposite unit clauses. Labels name the falsifying bit.
def opposite (v : V) : Rules V Bool := fun a i => a v = i

private theorem two (v : V) (x y : I) (h : Refutes F (.ask v (.leaf x) (.leaf y)))
    (avoid : ∀ i, ∃ a, ¬ F a i) : Profile F 2 1 := by
  have no (i) (ok : Refutes F (.leaf i)) : False := by
    obtain ⟨a,ha⟩ := avoid i
    exact ha (ok a)
  constructor
  · apply minimum ⟨_,h,rfl⟩
    rintro (i|⟨_,l,r⟩) ht
    · exact (no i ht).elim
    · exact Nat.add_le_add l.positive r.positive
  · apply minimum ⟨_,h,rfl⟩
    rintro (i|⟨_,l,r⟩) ht
    · exact (no i ht).elim
    · exact Nat.succ_pos _

theorem unitPair (v : V) : Profile (opposite v) 2 1 := by
  apply two v false true
  · intro a; cases e : a v <;> simp [opposite,run,e]
  · exact fun i => ⟨fun _ => !i,by simp [opposite]⟩

abbrev Label := Bool ⊕ Bool
abbrev Row := Option Bool → Bool

def guarded := choice (opposite false) (opposite true)
def together : Rules Bool Label
  | a, .inl i => a false = i
  | a, .inr j => a true = j

theorem contrast : Profile together 2 1 ∧ Profile guarded 4 2 ∧
    Profile (choice (opposite false) (opposite false)) 4 2 := by
  refine ⟨?_,compose (unitPair false) (unitPair true),compose (unitPair false) (unitPair false)⟩
  apply two false (.inl false) (.inl true)
  · intro a; cases e : a false <;> simp [together,run,e]
  · rintro (i|i) <;> exact ⟨fun _ => !i, by simp [together]⟩

-- For a deleted clause the selected bit is fixed, the other bit is free.
def repair (i : Label) (b : Bool) : Row :=
  match i with
  | .inl x => extend false (fun v => if v then b else x)
  | .inr y => extend true (fun v => if v then y else b)

def without (i : Label) (a : Row) := ∀ j, j ≠ i → ¬ guarded a j

theorem deletion (i : Label) : Certified (Ask.count (without i)) (some 2) := by
  have key (a : Row) : without i a ↔ guarded a i := by
    constructor
    · intro ok
      cases h : a none with
      | false =>
        have e : Sum.inl (a (some false)) = i := Classical.byContradiction fun ne =>
          ok _ ne ⟨h,rfl⟩
        rw [← e]; exact ⟨h,rfl⟩
      | true =>
        have e : Sum.inr (a (some true)) = i := Classical.byContradiction fun ne =>
          ok _ ne ⟨h,rfl⟩
        rw [← e]; exact ⟨h,rfl⟩
    · intro hi j ne hj
      cases i <;> cases j <;> simp_all [guarded,choice,opposite]
  refine ⟨trivial,fun k : Fin 2 => repair i (k == 1),?_,?_⟩
  · intro k l e
    have eq : (k == 1) = (l == 1) := by
      cases i
      · exact congrFun e (some true)
      · exact congrFun e (some false)
    have inj : Function.Injective (fun k : Fin 2 => k == 1) := by
      intro a b
      exact (by decide : ∀ a b : Fin 2, (a == 1) = (b == 1) → a = b) a b
    exact inj eq
  · intro a
    rw [key]
    constructor
    · intro ha
      have get (b : Bool) : ∃ k : Fin 2, (k == 1) = b := by cases b <;> decide
      cases i with
      | inl x =>
        obtain ⟨k,hk⟩ := get (a (some true))
        refine ⟨k,?_⟩
        funext v
        rcases v with _|(_|_) <;> simp_all [guarded,choice,opposite,repair,extend]
      | inr y =>
        obtain ⟨k,hk⟩ := get (a (some false))
        refine ⟨k,?_⟩
        funext v
        rcases v with _|(_|_) <;> simp_all [guarded,choice,opposite,repair,extend]
    · rintro ⟨k,rfl⟩
      cases i <;> simp [guarded,choice,opposite,repair,extend]

-- The proof of the lower bound cannot assume the first query is the selector.
def late : Tree (Option Bool) Label :=
  let arm (x : Bool) := Tree.ask none (.leaf (.inl x))
    (.ask (some true) (.leaf (.inr false)) (.leaf (.inr true)))
  .ask (some false) (arm false) (arm true)

theorem lateValid : Refutes guarded late := by
  intro a
  cases x : a (some false) <;> cases z : a none <;> cases y : a (some true) <;>
    simp [late,guarded,choice,opposite,run,x,y,z]

theorem wrongLabel : ¬ Refutes guarded (.leaf (.inl false)) :=
  fun h => Bool.false_ne_true (h (fun _ => true)).1.symm

end Cases
end Hardness
