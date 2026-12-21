import Problema.Family
import Problema.Collatz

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

-- Along one run, agreeing on the queried positions forces the same answer.
private theorem path (t : Tree V I) (a : V → Bool) : ∃ qs : List V,
    qs.length ≤ t.depth ∧ ∀ b : V → Bool, (∀ v ∈ qs, b v = a v) → t.run b = t.run a := by
  induction t with
  | leaf => exact ⟨[],Nat.le_refl _,fun _ _ => rfl⟩
  | ask v l r hl hr =>
    cases h : a v
    · obtain ⟨qs,len,ok⟩ := hl
      refine ⟨v :: qs,by simp [depth]; omega,fun b hb => ?_⟩
      simp [run,h,hb v (by simp),ok b (fun w hw => hb w (by simp [hw]))]
    · obtain ⟨qs,len,ok⟩ := hr
      refine ⟨v :: qs,by simp [depth]; omega,fun b hb => ?_⟩
      simp [run,h,hb v (by simp),ok b (fun w hw => hb w (by simp [hw]))]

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

namespace Words

variable {n : Nat}

-- The label of a failed clause is exactly the hidden word.
def bits : (d : Nat) → Labels d → Bits d → Bool
  | 0, _ => fun _ => false
  | d+1, .inl i => extend false (bits d i)
  | d+1, .inr i => extend true (bits d i)

theorem full_iff (a : Bits n → Bool) (i : Labels n) : full n a i ↔ a = bits n i := by
  induction n with
  | zero => exact ⟨fun _ => funext fun v => Empty.elim v, fun _ => trivial⟩
  | succ n ih =>
    change Option (Bits n) → Bool at a
    change Labels n ⊕ Labels n at i
    cases i <;> simp only [full,choice,ih,bits] <;>
      exact ⟨fun ⟨h,t⟩ => funext fun v => by cases v; exact h; exact congrFun t _,
        fun h => ⟨congrFun h none,funext fun v => congrFun h (some v)⟩⟩

theorem distinct (d : Nat) : Function.Injective (bits d) := by
  induction d with
  | zero => exact fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  | succ d ih =>
    intro i j h
    change Labels d ⊕ Labels d at i j
    have head := congrFun h none
    have tail := congrArg (fun a : Option (Bits d) → Bool => fun v => a (some v)) h
    cases i <;> cases j <;> simp [bits,extend] at head tail <;> rw [ih tail]

def accepts (keep : Labels n → Prop) (a : Bits n → Bool) :=
  ∀ i, keep i → ¬ full n a i

theorem observes (keep : Labels n → Prop) (i : Labels n) :
    accepts keep (bits n i) ↔ ¬ keep i :=
  ⟨fun h hi => h i hi ((full_iff _ _).mpr rfl),
   fun hi _ hj bad => hi ((distinct n ((full_iff _ _).mp bad)).symm ▸ hj)⟩

theorem oneDeletion (i : Labels n) :
    Certified (Ask.optimize (fun ds : List (Labels n) => ∃ a, accepts (· ∉ ds) a)
      (fun ds => ds.length)) [i] := by
  have best : (∃ a, accepts (· ∉ [i]) a) ∧ ∀ ds : List (Labels n),
      (∃ a, accepts (· ∉ ds) a) → (1 : Int) ≤ ds.length := by
    refine ⟨⟨_,(observes _ i).mpr (by simp)⟩,?_⟩
    rintro (_|⟨j,js⟩) ⟨a,h⟩
    · exact ((maximal n).1 ⟨a,fun k => h k (by simp)⟩).elim
    · simp; omega
  exact ⟨⟨_,best⟩,best⟩

def identifies (tests : List (Bits n → Bool)) :=
  ∀ keep : Labels n → Prop, (∃ i, ¬ keep i) → ∃ a ∈ tests, accepts keep a

-- Removing a single ban admits only its own word.
theorem test_iff (tests : List (Bits n → Bool)) :
    identifies tests ↔ ∀ i, bits n i ∈ tests := by
  constructor
  · intro h i
    obtain ⟨a,ma,ok⟩ := h (· ≠ i) ⟨i,by simp⟩
    have bad : full n a i := Classical.byContradiction fun no =>
      (maximal n).1 ⟨a,fun j => by by_cases e : j = i; exact e.symm ▸ no; exact ok j e⟩
    exact (full_iff _ _).mp bad ▸ ma
  · rintro all keep ⟨i,hi⟩
    exact ⟨_,all i,(observes keep i).mpr hi⟩

private theorem labels (d : Nat) : ∃ xs : List (Labels d),
    xs.Nodup ∧ xs.length = 2^d ∧ ∀ i, i ∈ xs := by
  induction d with
  | zero => rw [Labels]; exact ⟨[()],by simp⟩
  | succ d ih =>
    obtain ⟨xs,nd,len,mem⟩ := ih
    rw [Labels]
    refine ⟨xs.map Sum.inl ++ xs.map Sum.inr,?_,by simp [len,Nat.pow_succ,Nat.mul_two],?_⟩
    · rw [List.nodup_append]
      simpa [List.Nodup,List.pairwise_map] using nd
    · rintro (_|_) <;> simp [mem]

theorem whole (d : Nat) : Exact (identifies (n := d)) List.length (2^d) := by
  obtain ⟨xs,nd,len,mem⟩ := labels d
  have uniq : (xs.map (bits d)).Nodup :=
    List.pairwise_map.mpr (nd.imp fun h e => h (distinct d e))
  apply minimum ⟨xs.map (bits d),(test_iff _).mpr fun i => List.mem_map_of_mem (mem i),
    by simp [len]⟩
  intro ts h
  have sub : xs.map (bits d) ⊆ ts := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (test_iff ts).mp h i
  simpa [len] using uniq.length_le_of_subset sub

namespace Discovery

-- A true entry means the corresponding ban was lifted. A verifier
-- must handle every input, including a table with all bans in place.
theorem verify (i : Labels n) :
    Exact (fun t : Tree (Labels n) Bool => ∀ a,
      t.run a = true ↔ accepts (fun j => a j = false) (bits n i)) depth 1 := by
  simp only [observes,Bool.not_eq_false]
  refine minimum ⟨.ask i (.leaf false) (.leaf true),fun a => by simp [run],rfl⟩ ?_
  rintro (b|v) ok
  · have yes := (ok (fun _ => true)).mpr rfl
    exact (Bool.false_ne_true ((ok (fun _ => false)).mp yes)).elim
  · simp [depth]

-- Count only the questions on the actual run. A final guess is free.
def readsUsed (a : V → Bool) : Tree V I → Nat
  | .leaf _ => 0
  | .ask v l r => (if a v then readsUsed a r else readsUsed a l) + 1

def Finds (q : Nat) (t : Tree V V) (a : V → Bool) :=
  readsUsed a t ≤ q ∧ a (t.run a) = true

theorem finds_iff (q) (t : Tree (Labels n) (Labels n)) (a) :
    Finds q t a ↔ readsUsed a t ≤ q ∧
      Certified (Ask.one (accepts (fun j => a j = false))) (bits n (t.run a)) := by
  have ok := observes (fun j => a j = false) (t.run a)
  simp only [Bool.not_eq_false] at ok
  exact ⟨fun h => ⟨h.1,⟨_,ok.mpr h.2⟩,ok.mpr h.2⟩,fun h => ⟨h.1,ok.mp h.2.validity⟩⟩

-- Until the first yes, all successful runs use the same path. Count its
-- first q questions and, if reached in time, its final answer.
private theorem trace (t : Tree V V) (q : Nat) :
    ∃ xs : List V, xs.length ≤ q+1 ∧ ∀ a, Finds q t a → ∃ i ∈ xs, a i = true := by
  induction t generalizing q with
  | leaf i => exact ⟨[i],by simp,fun _ h => ⟨i,by simp,h.2⟩⟩
  | ask v l r ih =>
    cases q with
    | zero => exact ⟨[],by simp [Finds,readsUsed]⟩
    | succ q =>
      obtain ⟨xs,len,hit⟩ := ih q
      refine ⟨v :: xs,by simpa using len,fun a h => ?_⟩
      cases e : a v
      · obtain ⟨i,m,hi⟩ := hit a (by simpa [Finds,readsUsed,run,e] using h)
        exact ⟨i,List.mem_cons_of_mem _ m,hi⟩
      · exact ⟨v,by simp,e⟩

private theorem traces (ts : List (Tree V V)) (q : Nat) :
    ∃ xs : List V, xs.length ≤ ts.length * (q+1) ∧
      ∀ a, (∃ t ∈ ts, Finds q t a) → ∃ i ∈ xs, a i = true := by
  induction ts with
  | nil => exact ⟨[],by simp⟩
  | cons t ts ih =>
    obtain ⟨xs,len,hit⟩ := trace t q
    obtain ⟨ys,size,rest⟩ := ih
    refine ⟨xs ++ ys,?_,?_⟩
    · simp only [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    rintro a ⟨u,m,h⟩
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨i,mi,hi⟩ := hit a h
      exact ⟨i,List.mem_append_left _ mi,hi⟩
    · obtain ⟨i,mi,hi⟩ := rest a ⟨u,m,h⟩
      exact ⟨i,List.mem_append_right _ mi,hi⟩

-- One and the same solvable input defeats every tree in the given list.
theorem missed (ts : List (Tree (Labels n) (Labels n))) (q : Nat)
    (small : ts.length * (q+1) < 2^n) :
    ∃ a : Labels n → Bool, (∃ i, ∀ j, a j = true ↔ j = i) ∧ ∀ t ∈ ts, ¬ Finds q t a := by
  classical
  obtain ⟨xs,len,hit⟩ := traces ts q
  obtain ⟨all,nd,size,_⟩ := labels n
  have missing : ∃ i, i ∉ xs := by
    apply Classical.byContradiction
    intro no
    have sub : all ⊆ xs := fun i _ => Classical.byContradiction fun m => no ⟨i,m⟩
    have := nd.length_le_of_subset sub
    omega
  obtain ⟨i,mi⟩ := missing
  refine ⟨fun j => decide (j = i),⟨i,by simp⟩,fun t m h => ?_⟩
  obtain ⟨j,mj,e⟩ := hit _ ⟨t,m,h⟩
  exact mi ((of_decide_eq_true e) ▸ mj)

-- Try a block of at most q words and reserve i as the final guess.
private theorem block (i : V) (xs : List V) :
    ∃ t : Tree V V, ∀ a, (∃ j ∈ i :: xs, a j = true) → Finds xs.length t a := by
  induction xs with
  | nil => exact ⟨.leaf i,by simp [Finds,run,readsUsed]⟩
  | cons v xs ih =>
    obtain ⟨t,ok⟩ := ih
    refine ⟨.ask v t (.leaf v),fun a h => ?_⟩
    cases e : a v
    · have h' : ∃ j ∈ i :: xs, a j = true := by
        simpa [or_and_right,exists_or,e] using h
      simpa [Finds,readsUsed,run,e] using ok a h'
    · simp [Finds,readsUsed,run,e]

private theorem blocks (q k : Nat) (xs : List V) (len : xs.length ≤ k * (q+1)) :
    ∃ ts : List (Tree V V), ts.length ≤ k ∧
      ∀ a, (∃ j ∈ xs, a j = true) → ∃ t ∈ ts, Finds q t a := by
  induction k generalizing xs with
  | zero => simp at len; subst xs; exact ⟨[],by simp⟩
  | succ k ih =>
    cases xs with
    | nil => exact ⟨[],by simp⟩
    | cons i xs =>
      obtain ⟨t,ok⟩ := block i (xs.take q)
      obtain ⟨ts,size,rest⟩ := ih (xs.drop q) (by
        simp only [List.length_cons,Nat.succ_mul] at len
        rw [List.length_drop]; omega)
      refine ⟨t :: ts,by simpa using size,?_⟩
      rintro a ⟨j,m,hj⟩
      rw [← List.take_append_drop q xs,← List.cons_append,List.mem_append] at m
      rcases m with left|right
      · obtain ⟨le,yes⟩ := ok a ⟨j,left,hj⟩
        exact ⟨t,by simp,Nat.le_trans le (by simp [Nat.min_le_left]),yes⟩
      · obtain ⟨u,mu,h⟩ := rest a ⟨j,right,hj⟩
        exact ⟨u,List.mem_cons_of_mem _ mu,h⟩

-- The list is fixed before the input. A hint may select one of its k trees.
def possible (d k q : Nat) :=
  ∃ ts : List (Tree (Labels d) (Labels d)), ts.length ≤ k ∧
    ∀ a, (∃ i, a i = true) → ∃ t ∈ ts, Finds q t a

theorem possible_iff (d k q : Nat) : possible d k q ↔ 2^d ≤ k * (q+1) := by
  constructor
  · rintro ⟨ts,len,ok⟩
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨a,⟨i,only⟩,bad⟩ := missed ts q (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ len) lt)
    obtain ⟨t,m,h⟩ := ok a ⟨i,(only i).mpr rfl⟩
    exact bad t m h
  · intro le
    obtain ⟨xs,_,len,mem⟩ := labels d
    obtain ⟨ts,size,ok⟩ := blocks q k xs (len ▸ le)
    exact ⟨ts,size,fun a ⟨i,hi⟩ => ok a ⟨i,mem i,hi⟩⟩

-- b bits of advice can name one of at most 2^b trees for a word of width b+r.
theorem hints (b r : Nat) : Exact (possible (b+r) (2^b)) id (2^r-1) := by
  have pos := Nat.two_pow_pos r
  have fit (q) : possible (b+r) (2^b) q ↔ 2^r ≤ q+1 := by
    rw [possible_iff,Nat.pow_add,Nat.mul_le_mul_left_iff (Nat.two_pow_pos b)]
  apply minimum ⟨_,(fit (2^r-1)).mpr (by omega),rfl⟩
  intro q h
  have := (fit q).mp h
  exact Nat.sub_le_iff_le_add.mpr this

end Discovery

private theorem positions (d : Nat) : ∃ vs : List (Bits d), vs.Nodup ∧ vs.length = d := by
  induction d with
  | zero => exact ⟨[],by simp⟩
  | succ d ih =>
    obtain ⟨vs,nd,len⟩ := ih
    rw [Bits]
    refine ⟨none :: vs.map some,?_,by simp [len]⟩
    rw [List.nodup_cons]
    simpa [List.Nodup,List.pairwise_map] using nd

def checks (a : V → Bool) (t : Tree V Bool) := ∀ b, t.run b = true ↔ b = a

-- On the matching input, flipping any unread bit would change the correct answer.
theorem reads (a : Bits n → Bool) : Exact (checks a) depth n := by
  obtain ⟨t,ok,_,d⟩ := exhaust n (fun b z => z = true ↔ b = a) (by
    rintro ⟨b,h⟩
    by_cases e : b = a
    · exact h true (by simp [e])
    · exact h false (by simp [e]))
  apply minimum ⟨t,ok,d⟩
  intro u hu
  obtain ⟨qs,len,agree⟩ := path u a
  obtain ⟨vs,nd,sz⟩ := positions n
  have sub : vs ⊆ qs := by
    classical
    intro v _
    apply Classical.byContradiction
    intro miss
    let b := fun w => if w = v then !(a w) else a w
    have e : u.run b = u.run a := agree b fun w hw =>
      ite_eq_right (show w ≠ v from fun h => miss (h ▸ hw))
    have same := (hu b).mp (e.trans ((hu a).mpr rfl))
    have := congrFun same v
    simp [b] at this
  have bound := nd.length_le_of_subset sub
  rw [sz] at bound
  exact Nat.le_trans bound len

-- Count signed literal occurrences in AND/OR trees with two input bits.
inductive Formula where
  | lit (input sign : Bool)
  | both (l r : Formula)
  | either (l r : Formula)

namespace Formula

def holds (a : Bool → Bool) : Formula → Prop
  | lit i s => a i = s
  | both l r => l.holds a ∧ r.holds a
  | either l r => l.holds a ∨ r.holds a

def literals : Formula → List (Bool × Bool)
  | lit i s => [(i,s)]
  | both l r | either l r => l.literals ++ r.literals

private theorem preserve (f : Formula) (a b : Bool → Bool)
    (h : ∀ i s, (i,s) ∈ f.literals → a i = s → b i = s) : f.holds a → f.holds b := by
  induction f with
  | lit i s => exact h i s (by simp [literals])
  | both l r hl hr | either l r hl hr =>
    have left := hl fun i s m => h i s (List.mem_append_left _ m)
    have right := hr fun i s m => h i s (List.mem_append_right _ m)
    first | exact And.imp left right | exact Or.imp left right

def equality (f : Formula) := ∀ a, f.holds a ↔ a false = a true

theorem four : Exact equality (fun f => f.literals.length) 4 := by
  let pair := fun s => both (lit false s) (lit true s)
  apply minimum ⟨either (pair false) (pair true),?_,rfl⟩
  · intro f hf
    -- If (i,s) is missing, flipping input i on (s,s) preserves truth.
    have need (i s : Bool) : (i,s) ∈ f.literals := by
      apply Classical.byContradiction
      intro miss
      let b := fun j => if j = i then !s else s
      have hb : f.holds b := f.preserve (fun _ => s) b (by
        rintro j _ m rfl
        exact ite_eq_right (show j ≠ i from fun e => miss (e ▸ m))) ((hf _).mpr rfl)
      have := (hf _).mp hb
      cases i <;> simp [b] at this
    exact (by decide : [(false,false),(false,true),(true,false),(true,true)].Nodup
      ).length_le_of_subset (fun (i,s) _ => need i s)
  · intro a
    cases x : a false <;> cases y : a true <;> simp [holds,pair,x,y]

end Formula

-- Three entries specify a symmetric Boolean comparison. The fourth selects
-- the requested output. The width and the conjunction over positions are fixed.
inductive Probe where
  | same (b : Bool)
  | mixed
  | count
  deriving DecidableEq

open Probe
abbrev Reading := Probe → Bool

def intended : Reading
  | same _ => true
  | _ => false

def rule (d : Nat) (r : Reading) : Rules (Bits d) (Labels d) :=
  fun a i => ∀ v, r (if a v = bits d i v then same (a v) else mixed) = true

def request (d : Nat) (r : Reading) : (A : Type) × Problem A :=
  if r count then ⟨_,Ask.count (Models (rule d r))⟩ else ⟨_,Ask.one (Models (rule d r))⟩

def counting : Reading
  | count => true
  | q => intended q

theorem meaning (d : Nat) : rule d intended = full d ∧
    request d intended = ⟨_,Ask.one (Models (full d))⟩ ∧
    request d counting = ⟨_,Ask.count (Models (full d))⟩ := by
  have eq (r : Reading) (sameBits : ∀ b, r (same b) = true) (diff : r mixed = false) :
      rule d r = full d := by
    funext a i
    apply propext
    rw [full_iff,funext_iff]
    apply forall_congr'
    intro v
    split <;> simp [sameBits,diff] <;> assumption
  have target := eq intended (fun _ => rfl) rfl
  have alternative := eq counting (fun _ => rfl) rfl
  exact ⟨target,by simp [request,intended,target],by simp [request,counting,alternative]⟩

def forces {R Q : Type} (target : R) (reply : R → Q → Prop) (qs : List Q) :=
  ∀ r, (∀ q ∈ qs, reply r q ↔ reply target q) → r = target

def localAnswer (r : Reading) (q : Probe) := r q = true

theorem probes_iff (qs : List Probe) : forces intended localAnswer qs ↔ ∀ q, q ∈ qs := by
  constructor
  · intro h q
    apply Classical.byContradiction
    intro miss
    let r := fun p => if p = q then !(intended q) else intended p
    have e := h r (fun p hp => by
      have ne : p ≠ q := by rintro rfl; contradiction
      simp [localAnswer,r,ne])
    have := congrFun e q
    simp [r] at this
  · exact fun all r h => funext fun q => Bool.eq_iff_iff.mpr (h q (all q))

theorem localTests : Exact (forces intended localAnswer) List.length 4 := by
  let qs := [same false,same true,mixed,count]
  have ok : ∀ q, q ∈ qs := by rintro (_|_|_) <;> simp [qs]
  exact minimum ⟨qs,(probes_iff _).mpr ok,rfl⟩ fun ts h =>
    (by decide : qs.Nodup).length_le_of_subset fun q _ => (probes_iff _).mp h q

-- Even all whole rows cannot distinguish equality from a comparison
-- accepting every pair. In both readings every candidate is banned.
theorem blind (d : Nat) : Coverage (forces intended (fun r => Models (rule d r))) none := by
  rintro ⟨qs,h⟩
  have e := h (fun q => q != count) (by
    intro a _
    simp only [(meaning d).1]
    constructor
    · intro ok
      obtain ⟨t,ht,_⟩ := (maximum d).1.witness
      exact (ok (t.run a) (by intro v; split <;> rfl)).elim
    · exact fun ok => ((maximal d).1 ⟨a,ok⟩).elim)
  exact Bool.false_ne_true (congrFun e mixed).symm

private theorem budget {A : Type} {p : A → Prop} {c : A → Nat} {k : Nat}
    (h : Exact p c k) (limit : Nat) : (∃ x, p x ∧ c x ≤ limit) ↔ k ≤ limit := by
  obtain ⟨x,hx,e⟩ := h.witness
  exact ⟨fun ⟨_,ok,le⟩ => Nat.le_trans (h.bound ok) le,fun le => ⟨x,hx,e.symm ▸ le⟩⟩

-- Maximize the proved minimum leaf count. Only the interpretation test changes.
def eligible (rows : Bool) (d : Nat) :=
  1 ≤ d ∧ d ≤ 12 ∧ (∀ a : Bits d → Bool, ∃ t, checks a t ∧ t.depth ≤ 8) ∧
    if rows then ∃ ts, identifies (n := d) ts ∧ ts.length ≤ 4
    else ∃ qs, forces intended localAnswer qs ∧ qs.length ≤ 4

def selectWidth (rows : Bool) :=
  Ask.optimize (eligible rows) (fun d => -((2^d : Nat) : Int))

theorem selections : Certified (selectWidth false) 8 ∧ Certified (selectWidth true) 2 := by
  have limits (r : Bool) (d : Nat) :
      eligible r d ↔ 1 ≤ d ∧ d ≤ (if r then 2 else 8) := by
    have cutoff : 2^d ≤ 4 ↔ d ≤ 2 := Nat.pow_le_pow_iff_right (n := d) (m := 2) (by decide : 1 < 2)
    cases r <;> simp [eligible,budget (reads _),budget (whole d),budget localTests,cutoff] <;> omega
  suffices ∀ r, Certified (selectWidth r) (if r then 2 else 8) from
    ⟨this false,this true⟩
  intro r
  let k := if r then 2 else 8
  have ok : eligible r k := (limits r k).mpr ⟨by cases r <;> decide, Nat.le_refl _⟩
  have best : ∀ j, eligible r j → -((2^k : Nat) : Int) ≤ -((2^j : Nat) : Int) :=
    fun j h => Int.neg_le_neg (Int.ofNat_le.mpr
      (Nat.pow_le_pow_right (by decide : 0 < 2) ((limits r j).mp h).2))
  exact ⟨⟨k,ok,best⟩,ok,best⟩

end Words

namespace Verification

-- A message selects a tree from a fixed menu. All messages must be safe,
-- including on false claims. Charge the worst depth, including rejections.
def Verifies (p : (V → Bool) → Prop) (menu : Tree V Bool → Prop) (q : Nat) :=
  (∀ t, menu t → t.depth ≤ q) ∧ ∀ a, p a ↔ ∃ t, menu t ∧ t.run a = true

def Checkable (p : (V → Bool) → Prop) (q : Nat) := ∃ menu, Verifies p menu q

def Forces (p : (V → Bool) → Prop) (a : V → Bool) (xs : List V) :=
  ∀ b : V → Bool, (∀ i ∈ xs, b i = a i) → p b

private theorem matchBits (a : V → Bool) (xs : List V) :
    ∃ t : Tree V Bool, t.depth = xs.length ∧
      ∀ b, t.run b = true ↔ ∀ i ∈ xs, b i = a i := by
  induction xs with
  | nil => exact ⟨.leaf true,by simp [depth,run]⟩
  | cons i xs ih =>
    obtain ⟨t,d,h⟩ := ih
    cases e : a i
    · refine ⟨.ask i t (.leaf false),by simp [depth,d],fun b => ?_⟩
      cases w : b i <;> simp [run,w,e,h]
    · refine ⟨.ask i (.leaf false) t,by simp [depth,d],fun b => ?_⟩
      cases w : b i <;> simp [run,w,e,h]

-- With unrestricted evidence the exact cost is certificate complexity.
-- One accepting path forces the claim. Conversely admit all sound pattern tests.
theorem checkable_iff (p : (V → Bool) → Prop) (q : Nat) :
    Checkable p q ↔ ∀ a, p a → ∃ xs, xs.length ≤ q ∧ Forces p a xs := by
  constructor
  · rintro ⟨menu,bound,ok⟩ a ha
    obtain ⟨t,m,h⟩ := (ok a).mp ha
    obtain ⟨xs,d,agree⟩ := path t a
    exact ⟨xs,Nat.le_trans d (bound t m),fun b hb => (ok b).mpr ⟨t,m,(agree b hb).trans h⟩⟩
  · intro cover
    refine ⟨fun t => t.depth ≤ q ∧ ∀ b, t.run b = true → p b,fun _ h => h.1,fun a => ?_⟩
    constructor
    · intro ha
      obtain ⟨xs,d,h⟩ := cover a ha
      obtain ⟨t,len,ok⟩ := matchBits a xs
      exact ⟨t,⟨len ▸ d,fun b hb => h b ((ok b).mp hb)⟩,(ok a).mpr fun _ _ => rfl⟩
    · rintro ⟨_,m,h⟩
      exact m.2 a h

-- With at most k distinct messages, use a list as the menu.
def Bounded (p : (V → Bool) → Prop) (k q : Nat) :=
  ∃ ts : List (Tree V Bool), ts.length ≤ k ∧ Verifies p (· ∈ ts) q

-- Follow all rejection paths on the same input.
private theorem paths (a : V → Bool) (ts : List (Tree V Bool)) (q : Nat)
    (bound : ∀ t ∈ ts, t.depth ≤ q) :
    ∃ xs : List V, xs.length ≤ ts.length * q ∧ ∀ t ∈ ts, ∀ b : V → Bool,
      (∀ i ∈ xs, b i = a i) → t.run b = t.run a := by
  induction ts with
  | nil => exact ⟨[],by simp⟩
  | cons t ts ih =>
    rw [List.forall_mem_cons] at bound
    obtain ⟨xs,d,h⟩ := path t a
    obtain ⟨ys,e,g⟩ := ih bound.2
    refine ⟨xs ++ ys,?_,fun u m b hb => ?_⟩
    · simp only [List.length_append,List.length_cons,Nat.succ_mul]
      have := bound.1
      omega
    · rcases List.mem_cons.mp m with rfl|m
      · exact h b fun i hi => hb i (List.mem_append_left _ hi)
      · exact g u m b fun i hi => hb i (List.mem_append_right _ hi)

-- A failed proof does not refute p. The paths of all k failures do.
theorem Bounded.refute {p : (V → Bool) → Prop} {k q : Nat} (h : Bounded p k q) :
    Checkable (fun a => ¬ p a) (k * q) := by
  obtain ⟨ts,size,bd,ok⟩ := h
  apply (checkable_iff ..).mpr
  intro a ha
  obtain ⟨xs,d,agree⟩ := paths a ts q bd
  refine ⟨xs,Nat.le_trans d (Nat.mul_le_mul_right q size),fun b hb yes => ?_⟩
  obtain ⟨t,m,w⟩ := (ok b).mp yes
  exact ha ((ok a).mpr ⟨t,m,(agree t m b hb).symm.trans w⟩)

private theorem scan (xs : List V) :
    ∃ t : Tree V Bool, t.depth ≤ xs.length ∧ ∀ a, t.run a = true ↔ ∃ i ∈ xs, a i = true := by
  induction xs with
  | nil => exact ⟨.leaf false,by simp [run,depth]⟩
  | cons i xs ih =>
    obtain ⟨t,d,h⟩ := ih
    refine ⟨.ask i t (.leaf true),by simp [depth,d],fun a => ?_⟩
    cases e : a i <;> simp [run,e,h,or_and_right,exists_or]

private theorem groups (k q : Nat) (xs : List V) (size : xs.length ≤ k * q) :
    Bounded (fun a => ∃ i ∈ xs, a i = true) k q := by
  induction k generalizing xs with
  | zero => simp at size; subst xs; exact ⟨[],by simp [Verifies]⟩
  | succ k ih =>
    obtain ⟨t,d,ok⟩ := scan (xs.take q)
    obtain ⟨ts,len,bd,rest⟩ := ih (xs.drop q) (by
      rw [Nat.succ_mul] at size
      rw [List.length_drop]; omega)
    refine ⟨t :: ts,by simpa using len,?_,fun a => ?_⟩
    · rw [List.length_take] at d
      exact List.forall_mem_cons.mpr ⟨Nat.le_trans d (Nat.min_le_left ..),bd⟩
    · simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,ok,← rest]
      conv => lhs; rw [← List.take_append_drop q xs]
      simp only [List.mem_append,or_and_right,exists_or]

-- Tie the table to the original question, including an empty feasible set.
theorem allowed {d : Nat} (a : Labels d → Bool) :
    (Ask.one (Words.accepts (fun i => a i = false))).coherent ↔ ∃ i, a i = true := by
  constructor
  · rintro ⟨x,h⟩
    apply Classical.byContradiction
    intro no
    exact (maximal d).1 ⟨x,fun i => h i (by simp at no; exact no i)⟩
  · rintro ⟨i,hi⟩
    exact ⟨Words.bits d i,(Words.observes _ i).mpr (by simp [hi])⟩

-- Even unrestricted evidence of absence must rule out every singleton.
theorem noWord (d : Nat) :
    Exact (Checkable (fun a : Labels d → Bool => ¬ ∃ i, a i = true)) id (2^d) := by
  obtain ⟨all,nd,len,mem⟩ := Words.labels d
  refine minimum ⟨_,(checkable_iff ..).mpr ?_,rfl⟩ ?_
  · intro a ha
    exact ⟨all,Nat.le_of_eq len,fun b hb ⟨i,h⟩ => ha ⟨i,(hb i (mem i)).symm.trans h⟩⟩
  · intro q h
    obtain ⟨xs,size,ok⟩ := (checkable_iff ..).mp h (fun _ => false) (by simp)
    have sub : all ⊆ xs := by
      classical
      intro i _
      apply Classical.byContradiction
      intro miss
      exact ok (fun j => decide (j = i))
        (fun j hj => by simp [show j ≠ i from fun eq => miss (eq ▸ hj)]) ⟨i,by simp⟩
    rw [← len]
    exact Nat.le_trans (nd.length_le_of_subset sub) size

theorem someWord (d k q : Nat) :
    Bounded (fun a : Labels d → Bool => ∃ i, a i = true) k q ↔ 2^d ≤ k * q := by
  refine ⟨fun h => (noWord d).bound h.refute,fun enough => ?_⟩
  obtain ⟨all,_,len,mem⟩ := Words.labels d
  simpa [mem] using groups k q all (len ▸ enough)

-- Each occurrence has its own switch. A gate returns c if either child
-- returns c (true for OR, false for AND).
inductive ReadOnce : Type → Type 1 where
  | input : ReadOnce Unit
  | gate {L R : Type} (c : Bool) (x : ReadOnce L) (y : ReadOnce R) : ReadOnce (L ⊕ R)

namespace ReadOnce

def eval : {I : Type} → ReadOnce I → (I → Bool) → Bool
  | _, .input, a => a ()
  | _, .gate c x y, a => if x.eval (a ∘ Sum.inl) = c then c else y.eval (a ∘ Sum.inr)

def cost : {I : Type} → ReadOnce I → Bool → Nat
  | _, .input, _ => 1
  | _, .gate c x y, b =>
    if c = b then max (x.cost b) (y.cost b) else x.cost b + y.cost b

private theorem gate_iff (c b : Bool) (x : ReadOnce I) (y : ReadOnce J) (a : I ⊕ J → Bool) :
    (gate c x y).eval a = b ↔
      if c = b then x.eval (a ∘ Sum.inl) = b ∨ y.eval (a ∘ Sum.inr) = b
      else x.eval (a ∘ Sum.inl) = b ∧ y.eval (a ∘ Sum.inr) = b := by
  rw [eval]
  cases c <;> cases b <;> cases x.eval (a ∘ Sum.inl) <;> simp

private theorem showBits (f : ReadOnce V) (b : Bool) (a : V → Bool) (h : f.eval a = b) :
    ∃ xs : List V, xs.length ≤ f.cost b ∧ Forces (fun v => f.eval v = b) a xs := by
  induction f with
  | input => exact ⟨[()],Nat.le_refl _,fun v hv => (hv () (by simp)).trans h⟩
  | gate c x y left right =>
    rw [gate_iff] at h
    rw [cost]
    split at h
    · rename_i e
      rw [ite_eq_left e]
      rcases h with l|r
      · obtain ⟨xs,d,ok⟩ := left _ l
        refine ⟨xs.map Sum.inl,by simp; omega,fun v hv => (gate_iff ..).mpr ?_⟩
        rw [ite_eq_left e]
        exact .inl (ok _ fun i m => hv _ (List.mem_map_of_mem m))
      · obtain ⟨ys,d,ok⟩ := right _ r
        refine ⟨ys.map Sum.inr,by simp; omega,fun v hv => (gate_iff ..).mpr ?_⟩
        rw [ite_eq_left e]
        exact .inr (ok _ fun i m => hv _ (List.mem_map_of_mem m))
    · rename_i e
      obtain ⟨xs,d,s⟩ := left _ h.1
      obtain ⟨ys,j,t⟩ := right _ h.2
      refine ⟨xs.map Sum.inl ++ ys.map Sum.inr,by simp [e]; omega,fun v hv => (gate_iff ..).mpr ?_⟩
      rw [ite_eq_right e]
      exact ⟨s _ fun i m => hv _ (List.mem_append_left _ (List.mem_map_of_mem m)),
        t _ fun i m => hv _ (List.mem_append_right _ (List.mem_map_of_mem m))⟩

private theorem splitBits (xs : List (I ⊕ J)) :
    (xs.filterMap Sum.getLeft?).length + (xs.filterMap Sum.getRight?).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons v xs ih => cases v <;> simp [List.filterMap_cons,Sum.getLeft?,Sum.getRight?] <;> omega

-- On a worst input, either isolate a more expensive child with a neutral
-- sibling, or force the checker to settle both independent children.
private theorem worstInput (f : ReadOnce V) (b : Bool) :
    ∃ a : V → Bool, f.eval a = b ∧
      ∀ xs, Forces (fun v => f.eval v = b) a xs → f.cost b ≤ xs.length := by
  induction f generalizing b with
  | input =>
    refine ⟨fun _ => b,rfl,fun xs h => ?_⟩
    cases xs with
    | nil => have := h (fun _ => !b) (by simp); simp [eval] at this
    | cons => simp [cost]
  | @gate L R c x y left right =>
    obtain ⟨a,ha,hl⟩ := left b
    obtain ⟨d,hd,hr⟩ := right b
    have parts (u : L → Bool) (v : R → Bool) (xs : List (L ⊕ R))
        (h : Forces (fun w => (gate c x y).eval w = b) (Sum.elim u v) xs) :
        ((c = b → y.eval v ≠ b) → Forces (fun w => x.eval w = b) u (xs.filterMap Sum.getLeft?)) ∧
        ((c = b → x.eval u ≠ b) → Forces (fun w => y.eval w = b) v (xs.filterMap Sum.getRight?)) := by
      constructor
      · intro diff w hw
        have e := (gate_iff ..).mp (h (Sum.elim w v) (by
          rintro (i|j) m
          · exact hw _ (List.mem_filterMap.mpr ⟨_,m,rfl⟩)
          · rfl))
        split at e
        · exact e.resolve_right (diff (by assumption))
        · exact e.1
      · intro diff w hw
        have e := (gate_iff ..).mp (h (Sum.elim u w) (by
          rintro (i|j) m
          · rfl
          · exact hw _ (List.mem_filterMap.mpr ⟨_,m,rfl⟩)))
        split at e
        · exact e.resolve_left (diff (by assumption))
        · exact e.2
    by_cases same : c = b
    · by_cases big : y.cost b ≤ x.cost b
      · obtain ⟨v,hv,_⟩ := right (!b)
        refine ⟨Sum.elim a v,(gate_iff ..).mpr (by rw [ite_eq_left same]; exact .inl ha),fun xs h => ?_⟩
        have lower := hl _ ((parts a v xs h).1 (fun _ => by simp [hv]))
        have := splitBits xs
        rw [cost,ite_eq_left same]; omega
      · obtain ⟨u,hu,_⟩ := left (!b)
        refine ⟨Sum.elim u d,(gate_iff ..).mpr (by rw [ite_eq_left same]; exact .inr hd),fun xs h => ?_⟩
        have lower := hr _ ((parts u d xs h).2 (fun _ => by simp [hu]))
        have := splitBits xs
        rw [cost,ite_eq_left same]; omega
    · refine ⟨Sum.elim a d,(gate_iff ..).mpr (by rw [ite_eq_right same]; exact ⟨ha,hd⟩),fun xs h => ?_⟩
      obtain ⟨l,r⟩ := parts a d xs h
      rw [cost,ite_eq_right same,← splitBits xs]
      exact Nat.add_le_add (hl _ (l (fun e => (same e).elim)))
        (hr _ (r (fun e => (same e).elim)))

theorem optimal (f : ReadOnce V) (b : Bool) :
    Exact (Checkable (fun a => f.eval a = b)) id (f.cost b) := by
  refine minimum ⟨_,(checkable_iff ..).mpr (showBits f b),rfl⟩ ?_
  intro q h
  obtain ⟨a,ha,lb⟩ := worstInput f b
  obtain ⟨xs,d,ok⟩ := (checkable_iff ..).mp h a ha
  exact Nat.le_trans (lb xs ok) d

-- Substitute six independent copies at each level.
-- true selects A, false selects B. Every gate joins disjoint inputs.
def switches (a : Bool) : Nat → Σ I, ReadOnce I
  | 0 => ⟨Unit,input⟩
  | n+1 =>
    let x := (switches a n).2
    if a then ⟨_,gate false x (gate true x (gate true x (gate true x (gate true x x))))⟩
    else ⟨_,gate true (gate false x x) (gate false (gate true x x) (gate true x x))⟩

theorem separation (a b : Bool) (n : Nat) :
    Exact (Checkable (fun v => (switches a n).2.eval v = b)) id
      ((if b then 2 else if a then 5 else 3)^n) := by
  suffices (switches a n).2.cost b = (if b then 2 else if a then 5 else 3)^n by
    rw [← this]; exact optimal _ _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [switches,Nat.pow_succ]
    cases a <;> cases b <;> simp [cost] at ih ⊢ <;> omega

end ReadOnce
end Verification

end Cases

namespace Descent
open Problema.Collatz

-- A factor of two in n+1 buys one increasing accelerated step.
private theorem climb (n i d : Nat) (h : 2^(d+i) ∣ n+1) :
    n ≤ run n i ∧ 2^d ∣ run n i + 1 := by
  induction i generalizing d with
  | zero => exact ⟨Nat.le_refl _,h⟩
  | succ i ih =>
    rw [show d+i.succ = d+1+i by omega] at h
    obtain ⟨le,k,e⟩ := ih (d+1) h
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    have o : odd (run n i) = true := by simp only [odd,decide_eq_true_eq]; omega
    rw [run,jump,ite_eq_left o]
    refine ⟨by omega,k*3,?_⟩
    rw [← Nat.mul_assoc]
    omega

-- Empty coverage concerns the proposed proof method, not the conjecture.
theorem blocked (m window cutoff : Nat) (color : Nat → Fin m) :
    Coverage (fun rank : Nat → Nat =>
      (∀ x y, cutoff ≤ x → x ≤ y → color x = color y → rank x ≤ rank y) ∧
      (∀ x, cutoff ≤ x → ∃ i ≤ window, rank (run x i) < rank x)) none := by
  rintro ⟨rank,mono,drop⟩
  -- Follow k promised drops. On a long climb they require k+1 distinct colors.
  have chain (k n : Nat) (hn : cutoff ≤ n) (h : 2^(k*window) ∣ n+1) :
      ∃ xs : List (Fin m), xs.Nodup ∧ xs.length = k+1 ∧
        ∀ c ∈ xs, ∃ y, n ≤ y ∧ color y = c ∧ rank y ≤ rank n := by
    induction k generalizing n with
    | zero =>
      refine ⟨[color n],by simp,rfl,?_⟩
      intro c hc
      exact ⟨n,Nat.le_refl _,(List.mem_singleton.mp hc).symm,Nat.le_refl _⟩
    | succ k ih =>
      obtain ⟨i,hi,lt⟩ := drop n hn
      rw [Nat.succ_mul] at h
      obtain ⟨le,left⟩ := climb n i (k*window)
        (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.add_le_add_left hi _)) h)
      obtain ⟨xs,nd,len,atColor⟩ := ih _ (Nat.le_trans hn le) left
      refine ⟨color n :: xs,List.nodup_cons.mpr ⟨?_,nd⟩,by simp [len],?_⟩
      · intro mem
        obtain ⟨y,hy,eq,lo⟩ := atColor _ mem
        have := mono n y hn (Nat.le_trans le hy) eq.symm
        omega
      · intro c hc
        rcases List.mem_cons.mp hc with rfl|mem
        · exact ⟨n,Nat.le_refl _,rfl,Nat.le_refl _⟩
        · obtain ⟨y,hy,eq,lo⟩ := atColor c mem
          exact ⟨y,Nat.le_trans le hy,eq,by omega⟩
  have large := Nat.mul_le_mul_right (cutoff+1) (Nat.two_pow_pos (m*window))
  obtain ⟨xs,nd,len,_⟩ := chain m (2^(m*window)*(cutoff+1)-1) (by omega)
    ⟨cutoff+1,by omega⟩
  have bound := nd.length_le_of_subset
    (show xs ⊆ List.finRange m from fun i _ => List.mem_finRange i)
  simp only [len,List.length_finRange] at bound
  omega

end Descent

end Hardness
