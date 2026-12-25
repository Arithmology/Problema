import Problema.Standard
import Problema.Counting

namespace Problema.Symmetry
open Counting

/- An action needs right translation on the index set, with inverse.
   Distinct indices may induce the same transformation. -/
structure Action (G X : Type) where
  moves : List G
  distinct : moves.Nodup
  full : ∀ g, g ∈ moves
  unit : G
  act : G → X → X
  identity : ∀ x, act unit x = x
  post : G → G → G
  undo : G → G → G
  compose : ∀ a g x, act (post a g) x = act g (act a x)
  left : ∀ a g, undo a (post a g) = g
  right : ∀ a g, post a (undo a g) = g

namespace Action
variable {G X : Type} (A : Action G X)

def orbit (x y : X) := ∃ g, A.act g x = y

theorem same (a : G) (x : X) : A.orbit (A.act a x) = A.orbit x := by
  funext y
  apply propext
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,A.compose a g x⟩
  · rintro ⟨g,rfl⟩
    exact ⟨A.undo a g,by rw [← A.compose,A.right]⟩

/-- Count a representative only when its orbit does not recur in the tail. -/
def enumerate [DecidableEq X] : List X → Nat
  | [] => 0
  | x :: xs =>
    if A.moves.any (fun g => decide (A.act g x ∈ xs)) then enumerate xs
    else enumerate xs + 1

theorem representatives [DecidableEq X] (xs : List X) :
    Size (fun O => ∃ x ∈ xs, A.orbit x = O) (A.enumerate xs) := by
  induction xs with
  | nil => exact empty fun _ => by simp
  | cons x xs ih =>
    rw [enumerate]
    split
    · rename_i h
      obtain ⟨g,_,hg⟩ := List.any_eq_true.mp h
      apply ih.congr
      intro O
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
      exact ⟨Or.inr, fun h => h.elim
        (fun e => ⟨_,of_decide_eq_true hg,(A.same g x).trans e⟩) id⟩
    · rename_i h
      have one : Size (fun O => A.orbit x = O) 1 :=
        single _ fun _ => eq_comm
      refine (ih.add one ?_).congr ?_
      · rintro _ ⟨y,hy,rfl⟩ e
        have mem : A.orbit x y := by rw [e]; exact ⟨_,A.identity y⟩
        obtain ⟨g,rfl⟩ := mem
        exact h (List.any_eq_true.mpr ⟨_,A.full g,decide_eq_true hy⟩)
      · intro O
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,or_comm]

/-- For each orbit, pairs (g,x) with g fixing x are in bijection with moves.
    Choose a transporter from the representative to each point of the orbit. -/
theorem per_orbit (r : X) :
    Size (fun p : G × X => A.orbit p.2 = A.orbit r ∧ A.act p.1 p.2 = p.2)
      A.moves.length := by
  classical
  have pick (x) : ∃ a, A.orbit x = A.orbit r → A.act a r = x := by
    by_cases h : A.orbit x = A.orbit r
    · have h' : A.orbit r x := by rw [← h]; exact ⟨_,A.identity x⟩
      obtain ⟨a,ha⟩ := h'
      exact ⟨a,fun _ => ha⟩
    · exact ⟨A.unit,fun he => False.elim (h he)⟩
  let t (x) := (pick x).choose
  have transport (x) : A.orbit x = A.orbit r → A.act (t x) r = x := (pick x).choose_spec
  have all : Size (fun _ : G => True) A.moves.length :=
    ⟨_,A.distinct,fun g => iff_true_intro (A.full g),rfl⟩
  refine all.via (fun g => (A.undo (t (A.act g r)) g,A.act g r))
    (fun p => A.post (t p.2) p.1) (fun _ _ => A.right ..) ?_ ?_
  · intro g _
    refine ⟨A.same g r,?_⟩
    have e := A.compose (t (A.act g r)) (A.undo (t (A.act g r)) g) r
    rw [A.right,transport _ (A.same g r)] at e
    exact e.symm
  · rintro ⟨g,x⟩ ⟨h,hg⟩
    change A.act g x = x at hg
    refine ⟨trivial,?_⟩
    dsimp only
    rw [A.compose,transport _ h,hg,A.left]

def fixed (p : G × X) := A.act p.1 p.2 = p.2

private theorem by_move (f : G → Nat) (hf : ∀ g, Size (fun x => A.act g x = x) (f g))
    (gs : List G) (nd : gs.Nodup) :
    Size (fun p : G × X => p.1 ∈ gs ∧ A.fixed p) (gs.map f).sum := by
  induction gs with
  | nil => exact empty fun _ => by simp
  | cons g gs ih =>
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp nd
    have one : Size (fun p : G × X => p.1 = g ∧ A.fixed p) (f g) := by
      refine (hf g).via (Prod.mk g) Prod.snd (fun _ _ => rfl) (fun _ h => ⟨rfl,h⟩) ?_
      rintro ⟨_,x⟩ ⟨rfl,h⟩
      exact ⟨h,rfl⟩
    rw [List.map_cons,List.sum_cons]
    refine (one.add (ih d) ?_).congr ?_
    · rintro p ⟨e,_⟩ ⟨h,_⟩
      exact fresh (e ▸ h)
    · intro p
      simp only [List.mem_cons,or_and_right]

/-- Burnside's lemma by double counting all fixed pairs. -/
theorem burnside [DecidableEq X] (xs : List X) (all : ∀ x, x ∈ xs)
    (f : G → Nat) (hf : ∀ g, Size (fun x => A.act g x = x) (f g)) :
    A.enumerate xs = (A.moves.map f).sum / A.moves.length := by
  have byOrbit : Size A.fixed (A.enumerate xs * A.moves.length) := by
    have h := uniform (A.representatives xs)
      (fun O (p : G × X) => A.orbit p.2 = O ∧ A.fixed p)
      (m := A.moves.length) (by rintro _ ⟨r,_,rfl⟩; exact A.per_orbit r)
      (fun _ _ _ a b => a.1.symm.trans b.1)
    exact h.congr fun p => ⟨by rintro ⟨_,_,_,hp⟩; exact hp,
      fun hp => ⟨_,⟨_,all p.2,rfl⟩,rfl,hp⟩⟩
  have byMove : Size A.fixed (A.moves.map f).sum :=
    (A.by_move f hf A.moves A.distinct).congr fun p => and_iff_right (A.full p.1)
  obtain ⟨u,du,eu,lu⟩ := byOrbit
  obtain ⟨v,dv,ev,lv⟩ := byMove
  have perm := (List.perm_ext_iff_of_nodup du dv).mpr fun p => (eu p).trans (ev p).symm
  have pos := List.length_pos_of_mem (A.full A.unit)
  rw [← lv,← perm.length_eq,lu,Nat.mul_div_cancel _ pos]

end Action

abbrev Word (n k : Nat) := Fin n → Fin k
variable {n k : Nat}

local instance : DecidableEq (Word n k) := fun x y =>
  if h : ∀ i, x i = y i then isTrue (funext h) else isFalse fun e => h (congrFun e)

def words (k : Nat) : (n : Nat) → List (Word n k)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange k).flatMap fun c => (words k n).map fun w => Fin.cases c w

theorem all_words (w : Word n k) : w ∈ words k n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    refine List.mem_flatMap.mpr ⟨_,List.mem_finRange (w 0),
      List.mem_map.mpr ⟨_,ih (fun i => w i.succ),?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

theorem word_count (n k : Nat) : Size (fun _ : Word n k => True) (k^n) := by
  induction n with
  | zero =>
    rw [Nat.pow_zero]
    exact single Fin.elim0 fun _ => iff_of_true trivial (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have letters : Size (fun _ : Fin k => True) k :=
      ⟨_,List.nodup_finRange _,fun i => iff_true_intro (List.mem_finRange i),List.length_finRange⟩
    rw [Nat.pow_succ]
    refine (ih.product letters).via (fun p => Fin.cases p.2 p.1)
      (fun w => (fun i => w i.succ,w 0)) (fun _ _ => rfl) (fun _ _ => trivial) ?_
    intro w _
    refine ⟨⟨trivial,trivial⟩,?_⟩
    funext i
    cases i using Fin.cases <;> rfl

/-- One independent choice of a color per representative. -/
theorem project {d : Nat} (p : Word n k → Prop) (index : Fin d → Fin n)
    (label : Fin n → Fin d) (left : ∀ i, label (index i) = i)
    (ok : ∀ w, p w ↔ ∀ i, w (index (label i)) = w i) : Size p (k^d) := by
  refine (word_count d k).via (fun w => w ∘ label) (fun w => w ∘ index) ?_ ?_ ?_
  · intro w _
    exact funext fun i => congrArg w (left i)
  · intro w _
    exact (ok _).mpr fun i => congrArg w (left (label i))
  · intro w h
    exact ⟨trivial,funext ((ok w).mp h)⟩

def period {X : Type} (f : Nat → X) (p : Nat) := ∀ i, f (i+p) = f i

theorem period.mul {X : Type} {f : Nat → X} {p : Nat} (h : period f p)
    (m : Nat) : period f (p*m) := by
  intro i
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,h _,ih]

theorem period.gcd {X : Type} {f : Nat → X} {p q : Nat} (hp : period f p)
    (hq : period f q) : period f (p.gcd q) := by
  induction p, q using Nat.gcd.induction with
  | H0 q => simpa
  | H1 p q _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hp
    intro i
    rw [← hp.mul (q/p) (i+q%p),Nat.add_assoc,Nat.mod_add_div,hq _]

def rotation [NeZero n] (a : Fin n) (w : Word n k) : Word n k := fun i => w (a+i)

theorem rotation_count [NeZero n] (a : Fin n) (k : Nat) :
    Size (fun w : Word n k => rotation a w = w) (k^(n.gcd a.val)) := by
  have hn := a.pos
  have hd := Nat.gcd_pos_of_pos_left a.val hn
  haveI : NeZero (n.gcd a.val) := ⟨Nat.ne_of_gt hd⟩
  let label := fun i : Fin n => Fin.ofNat (n.gcd a.val) i.val
  let index := Fin.castLE (Nat.gcd_le_left a.val hn)
  apply project _ index label
  · intro i
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  intro w
  constructor
  · intro h
    let f := fun j => w (Fin.ofNat n j)
    have pn : period f n := fun i => congrArg w (Fin.ext (Nat.add_mod_right i n))
    have pa : period f a.val := by
      intro i
      have e : Fin.ofNat n (i + a.val) = a + Fin.ofNat n i := by
        apply Fin.ext
        simp [Fin.add_def,Nat.add_comm]
      unfold f
      rw [e]
      exact congrFun h _
    intro i
    have e := (pn.gcd pa).mul (i.val / n.gcd a.val) (i.val % n.gcd a.val)
    rw [Nat.mod_add_div] at e
    change w (index (label i)) = w i
    have small := Nat.lt_of_lt_of_le (Nat.mod_lt i.val hd) (Nat.gcd_le_left a.val hn)
    simpa [f,label,index,Fin.ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt i.isLt] using e.symm
  · intro h
    funext i
    have same : label (a+i) = label i := by
      apply Fin.ext
      change ((a.val + i.val) % n) % (n.gcd a.val) = i.val % (n.gcd a.val)
      rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
      obtain ⟨m,hm⟩ := Nat.gcd_dvd_right n a.val
      rw [Nat.add_comm,show i.val + a.val = i.val + n.gcd a.val * m from congrArg _ hm,
        Nat.add_mul_mod_self_left]
    exact (h (a+i)).symm.trans (by rw [same,h])

def reflection (a : Fin n) (w : Word n k) : Word n k := fun i => w (a-i)

/-- Reflection i ↦ a−i reverses the two segments [0,a] and [a+1,n).
    In each segment the first half, including any center, is free. -/
def reflected (a : Fin n) := (a.val+2)/2 + (n-a.val)/2

theorem reflection_count (a : Fin n) (k : Nat) :
    Size (fun w : Word n k => reflection a w = w) (k^reflected a) := by
  let index := fun i : Fin (reflected a) =>
    (⟨if i.val < (a.val+2)/2 then i.val else i.val-(a.val+2)/2+(a.val+1),
      by have hi := i.isLt; unfold reflected at hi; split <;> omega⟩ : Fin n)
  let label := fun i : Fin n =>
    (⟨if i.val ≤ a.val then min i.val (a.val-i.val)
      else min (i.val-(a.val+1)) (n-1-i.val)+(a.val+2)/2,
      by unfold reflected; split <;> omega⟩ : Fin (reflected a))
  have sub (i : Fin n) :
      (a-i).val = if i.val ≤ a.val then a.val-i.val else n+a.val-i.val := by
    split
    · exact Fin.sub_val_of_le (by omega)
    · exact Fin.coe_sub_iff_lt.mpr (by omega)
  apply project _ index label
  · intro i
    have hi := i.isLt
    unfold reflected at hi
    apply Fin.ext
    dsimp only [index,label]
    split <;> split <;> omega
  intro w
  constructor
  · intro h i
    have e : index (label i) = i ∨ index (label i) = a-i := by
      have := sub i
      simp only [Fin.ext_iff,index,label]
      split at this <;> split <;> split <;> omega
    exact e.elim (congrArg w) fun he => (congrArg w he).trans (congrFun h i)
  · intro h
    funext i
    have same : label (a-i) = label i := by
      apply Fin.ext
      dsimp only [label]
      rw [sub]
      split <;> split <;> omega
    exact (h (a-i)).symm.trans (by rw [same,h])

-- The laws of both actions are part of their definition, so each certificate
-- checks them again. These few steps keep that short.
section
open Lean.Grind.Fin
variable [NeZero n]

theorem sub_add (a b : Fin n) : a - b + b = a := by
  rw [Lean.Grind.Fin.sub_eq_add_neg, Lean.Grind.Fin.add_assoc, neg_add_cancel, Fin.add_zero]

theorem add_sub (a b : Fin n) : a + b - b = a := by
  rw [Lean.Grind.Fin.sub_eq_add_neg, Lean.Grind.Fin.add_assoc, Lean.Grind.Fin.add_comm b,
    neg_add_cancel, Fin.add_zero]

theorem eq_sub {a b c : Fin n} (h : c + b = a) : c = a - b := by rw [← h, add_sub]

theorem add_sub_left (a g : Fin n) : a + (g - a) = g := by
  rw [Lean.Grind.Fin.add_comm, sub_add]

theorem sub_sub_self (a g : Fin n) : a - (a - g) = g := (eq_sub (add_sub_left g a)).symm

theorem rotate_reflect (a g i : Fin n) : a + g - i = a + (g - i) :=
  (eq_sub (by rw [Lean.Grind.Fin.add_assoc, sub_add])).symm

theorem reflect_rotate (a g i : Fin n) : a - g - i = a - (g + i) :=
  eq_sub (by rw [Lean.Grind.Fin.add_comm g, ← Lean.Grind.Fin.add_assoc, sub_add, sub_add])

theorem reflect_reflect (a g i : Fin n) : a - g + i = a - (g - i) :=
  eq_sub (by rw [Lean.Grind.Fin.add_assoc, add_sub_left, sub_add])
end

def cyclic (n k : Nat) [NeZero n] : Action (Fin n) (Word n k) where
  moves := List.finRange n
  distinct := List.nodup_finRange n
  full := List.mem_finRange
  unit := 0
  act := rotation
  identity w := by funext i; simp [rotation]
  post a g := a+g
  undo a g := g-a
  compose a g w := funext fun i => congrArg w (Lean.Grind.Fin.add_assoc a g i)
  left a g := by rw [Lean.Grind.Fin.add_comm, add_sub]
  right := add_sub_left

def dihedral (n k : Nat) [NeZero n] : Action (Bool × Fin n) (Word n k) where
  moves := ((List.finRange n).map (Prod.mk false)) ++ ((List.finRange n).map (Prod.mk true))
  distinct := by
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · exact List.pairwise_map.mpr ((List.nodup_finRange n).imp fun ne h => ne (Prod.mk.inj h).2)
    · exact List.pairwise_map.mpr ((List.nodup_finRange n).imp fun ne h => ne (Prod.mk.inj h).2)
    · simp
  full := by rintro ⟨b,i⟩; cases b <;> simp
  unit := (false,0)
  act g := if g.1 then reflection g.2 else rotation g.2
  identity w := by funext i; simp [rotation]
  post a g := (a.1 ^^ g.1, if a.1 then a.2-g.2 else a.2+g.2)
  undo a g := (a.1 ^^ g.1, if a.1 then a.2-g.2 else g.2-a.2)
  compose
    | (false,a), (false,g), w => funext fun i => congrArg w (Lean.Grind.Fin.add_assoc a g i)
    | (false,a), (true,g), w => funext fun i => congrArg w (rotate_reflect a g i)
    | (true,a), (false,g), w => funext fun i => congrArg w (reflect_rotate a g i)
    | (true,a), (true,g), w => funext fun i => congrArg w (reflect_reflect a g i)
  left
    | (false,a), (c,g) => Prod.ext (by cases c <;> rfl)
        (show a+g-a = g by rw [Lean.Grind.Fin.add_comm, add_sub])
    | (true,a), (c,g) => Prod.ext (by cases c <;> rfl) (sub_sub_self a g)
  right
    | (false,a), (c,g) => Prod.ext (by cases c <;> rfl) (add_sub_left a g)
    | (true,a), (c,g) => Prod.ext (by cases c <;> rfl) (sub_sub_self a g)

inductive Mode where
  | necklaces
  | bracelets

/-- Direct enumeration with the empty word forming a single orbit. -/
def orbits (d : Mode) (n k : Nat) : Nat :=
  match n with
  | 0 => 1
  | m+1 => match d with
    | .necklaces => (cyclic (m+1) k).enumerate (words k (m+1))
    | .bracelets => (dihedral (m+1) k).enumerate (words k (m+1))

def count (d : Mode) (n k : Nat) : Nat :=
  if n = 0 then 1 else
  let shifts := ((List.finRange n).map fun a => k^(n.gcd a.val)).sum
  match d with
  | .necklaces => shifts / n
  | .bracelets => (shifts + ((List.finRange n).map fun a => k^reflected a).sum) / (n+n)

theorem orbit_count (d : Mode) (n k : Nat) : orbits d n k = count d n k := by
  cases n with
  | zero => rfl
  | succ m =>
    cases d with
    | necklaces =>
      have h := (cyclic (m+1) k).burnside (words k _) all_words
        (fun a => k^((m+1).gcd a.val)) (fun a => rotation_count a k)
      simpa [orbits,count,cyclic] using h
    | bracelets =>
      have h := (dihedral (m+1) k).burnside (words k _) all_words
        (fun g => if g.1 then k^reflected g.2 else k^((m+1).gcd g.2.val)) (by
          rintro ⟨b,a⟩
          cases b
          · exact rotation_count a k
          · exact reflection_count a k)
      simpa [orbits,count,dihedral,List.map_append,List.map_map,Function.comp_def,
        List.sum_append] using h

inductive Query where
  | ring (mode : Mode) (length : Nat) (colors : Option Rat)
  | add (x y : Query)
  | mul (x y : Query)

/-- The palette size must be a defined natural number, even at length zero. -/
def Query.eval (measure : Mode → Nat → Nat → Nat) : Query → Option Nat
  | .ring d n c => do
    let r ← c
    if r.den = 1 ∧ 0 ≤ r.num then some (measure d n r.num.toNat) else none
  | .add x y => do return (← eval measure x) + (← eval measure y)
  | .mul x y => do return (← eval measure x) * (← eval measure y)

def reading (qs : List Query) := qs.map fun q => (q.eval orbits).map fun n => (n : Rat)
def solve (qs : List Query) := qs.map fun q => (q.eval count).map fun n => (n : Rat)

theorem exact (qs : List Query) : reading qs = solve qs := by
  have h : orbits = count := by funext d n k; exact orbit_count d n k
  rw [reading,solve,h]

end Problema.Symmetry

namespace Problema.Standard.Orbits

structure Input where
  queries : List Symmetry.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat :=
  Rationals.values (Symmetry.reading i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Symmetry.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Symmetry.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Orbits
