import Problema.Sets

namespace Problema.Network
open Sets

variable {m n k : Nat}
abbrev Arcs (m n : Nat) := Fin m → Fin n × Fin n

def vacant : List Bool → Bool
  | [] => true
  | b::bs => bif b then false else vacant bs

theorem vacant_iff (xs : List Bool) : vacant xs = true ↔ ∀ b ∈ xs, b = false := by
  induction xs with
  | nil => simp [vacant]
  | cons b bs ih => cases b <;> simp [vacant,ih]

/-- Each row uses an initial segment of the ordered units. -/
def initial : List Bool → Bool
  | [] => true
  | b::bs => bif b then initial bs else vacant bs

theorem initial_iff (xs : List Bool) :
    initial xs = true ↔ ∃ a b : Nat, xs = List.replicate a true ++ List.replicate b false := by
  induction xs with
  | nil => exact iff_of_true rfl ⟨0,0,rfl⟩
  | cons x xs ih =>
    cases x
    · simp only [initial, Bool.cond_false, vacant_iff]
      constructor
      · intro h
        have e : xs = List.replicate xs.length false := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            rw [List.getElem_replicate]
            exact h _ (List.getElem_mem hi)
        exact ⟨0,xs.length+1,by simp [List.replicate_succ, ← e]⟩
      · rintro ⟨_|a,_|b,e⟩ <;> simp [List.replicate_succ] at e
        subst xs
        simp
    · simp only [initial, Bool.cond_true, ih]
      constructor
      · rintro ⟨a,b,rfl⟩
        exact ⟨a+1,b,by simp [List.replicate_succ]⟩
      · rintro ⟨_|a,_|b,e⟩ <;> simp [List.replicate_succ] at e
        · exact ⟨a,0,by simp [e]⟩
        · exact ⟨a,b+1,by simp [List.replicate_succ,e]⟩

def units (f : Grid m k) (e : Fin m) := List.ofFn (f e)
def amount (f : Grid m k) (e : Fin m) : Int := Int.ofNat ((units f e).count true)
def Canonical (f : Grid m k) :=
  ∀ e, ∃ a b : Nat, units f e = List.replicate a true ++ List.replicate b false

/-- Two encodings of the same quantities must be identical. -/
theorem unique {f g : Grid m k} (a : Canonical f) (b : Canonical g)
    (h : amount f = amount g) : f = g := by
  funext e
  suffices hh : units f e = units g e by
    funext j
    have := congrArg (fun l : List Bool => l[j.val]?) hh
    simpa [units, List.getElem?_eq_getElem, j.isLt] using this
  obtain ⟨x,y,hx⟩ := a e
  obtain ⟨u,v,hu⟩ := b e
  have he := congrFun h e
  have len : (units f e).length = (units g e).length := by simp [units]
  simp [amount,hx,hu,List.count_replicate] at he len
  rw [hx,hu,show x = u by omega,show y = v by omega]

/-- Incidence lists preserve parallel arcs. A loop occurs on both sides. -/
def incident (f : Grid m k) (endpt : Fin m → Fin n) (v : Fin n) :=
  (List.finRange m).flatMap fun e => if endpt e = v then units f e else []

def outgoing (f : Grid m k) (a : Arcs m n) (v : Fin n) := incident f (fun e => (a e).1) v
def incoming (f : Grid m k) (a : Arcs m n) (v : Fin n) := incident f (fun e => (a e).2) v
def net (f : Grid m k) (a : Arcs m n) (v : Fin n) : Int :=
  Int.ofNat ((outgoing f a v).count true) - Int.ofNat ((incoming f a v).count true)

def accepts (q : Option Int) (z : Int) : Bool :=
  match q with
  | some d => decide (z = d)
  | none => decide (0 ≤ z)

def balance (xs ys : List Bool) (q : Option Int) :=
  checkSize (fun b => accepts q (Int.ofNat b - Int.ofNat ys.length)) (xs ++ ys.map (!·)) 0

theorem balance_iff (xs ys : List Bool) (q : Option Int) :
    balance xs ys q = true ↔ accepts q (Int.ofNat (xs.count true) - Int.ofNat (ys.count true)) = true := by
  have count : (ys.map (!·)).count true + ys.count true = ys.length := by
    induction ys with
    | nil => rfl
    | cons b ys ih => cases b <;> simp <;> omega
  simp only [balance, checkSize_eq, Nat.zero_add, List.count_append]
  rw [show Int.ofNat (xs.count true + (ys.map (!·)).count true) - Int.ofNat ys.length =
    Int.ofNat (xs.count true) - Int.ofNat (ys.count true) by simp only [Int.ofNat_eq_natCast]; omega]

def Flow (f : Grid m k) (a : Arcs m n) (s t : Fin n) (q : Option Int) :=
  s ≠ t ∧ Canonical f ∧ 0 ≤ net f a s ∧ (∀ d, q = some d → net f a s = d) ∧
  net f a t = -net f a s ∧ ∀ v, v ≠ s → v ≠ t → net f a v = 0

def flow (f : Grid m k) (a : Arcs m n) (s t : Fin n) (q : Option Int) :=
  bif decide (s ≠ t) then
    bif every (fun e => initial (units f e)) then
      every fun v =>
        if v = s then
          bif (match q with | some d => decide (0 ≤ d) | none => true) then
            balance (outgoing f a v) (incoming f a v) q
          else false
        else if v = t then true
        else balance (outgoing f a v) (incoming f a v) (some 0)
    else false
  else false

def Cut (side : Grid n 1) (s t : Fin n) := side s 0 = true ∧ side t 0 = false
def cut (side : Grid n 1) (s t : Fin n) := bif side s 0 then (bif side t 0 then false else true) else false

theorem cut_iff (side : Grid n 1) (s t : Fin n) : cut side s t = true ↔ Cut side s t := by
  cases hs : side s 0 <;> cases ht : side t 0 <;> simp [cut,Cut,hs,ht]

def crossing (side : Grid n 1) (a : Arcs m n) : Grid m 1 :=
  fun e _ => cut side (a e).1 (a e).2

def Matching (r : Grid m n) :=
  (∀ i, (List.ofFn (r i)).count true ≤ 1) ∧
  (∀ j, (List.ofFn (inverse r j)).count true ≤ 1)

def partialMap (r : Grid m n) :=
  every fun i => checkSize (fun b => decide (Int.ofNat b ≤ (1 : Int))) (List.ofFn (r i)) 0

def matching (r : Grid m n) :=
  bif partialMap r then partialMap (inverse r) else false

theorem matching_iff (r : Grid m n) : matching r = true ↔ Matching r := by
  have cast (b : Nat) : (b : Int) ≤ (1 : Int) ↔ b ≤ 1 := by omega
  simp [matching,Matching,partialMap,every_iff,checkSize_eq,cast]

variable {X Y : Type}

private theorem sub_sum (xs : List X) (p q : X → Int) :
    (xs.map fun x => p x - q x).sum = (xs.map p).sum - (xs.map q).sum := by
  induction xs <;> simp_all <;> omega

private theorem zero_sum (xs : List X) : (xs.map fun _ => (0 : Int)).sum = 0 := by
  induction xs <;> simp_all

private theorem swap_sum (xs : List X) (ys : List Y) (p : X → Y → Int) :
    (xs.map fun x => (ys.map (p x)).sum).sum =
      (ys.map fun y => (xs.map fun x => p x y).sum).sum := by
  induction xs with
  | nil => simp [zero_sum]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys <;> simp_all <;> omega

private theorem one_sum (v : Fin n) (z : Int) :
    ((List.finRange n).map fun x => if v = x then z else 0).sum = z := by
  have aux (xs : List (Fin n)) :
      (xs.map fun x => if v = x then z else 0).sum = xs.count v * z := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases h : v = x
      · subst x
        simp [ih, Int.add_mul, Int.add_comm]
      · simp [h, Ne.symm h, ih]
  rw [aux, (List.nodup_finRange n).count, ite_eq_left (List.mem_finRange v)]
  simp

private theorem incident_sum (f : Grid m k) (p : Fin m → Fin n) (side : Grid n 1) :
    ((List.finRange n).map fun v =>
      if side v 0 then Int.ofNat ((incident f p v).count true) else 0).sum =
      ((List.finRange m).map fun e => if side (p e) 0 then amount f e else 0).sum := by
  have atVertex (v : Fin n) (es : List (Fin m)) :
      (if side v 0 then Int.ofNat ((es.flatMap fun e =>
        if p e = v then units f e else []).count true) else 0) =
      (es.map fun e => if p e = v then (if side (p e) 0 then amount f e else 0) else 0).sum := by
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      cases h : side v 0 <;> by_cases he : p e = v <;> simp [amount,h,he]
  unfold incident
  simp only [atVertex]
  rw [swap_sum]
  simp only [one_sum]

def across (f : Grid m k) (a : Arcs m n) (side : Grid n 1) : Int :=
  ((List.finRange n).map fun v => if side v 0 then net f a v else 0).sum

theorem across_eq (f : Grid m k) (a : Arcs m n) (side : Grid n 1) :
    across f a side = ((List.finRange m).map fun e =>
      (if side (a e).1 0 then amount f e else 0) -
      (if side (a e).2 0 then amount f e else 0)).sum := by
  have split (p : Bool) (x y : Int) :
      (if p then x-y else 0) = (if p then x else 0) - (if p then y else 0) := by cases p <;> simp
  simp only [across,net,outgoing,incoming,split,sub_sum,incident_sum]

theorem total_zero (f : Grid m k) (a : Arcs m n) :
    ((List.finRange n).map (net f a)).sum = 0 := by
  simpa [across,zero_sum] using across_eq f a (fun _ _ => true)

theorem flow_iff (f : Grid m k) (a : Arcs m n) (s t : Fin n) (q : Option Int) :
    flow f a s t q = true ↔ Flow f a s t q := by
  have src : ((bif (match q with | some d => decide (0 ≤ d) | none => true) then
      balance (outgoing f a s) (incoming f a s) q else false) = true) ↔
      0 ≤ net f a s ∧ ∀ d, q = some d → net f a s = d := by
    cases q <;> simp [balance_iff,accepts,net] <;> omega
  have middle (v : Fin n) : balance (outgoing f a v) (incoming f a v) (some 0) = true ↔
      net f a v = 0 := by simp [balance_iff,accepts,net]
  have yes (b c : Bool) : (bif b then c else false) = true ↔ b = true ∧ c = true := by
    cases b <;> simp
  unfold flow Flow Canonical
  rw [yes,yes,decide_eq_true_eq,every_iff,every_iff]
  simp only [initial_iff]
  constructor
  · rintro ⟨ne,can,ok⟩
    obtain ⟨pos,val⟩ := src.mp (by simpa only [ite_true] using ok s)
    have rest (v : Fin n) (vs : v ≠ s) (vt : v ≠ t) : net f a v = 0 :=
      (middle _).mp (by simpa only [ite_eq_right vs,ite_eq_right vt] using ok v)
    refine ⟨ne,can,pos,val,?_,rest⟩
    have eq : net f a = fun v => (if s = v then net f a s else 0) -
        (if t = v then -net f a t else 0) := by
      funext v
      by_cases vs : v = s
      · subst v; simp [Ne.symm ne]
      by_cases vt : v = t
      · subst v; simp [ne]
      simp [Ne.symm vs,Ne.symm vt,rest v vs vt]
    have h := total_zero f a
    rw [eq,sub_sum,one_sum,one_sum] at h
    omega
  · rintro ⟨ne,can,pos,val,_,rest⟩
    refine ⟨ne,can,fun v => ?_⟩
    by_cases vs : v = s
    · subst v; rw [ite_eq_left rfl]; exact src.mpr ⟨pos,val⟩
    by_cases vt : v = t
    · simp [vt,Ne.symm ne]
    rw [ite_eq_right vs,ite_eq_right vt]
    exact (middle _).mpr (rest v vs vt)

def capacity (c : Fin m → Int) (a : Arcs m n) (side : Grid n 1) :=
  ((List.finRange m).map fun e => if crossing side a e 0 then c e else 0).sum

/-- A feasible flow and a cut of the same value certify each other's optimality. -/
theorem cut_bound {f : Grid m k} {a : Arcs m n} {s t : Fin n} {q : Option Int}
    {side : Grid n 1} {c : Fin m → Int} (flowing : Flow f a s t q)
    (bound : ∀ e, amount f e ≤ c e) (separates : Cut side s t) :
    net f a s ≤ capacity c a side := by
  have eq : across f a side = net f a s := by
    have point (v : Fin n) : (if side v 0 then net f a v else 0) =
        if s = v then net f a s else 0 := by
      by_cases vs : v = s
      · subst v; simp [separates.1]
      by_cases vt : v = t
      · subst v; simp [separates.2,flowing.1]
      simp [Ne.symm vs,flowing.2.2.2.2.2 v vs vt]
    simp only [across,point,one_sum]
  rw [← eq,across_eq,capacity]
  generalize List.finRange m = es
  induction es with
  | nil => exact Int.le_refl _
  | cons e es ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    apply Int.add_le_add _ ih
    have pos : 0 ≤ amount f e := by simp [amount]
    have le := bound e
    cases h : side (a e).1 0 <;> cases j : side (a e).2 0 <;>
      simp [crossing,cut,h,j] <;> omega

/-- Equal lower and upper bounds settle both optimization problems. -/
theorem optimal {f : Grid m k} {a : Arcs m n} {s t : Fin n} {side : Grid n 1}
    {c : Fin m → Int} (flowing : Flow f a s t none) (bound : ∀ e, amount f e ≤ c e)
    (separates : Cut side s t) (tight : net f a s = capacity c a side) :
    (∀ g : Grid m k, Flow g a s t none → (∀ e, amount g e ≤ c e) → net g a s ≤ net f a s) ∧
    (∀ b, Cut b s t → capacity c a side ≤ capacity c a b) := by
  constructor
  · intro g fg bg
    rw [tight]
    exact cut_bound fg bg separates
  · intro b cb
    rw [← tight]
    exact cut_bound flowing bound cb

inductive Test (X : Type) where
  | flow {m n k : Nat} (f : X → Grid m k) (a : Arcs m n) (s t : Fin n) (q : Option Int)
  | cut {n : Nat} (side : X → Grid n 1) (s t : Fin n)
  | matching {m n : Nat} (r : X → Grid m n)
  | atom (p : X → Bool)
  | both (a b : Test X)
  | neg (a : Test X)

def Test.holds : Test X → X → Prop
  | .flow f a s t q, x => Flow (f x) a s t q
  | .cut side s t, x => Cut (side x) s t
  | .matching r, x => Matching (r x)
  | .atom p, x => p x = true
  | .both p q, x => p.holds x ∧ q.holds x
  | .neg p, x => ¬p.holds x

def Test.eval : Test X → X → Bool
  | .flow f a s t q, x => Network.flow (f x) a s t q
  | .cut side s t, x => Network.cut (side x) s t
  | .matching r, x => Network.matching (r x)
  | .atom p, x => p x
  | .both p q, x => p.eval x && q.eval x
  | .neg p, x => !p.eval x

theorem Test.correct (q : Test X) (x : X) : q.eval x = true ↔ q.holds x := by
  induction q with
  | flow => exact flow_iff _ _ _ _ _
  | cut => exact cut_iff _ _ _
  | matching => exact matching_iff _
  | atom => exact Iff.rfl
  | both _ _ a b => simp [eval,holds,a,b]
  | neg _ a => simp [eval,holds,← a]

end Problema.Network
