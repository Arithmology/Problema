import Problema.WordCount
import Problema.DagCount
import Problema.MatchingCount

namespace Problema.Counting
open Sets Coloring

/-- Only transformations with a two-sided inverse on feasible rows enter this
    calculus. The arithmetic law counts the reduced predicate. -/
structure Plan (X Y : Type) where
  test : X → Bool
  reduced : Y → Bool
  count : Nat
  link : Reduction (fun x => test x = true) (fun y => reduced y = true)
  checked : Size (fun y => reduced y = true) count

variable {X Y U V : Type} {n m k : Nat}

def direct (p : X → Bool) (k : Nat) (h : Size (fun x => p x = true) k) : Plan X X :=
  ⟨p,p,k,⟨id,id,by simp,by simp⟩,h⟩

def replaceTest (p : X → Bool) (a : Plan X Y)
    (same : ∀ x, p x = true ↔ a.test x = true) : Plan X Y :=
  ⟨p,a.reduced,a.count,⟨a.link.forward,a.link.inverse,
    fun x => (same x).trans (a.link.exact x),a.link.right⟩,a.checked⟩

def product (a : Plan X Y) (b : Plan U V) : Plan (X × U) (Y × V) where
  test z := bif a.test z.1 then b.test z.2 else false
  reduced z := bif a.reduced z.1 then b.reduced z.2 else false
  count := a.count * b.count
  link := {
    forward := fun z => (a.link.forward z.1,b.link.forward z.2)
    inverse := fun z => (a.link.inverse z.1,b.link.inverse z.2)
    exact := by
      rintro ⟨x,u⟩
      simp [a.link.exact, b.link.exact, and_assoc, and_left_comm]
    right := by
      rintro ⟨y,v⟩ h
      simp at h
      exact Prod.ext (a.link.right y h.1) (b.link.right v h.2) }
  checked := (a.checked.product b.checked).congr (by simp)

def last (a : Plan X Y) : Plan (X × Unit) (Y × Unit) where
  test z := a.test z.1
  reduced z := a.reduced z.1
  count := a.count
  link := {
    forward := fun z => (a.link.forward z.1,())
    inverse := fun z => (a.link.inverse z.1,())
    exact := by rintro ⟨x,⟨⟩⟩; simpa using a.link.exact x
    right := by rintro ⟨y,⟨⟩⟩ h; exact Prod.ext (a.link.right y h) rfl }
  checked := a.checked.image (fun y => (y,())) Prod.fst (by simp) (by rintro ⟨y,⟨⟩⟩; simp)

def sets (n k : Nat) (le : k ≤ n) : Plan (Grid n 1) (Grid n 1) :=
  direct (fun a => checkSize (fun t => decide (Int.ofNat t = Int.ofNat k)) (Sets.entries a) 0)
    _ (Words.subsets n k le)

def words (n k : Nat) (q : Fin k → Nat) (positive : 0 < k)
    (total : ((List.finRange k).map q).sum = n) : Plan (Grid n k) (Grid n k) :=
  direct (fun a => Arrangement.check a (fun c => Int.ofNat (q c)))
    _ (Words.arrangements q positive total)

def quota (n : Nat) (k : Int) (c : Fin 2) : Int :=
  if c = 0 then k else Int.ofNat n - k

def pick (f : Fin n → Fin 2) : Grid n 1 := fun i _ => decide (f i = 0)

def fill (a : Grid n 1) (i : Fin n) : Fin 2 := if a i 0 then 0 else 1

private theorem restore (f : Fin n → Fin 2) : fill (pick f) = f := by
  funext i
  have : f i = 0 ∨ f i = 1 := by omega
  rcases this with h | h <;> simp [fill, pick, h]

private theorem restoreSet (a : Grid n 1) : pick (fill a) = a := by
  funext i j
  have e : j = 0 := by omega
  subst j
  cases h : a i 0 <;> simp [pick, fill, h]

def exactly (k : Int) (a : Grid n 1) : Prop :=
  checkSize (fun t => decide (Int.ofNat t = k)) (entries a) 0 = true

private theorem match_iff (k : Int) (f : Fin n → Fin 2) :
    Arrangement.Matches (quota n k) f ↔ exactly k (pick f) := by
  have h : exactly k (pick f) ↔ Int.ofNat ((List.ofFn f).count 0) = k := by
    rw [exactly, Words.entries]
    exact Arrangement.frequency_iff f 0 k
  rw [h]
  constructor
  · intro hm
    exact hm 0
  · intro hk c
    have total := Arrangement.sum_counts (List.ofFn f)
    rw [show List.finRange 2 = [0, 1] from rfl, List.length_ofFn] at total
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at total
    have hc : c = 0 ∨ c = 1 := by omega
    rcases hc with rfl | rfl
    · exact hk
    · change Int.ofNat ((List.ofFn f).count 1) = Int.ofNat n - k
      omega

def binary (n k : Nat) (le : k ≤ n) : Plan (Grid n 2) (Grid n 1) where
  test a := Arrangement.check a (quota n k)
  reduced := (sets n k le).reduced
  count := Words.choose k (n-k)
  link := {
    forward := fun a i _ => a i 0
    inverse := fun b => paint (fill b)
    exact := by
      intro a
      constructor
      · intro h
        obtain ⟨f,hf,rfl⟩ := (Arrangement.check_iff _ _).mp h
        exact ⟨(match_iff _ f).mp hf,congrArg paint (restore f)⟩
      · intro h
        obtain ⟨hx,e⟩ := h
        rw [← e, Arrangement.check_paint, match_iff, restoreSet]
        exact hx
    right := fun b _ => restoreSet b }
  checked := Words.subsets _ _ le

def matching (m n : Nat) : Plan (Grid m n) (Grid m n) :=
  direct Network.matching _ (Rooks.correct m n)

def acyclic (n : Nat) : Plan (Grid n n) (Grid n n) :=
  direct Graph.acyclic _ (Dag.correct n)

/-- A redundant row bound can be removed only with a proof of the bound. -/
def bound (a : Plan (Grid m n) Y) (i : Fin m) (b : Int)
    (h : ∀ g, a.test g = true → Int.ofNat ((List.ofFn (g i)).count true) ≤ b) :
    Plan (Grid m n) Y :=
  replaceTest (fun g => bif a.test g then
    checkSize (fun t => decide (Int.ofNat t ≤ b)) (Sets.entries (row g i)) 0 else false) a
    (by intro g; simp [Words.entries,row,checkSize_eq]; exact h g)

def matchingBound (m n : Nat) (i : Fin m) (b : Int) (le : 1 ≤ b) :=
  bound (matching m n) i b fun g h => by
    have := ((Network.matching_iff g).mp h).1 i
    change ((List.ofFn (g i)).count true : Int) ≤ b
    omega

def acyclicBound (n : Nat) (i : Fin n) (b : Int) (le : Int.ofNat n - 1 ≤ b) :=
  bound (acyclic n) i b fun g h => by
    have := Dag.degree (g := g) h i
    change ((List.ofFn (g i)).count true : Int) ≤ b
    change (n : Int) - 1 ≤ b at le
    omega

/-- Tie both ends to the public serializations, including any products.
    A wrong encoding, plan, or proposed number fails in the kernel. -/
def transfer (s t : Schema) (a : Plan (Values s) (Values t))
    {p : Logic.Bits (layout s).width → Prop} {q : Logic.Bits (layout t).width → Prop}
    (src : (fun b => a.test ((layout s).decode b) = true) = p)
    (dst : (fun b => a.reduced ((layout t).decode b) = true) = q) : Reduction p q := by
  subst p q
  exact (((layout s).link _).symm.comp a.link).comp ((layout t).link _)

theorem certify (s t : Schema) (a : Plan (Values s) (Values t))
    {p : Logic.Bits (layout s).width → Prop} {q : Logic.Bits (layout t).width → Prop}
    (src : (fun b => a.test ((layout s).decode b) = true) = p)
    (dst : (fun b => a.reduced ((layout t).decode b) = true) = q)
    (e : a.count = k) : (Ask.count p).valid (some k) ∧ (Ask.count q).valid (some k) := by
  subst k
  have reduced : (Ask.count q).valid (some a.count) := by
    rw [← dst]
    exact (Sets.count_iff t _ _).mp a.checked.valid
  exact ⟨((transfer s t a src dst).count_iff _).mpr reduced, reduced⟩

theorem unique {p : X → Prop} (h : (Ask.count p).valid (some k)) :
    (Ask.unique p).coherent ↔ k = 1 := by
  obtain ⟨f,inj,mem⟩ := h
  have d : (List.ofFn f).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj e
    rw [List.getElem_ofFn,List.getElem_ofFn] at e
    exact congrArg Fin.val (inj e)
  let a : Domain X := ⟨p,List.ofFn f,fun x => (List.mem_ofFn).trans (mem x).symm,d⟩
  exact a.unique_iff.trans (by simp [a])

namespace Plan

variable (a : Plan X Y)

/-- Pull costs and claims back through the very same inverse as the solution.
    Counts and classification require no enumeration. A finite codec supplies
    the residual search for roles that need specific rows. -/
def reference (i : (X → Int) × (X → Bool)) : Standard.Spec X :=
  ⟨none, fun x => a.test x = true, i.1, fun x => i.2 x = true, .size⟩

def run (c : Codec Y) (i : (X → Int) × (X → Bool)) : Standard.Engine X :=
  let rows := c.domain.restrict a.reduced
  let d : Domain Y := ⟨fun y => a.reduced y = true, rows.values,
    fun y => (rows.mem y).trans ⟨And.right, fun h => ⟨trivial,h⟩⟩, rows.distinct⟩
  let b := a.link.symm
  let n : Decision (Ask.count (fun x => a.test x = true)) :=
    ⟨some (some a.count), show Certified (Ask.count _) _ from
      ⟨trivial,b.transferCount _ a.checked.valid⟩⟩
  let check := d.checkAll (i.2 ∘ b.forward)
  have both : (∀ x, a.test x = true → i.2 x = true) ↔
      (∀ y, d.holds y → (i.2 ∘ b.forward) y = true) :=
    ⟨fun h y hy => h _ (b.send _ hy), fun h x hx => by
      have ok := h _ (b.back x hx)
      simpa only [Function.comp_apply,b.right _ hx] using ok⟩
  ⟨a.reference i,
    b.one d.choose, b.unique d.single, b.all, n,
    b.optimum i.1 _ (fun _ _ => Iff.rfl) (d.optimum (i.1 ∘ b.forward)),
    b.optimum (fun x => -i.1 x) _ (fun _ _ => Iff.rfl) (d.optimum fun y => -i.1 (b.forward y)),
    check.map id both.mp (fun _ h => ⟨both.mpr h.coherence,both.mpr h.validity⟩), n.shape⟩

theorem composable (c : Codec Y) : Standard.Composable a.reference (a.run c) :=
  Standard.certify fun _ => rfl

end Plan

end Problema.Counting
