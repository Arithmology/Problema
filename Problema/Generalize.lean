import Problema.PowerWindow
import Problema.Counting

namespace Problema.Generalize
open Links Window PowerWindow

/- A refinement embeds *both* coordinates of a verified design. Costs
   and witnesses are preserved at the same parameter, including zero. -/
variable {X Y : Type} {P : X → Prop} {Q : Y → Prop}

structure Extension (P : X → Prop) (Q : Y → Prop) (embed : X → Y) : Prop where
  exact : ∀ x, P x ↔ Q (embed x)

theorem Extension.compose {Z : Type} {R : Z → Prop} {f : X → Y} {g : Y → Z}
    (a : Extension P Q f) (b : Extension Q R g) : Extension P R (g ∘ f) :=
  ⟨fun x => (a.exact x).trans (b.exact _)⟩

theorem Extension.transport {f : X → Y} (a : Extension P Q f)
    {A : Y → Prop} (answer : ∀ y, Q y ↔ A y) :
    Released (allOf P) (allOf (A ∘ f)) (allOf (A ∘ f)).problem (A ∘ f) :=
  release (fun x => (a.exact x).trans (answer _))

/-- The extension is valid at every refinement depth. A failed
    observation is witnessed by pairs at every common refinement. -/
def Sufficient (P : X → Prop) (observe : X → Y) :=
  ∀ x y, observe x = observe y → (P x ↔ P y)

theorem distinguish {f : X → Y} {x y : X} (same : f x = f y) (yes : P x) (no : ¬P y) :
    ¬ Sufficient P f := fun h => no ((h _ _ same).mp yes)

variable {f : Map} {l : Link}

structure Repeat where
  unit : Nat
  left : Nat
  right : Nat
  delta : Nat
  inv : Nat

structure Growth where
  wide : Link
  offset : Nat
  factor : Nat
  repeatable : Option Repeat
  projection : Option Line

-- A primitive pair cannot be thinned in reverse while keeping both
-- specified parity words. The first valid pair cannot move back either.
def primitive (l : Link) := decide (
  (l.source.stride / 2^l.steps).gcd (l.smaller.stride / 2^l.back) = 1 ∧
  (l.smaller.base ≤ l.smaller.stride ∨
    l.source.base+l.smaller.stride ≤ l.smaller.base+l.source.stride))

def refines (l : Link) (g : Growth) :=
  let w := g.wide
  decide (0 < g.factor ∧ l.steps=w.steps ∧ l.back=w.back ∧
    l.source=w.source.part g.factor g.offset ∧ l.smaller=w.smaller.part g.factor g.offset)

theorem primitive_step (h : primitive l) {d a b : Nat}
    (x : l.source.stride = 2^l.steps * (a*d))
    (y : l.smaller.stride = 2^l.back * (b*d)) : d=1 := by
  obtain ⟨u,_⟩ := of_decide_eq_true h
  rw [x,y,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at u
  exact Nat.eq_one_of_dvd_one (u ▸ (Nat.dvd_gcd (Nat.dvd_mul_left d a) (Nat.dvd_mul_left d b))
    : d ∣ 1)

theorem primitive_head (h : primitive l) {x y : Nat}
    (a : l.source.base = x+l.source.stride) (b : l.smaller.base = y+l.smaller.stride) :
    ¬ (0<y ∧ y<x) := by
  have := (of_decide_eq_true h).2
  omega

theorem transport {g : Growth} (h : refines l g) (k : Nat) :
    l.source.atK k=g.wide.source.atK (g.offset+g.factor*k) ∧
    l.smaller.atK k=g.wide.smaller.atK (g.offset+g.factor*k) := by
  obtain ⟨_,_,_,x,y⟩ := of_decide_eq_true h
  rw [x,y,Window.part,Window.part]
  exact ⟨rfl,rfl⟩

/-- Eliminate parity cases that already descend. The remaining case
    must belong to the certified line, including its initial point. -/
def projects (l : Link) (r : Line) := decide (
  0<r.stride ∧ r.stride%2=1 ∧ r.base<r.stride ∧
  l.source.base%r.stride=r.base ∧ l.source.stride∣4*r.stride ∧
  ∀ i : Fin 4, r.atK i.val%4=3 → r.atK i.val%l.source.stride=l.source.base)

def junction (f : Map) (n i j : Nat) :=
  ∃ w, 0<w ∧ w<n ∧ f.walk n i = f.walk w j

theorem simple (n : Nat) (h : 1<n) (g : n%4 ≠ 3) :
    ∃ i ≤ 2, junction collatz n i 0 := by
  by_cases even : n%2=0
  · refine ⟨1,by decide,n/2, by omega,by omega,?_⟩
    simp [Map.walk,Map.step,even]
  refine ⟨2,by decide,(3*n+1)/4,by omega,by omega,?_⟩
  have p : ((3*n+1)/2)%2=0 := by omega
  simp [Map.walk,Map.step,collatz,even,p,Nat.div_div_eq_div_mul]

theorem projected {r : Line} (ok : l.check collatz) (wide : projects l r)
    {n : Nat} (h : 1<n) (addr : n%r.stride=r.base) :
    ∃ i ≤ max 2 l.steps, ∃ j ≤ l.back, junction collatz n i j := by
  by_cases g : n%4=3
  · obtain ⟨_,_,_,_,div,cover⟩ := of_decide_eq_true wide
    let u := n/r.stride
    let i : Fin 4 := ⟨u%4,Nat.mod_lt _ (by decide)⟩
    have e : n = r.atK i.val + 4*r.stride*(u/4) := by
      calc
        n = r.atK u := by rw [Line.atK,← addr];exact (Nat.mod_add_div ..).symm
        _ = _ := by
          unfold Line.atK
          rw [Nat.mul_comm 4 r.stride,Nat.mul_assoc,
            Nat.add_assoc,← Nat.mul_add]
          exact congrArg (fun z => r.base+r.stride*z) (Nat.mod_add_div u 4).symm
    rw [e,Nat.mul_assoc 4,Nat.add_mul_mod_self_left] at g
    have hb : n%l.source.stride=l.source.base := by
      rw [← Nat.mod_mod_of_dvd n div,e,Nat.add_mul_mod_self_left,
        Nat.mod_mod_of_dvd _ div,cover i g]
    have eq : n=l.source.atK (n/l.source.stride) := by
      rw [Line.atK,← hb,Nat.mod_add_div]
    refine ⟨l.steps,by omega,l.back,Nat.le_refl _,l.smaller.atK (n/l.source.stride),?_⟩
    exact (show 0<l.smaller.atK (n/l.source.stride) ∧
      l.smaller.atK (n/l.source.stride)<n ∧
      collatz.walk n l.steps=collatz.walk (l.smaller.atK (n/l.source.stride)) l.back from by
      have hh := Link.generalize ok (n/l.source.stride)
      rwa [← eq] at hh)
  obtain ⟨i,u,v⟩ := simple n h g
  exact ⟨i,by omega,0,Nat.zero_le _,v⟩

def Repeat.check (r : Repeat) (l : Link) := decide (
  0<r.unit ∧ 0<r.left ∧ 0<r.right ∧
  l.source.stride=r.unit*r.left ∧ l.smaller.stride=r.unit*r.right ∧
  l.source.base=l.smaller.base+r.unit*r.delta ∧
  (r.left*r.inv)%r.right=1%r.right)

-- Extend the tail by one exact step. No upper bound on the number of
-- refinements is used and no cyclic proof is accepted.
theorem Repeat.align {r : Repeat} (e : r.check l) (d t : Nat) :
    ∃ s k, ∀ u, l.smaller.atK (s + r.left^(d+1)*u) =
      l.source.atK (t+r.left^d*(k+r.right*u)) := by
  obtain ⟨_,_,p,a,b,c,h⟩ := of_decide_eq_true e
  let m := r.right
  let y := r.delta+r.left*t
  let k := r.inv^(d+1) * (m-y%m)
  have f : (r.left^(d+1)*r.inv^(d+1))%m=1%m := by
    rw [← Nat.mul_pow,Nat.pow_mod,h,← Nat.pow_mod,Nat.one_pow]
  have z : (y+r.left^(d+1)*k)%m=0 := by
    unfold k
    rw [← Nat.mul_assoc,Nat.add_mod,Nat.mul_mod,f,← Nat.mul_mod,Nat.one_mul,
      Nat.add_mod_mod,Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt y p)),Nat.mod_self]
  obtain ⟨s,w⟩ := Nat.dvd_of_mod_eq_zero z
  refine ⟨s,k,fun u => ?_⟩
  have g : r.right*(s+r.left^(d+1)*u)=r.delta+r.left*(t+r.left^d*(k+r.right*u)) := by
    rw [Nat.mul_add,← w,Nat.mul_add r.left t,Nat.mul_add (r.left^d),
        Nat.mul_add r.left (r.left^d*k),← Nat.add_assoc,← Nat.add_assoc,
        Nat.pow_succ',Nat.mul_assoc r.left (r.left^d) k]
    unfold y
    ac_rfl
  rw [Line.atK,Line.atK,a,b,c,Nat.mul_assoc,g,Nat.mul_add,← Nat.add_assoc,
    Nat.mul_assoc]

def Chain (l : Link) : Nat → Nat → Nat → Prop
  | 0, x, y => x=y
  | d+1, x, y => ∃ k, x=l.source.atK k ∧ Chain l d (l.smaller.atK k) y

theorem Repeat.family {r : Repeat} (e : r.check l) (d : Nat) :
    ∃ t, ∀ u, ∃ y, Chain l (d+1) (l.source.atK (t+r.left^d*u)) y := by
  induction d with
  | zero =>
    exact ⟨0,fun u => ⟨_,u,by simp,rfl⟩⟩
  | succ d ih =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨s,k,m⟩ := align e d t
    refine ⟨s,fun u => ?_⟩
    obtain ⟨y,q⟩ := h (k+r.right*u)
    exact ⟨y,_,rfl,by rw [m];exact q⟩

theorem Chain.apply {d x y : Nat} (ok : l.check f) (h : Chain l (d+1) x y) :
    0<y ∧ y<x ∧ f.walk x (l.steps*(d+1))=f.walk y (l.back*(d+1)) := by
  induction d generalizing x y with
  | zero =>
    obtain ⟨k,rfl,v⟩ := h
    change l.smaller.atK k=y at v
    rw [← v,Nat.mul_one,Nat.mul_one]
    exact Link.generalize ok k
  | succ d ih =>
    obtain ⟨k,rfl,v⟩ := h
    obtain ⟨_,lt,a⟩ := Link.generalize ok k
    obtain ⟨pos,low,b⟩ := ih v
    refine ⟨pos,Nat.lt_trans low lt,?_⟩
    rw [Nat.mul_succ l.steps (d+1),Nat.mul_succ l.back (d+1),
      Nat.add_comm _ l.steps,Block.add,a,← Block.add,Nat.add_comm l.back,Block.add,b,Block.add]

def Growth.check (f : Map) (l : Link) (g : Growth) :=
  refines l g && g.wide.check f && primitive g.wide &&
    (g.repeatable.all fun r => r.check g.wide) &&
    (g.projection.all fun p => decide (f.mul=3 ∧ f.add=1) && projects g.wide p)

def check (f : Map) (p : Line) : List Rule → List Growth → Bool
  | [], [] => true
  | x::xs, y::ys => y.check f (x.link p) && check f p xs ys
  | _, _ => false

variable {p : Line} {rs : List Rule} {gs : List Growth}

theorem extend (c : check f p rs gs) {x : Rule} (hx : x ∈ rs) :
    ∃ g ∈ gs, refines (x.link p) g := by
  induction rs generalizing gs with
  | nil => simp at hx
  | cons r rs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      obtain ⟨v,u⟩ := Bool.and_eq_true_iff.mp c
      rcases List.mem_cons.mp hx with e|h
      · subst x
        simp only [Growth.check,Bool.and_eq_true] at v
        exact ⟨g,List.mem_cons_self ..,v.1.1.1.1⟩
      obtain ⟨y,m,w⟩ := ih u h
      exact ⟨y,List.mem_cons_of_mem _ m,w⟩

def book (f : Map) (g : Growth) :=
  let w := g.wide
  w.Lemma f ∧ primitive w ∧
  (∀ r ∈ g.repeatable, ∀ d, ∃ t, ∀ u, ∃ y,
    Chain w (d+1) (w.source.atK (t+r.left^d*u)) y ∧
    0<y ∧ y<w.source.atK (t+r.left^d*u) ∧
    f.walk (w.source.atK (t+r.left^d*u)) (w.steps*(d+1))=f.walk y (w.back*(d+1))) ∧
  (∀ a ∈ g.projection, ∀ n, 1<n → n%a.stride=a.base →
    ∃ i ≤ max 2 w.steps, ∃ j ≤ w.back, junction f n i j)

theorem verified (c : check f p rs gs) : ∀ g ∈ gs, book f g := by
  induction rs generalizing gs with
  | nil => cases gs <;> simp_all [check]
  | cons r rs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      obtain ⟨v,u⟩ := Bool.and_eq_true_iff.mp c
      intro y m
      rcases List.mem_cons.mp m with e|h
      · subst y
        simp only [Growth.check,Bool.and_eq_true] at v
        obtain ⟨⟨⟨⟨_,ok⟩,prim⟩,rep⟩,proj⟩ := v
        refine ⟨Link.generalize ok,prim,?_,?_⟩
        · intro z hz d
          rw [Option.mem_def] at hz
          rw [hz] at rep
          obtain ⟨t,b⟩ := Repeat.family (show z.check g.wide from rep) d
          refine ⟨t,fun k => ?_⟩
          obtain ⟨last,h⟩ := b k
          exact ⟨last,h,h.apply ok⟩
        intro a ha n pos eq
        rw [Option.mem_def] at ha
        rw [ha] at proj
        obtain ⟨ft,pj⟩ := Bool.and_eq_true_iff.mp proj
        have ef : f=collatz := by
          obtain ⟨x,y⟩ := of_decide_eq_true ft
          cases f
          simp_all [collatz]
        subst f
        exact projected ok pj pos eq
      exact ih u _ h

def used (gs : List Growth) (n : Nat) :=
  ∃ g ∈ gs, g.wide.source.Has n ∨
    (1<n ∧ ∃ a ∈ g.projection, n%a.stride=a.base)

theorem reduction {P : Nat → Prop} (inv : Invariant f P) (c : check f p rs gs) :
    Dependency.Method (fun n => 0<n) id P (used gs) := by
  rintro n _ ⟨g,m,h⟩ ih
  have stable (n i : Nat) : P (f.walk n i) ↔ P n := by
    induction i with
    | zero => rfl
    | succ i e => rw [Map.walk,inv,e]
  have v := verified c g m
  have a : ∃ i j, junction f n i j := by
    rcases h with ⟨t,rfl⟩ | ⟨pos,r,hr,eq⟩
    · exact ⟨_,_,_,v.1 t⟩
    obtain ⟨i,_,j,_,z⟩ := v.2.2.2 r hr _ pos eq
    exact ⟨i,j,z⟩
  obtain ⟨i,j,w,l,u,e⟩ := a
  rw [← stable _ i,e,stable]
  exact ih w l u

end Problema.Generalize
