import Problema.Dependency
import Problema.Collatz

namespace Problema.Links

/-- On odd inputs use (mul*n+add)/2. On evens halve. -/
structure Map where
  mul : Nat
  add : Nat

def Map.step (f : Map) (x : Nat) :=
  if x%2 = 0 then x/2 else (f.mul*x+f.add)/2

def Map.walk (f : Map) (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => f.step (f.walk x i)

def Invariant (f : Map) (P : Nat → Prop) := ∀ n, P (f.step n) ↔ P n

structure Line where
  base : Nat
  stride : Nat
  deriving DecidableEq

def Line.atK (l : Line) (k : Nat) := l.base + l.stride*k
def Line.Has (l : Line) (n : Nat) := ∃ k, n = l.atK k
def Line.part (l : Line) (m i : Nat) : Line := ⟨l.atK i,l.stride*m⟩

def Line.advance (l : Line) (f : Map) : Line :=
  ⟨f.step l.base, (if l.base%2 = 0 then 1 else f.mul) * (l.stride/2)⟩

def travel (f : Map) : Nat → Line → Line
  | 0, l => l
  | j+1, l => travel f j (l.advance f)

variable {f : Map} {P : Nat → Prop} {l : Line}

theorem Line.affine (even : 2 ∣ l.stride) (k : Nat) :
    (l.advance f).atK k = f.step (l.atK k) := by
  obtain ⟨a,b⟩ := l
  change 2 ∣ b at even
  obtain ⟨c,rfl⟩ := even
  simp only [atK,advance,Map.step,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [show (a+2*(c*k))%2 = a%2 by omega]
  split
  · simp only [Nat.one_mul]; omega
  rw [Nat.mul_add,Nat.mul_left_comm f.mul 2]
  omega

theorem travel_exact {j : Nat} (h : 2^j ∣ l.stride) (k : Nat) :
    (travel f j l).atK k = f.walk (l.atK k) j := by
  have shift (n i : Nat) : f.walk (f.step n) i = f.walk n (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Map.walk,ih];rfl
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at h
    obtain ⟨r,e⟩ := h
    rw [Nat.mul_assoc] at e
    have even : 2 ∣ l.stride := ⟨_,e⟩
    have next : 2^j ∣ (l.advance f).stride := by
      simp only [Line.advance,e,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
    rw [travel,ih next,Line.affine even,shift]

/-- Every k has its own smaller premise. A zero-length right side
    certifies direct descent. -/
structure Link where
  source : Line
  steps : Nat
  smaller : Line
  back : Nat

def Link.check (a : Link) (f : Map) :=
  decide (0 < a.smaller.base ∧ a.smaller.base < a.source.base ∧
    a.smaller.stride ≤ a.source.stride ∧ 2^a.steps ∣ a.source.stride ∧
    2^a.back ∣ a.smaller.stride ∧
    travel f a.steps a.source = travel f a.back a.smaller)

def Link.Lemma (a : Link) (f : Map) := ∀ k,
  0 < a.smaller.atK k ∧ a.smaller.atK k < a.source.atK k ∧
  f.walk (a.source.atK k) a.steps = f.walk (a.smaller.atK k) a.back

theorem Link.generalize {a : Link} (h : a.check f) : a.Lemma f := by
  obtain ⟨pos,lt,le,h₁,h₂,eq⟩ := of_decide_eq_true h
  intro k
  refine ⟨?_,?_,?_⟩
  · exact Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right _ le)
  · rw [← travel_exact h₁,← travel_exact h₂,eq]

def Used (book : List Link) (n : Nat) := ∃ a ∈ book, a.source.Has n

theorem method {book : List Link} (ok : ∀ a ∈ book, a.Lemma f) (inv : Invariant f P) :
    Dependency.Method (fun n => 0 < n) id P (Used book) := by
  have stable (n i : Nat) : P (f.walk n i) ↔ P n := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Map.walk,inv,ih]
  rintro n _ ⟨a,h,k,rfl⟩ ih
  obtain ⟨pos,lt,eq⟩ := ok a h k
  rw [← stable _ a.steps,eq,stable]
  exact ih _ pos lt



/-- Leaves contain the claimed source explicitly. Rebuilding the split
    from the root prevents gaps, duplicates and misdirected proofs. -/
inductive Tree where
  | keep (base : Nat)
  | via (link : Link)
  | two (x y : Tree)
  | three (x y z : Tree)

def Tree.book : Tree → List Link
  | .keep _ => []
  | .via a => [a]
  | .two x y => x.book ++ y.book
  | .three x y z => x.book ++ (y.book ++ z.book)

def Tree.todo : Tree → List Nat
  | .keep b => [b]
  | .via _ => []
  | .two x y => x.todo ++ y.todo
  | .three x y z => x.todo ++ (y.todo ++ z.todo)

def Tree.check (f : Map) (s : Nat) : Tree → Line → Bool
  | .keep b, l => decide (l = ⟨b,s⟩)
  | .via a, l => decide (a.source = l ∧ l.stride ∣ s) && a.check f
  | .two x y, l => x.check f s (l.part 2 0) && y.check f s (l.part 2 1)
  | .three x y z, l => x.check f s (l.part 3 0) &&
      (y.check f s (l.part 3 1) && z.check f s (l.part 3 2))

def Pending (s : Nat) (xs : List Nat) (n : Nat) :=
  ∃ b ∈ xs, (Line.mk b s).Has n

structure Partition (D : Nat → Prop) (s : Nat) (book : List Link) (xs : List Nat) : Prop where
  cover : ∀ n, D n ↔ Used book n ∨ Pending s xs n
  apart : ∀ n, Used book n → Pending s xs n → False
  unique : xs.Nodup

variable {s : Nat} {t : Tree}

private theorem glue {A B : Nat → Prop} {a b : List Link} {x y : List Nat}
    (p : Partition A s a x) (q : Partition B s b y)
    (dis : ∀ n, A n → B n → False) :
    Partition (fun n => A n ∨ B n) s (a++b) (x++y) := by
  have u (n : Nat) : Used (a++b) n ↔ Used a n ∨ Used b n := by
    simp only [Used,List.mem_append]; grind
  have v (n : Nat) : Pending s (x++y) n ↔ Pending s x n ∨ Pending s y n := by
    simp only [Pending,List.mem_append]; grind
  refine ⟨fun n => ?_,fun n h k => ?_,List.nodup_append.mpr ⟨p.unique,q.unique,?_⟩⟩
  · rw [p.cover,q.cover,u,v]; grind
  · have := dis n
    rw [p.cover,q.cover] at this
    have := p.apart n
    have := q.apart n
    rw [u] at h
    rw [v] at k
    grind
  · intro i hi j hj eq
    subst j
    exact dis i ((p.cover i).mpr (.inr ⟨i,hi,0,by simp [Line.atK]⟩))
      ((q.cover i).mpr (.inr ⟨i,hj,0,by simp [Line.atK]⟩))

private theorem part_iff (m i n : Nat) :
    (l.part m i).Has n ↔ ∃ k, n = l.atK (i+m*k) := by
  simp only [Line.Has,Line.part,Line.atK,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

private theorem disjoint (pos : 0 < l.stride) {m i j : Nat}
    (a : i < m) (b : j < m) (ne : i ≠ j) (n : Nat) :
    (l.part m i).Has n → (l.part m j).Has n → False := by
  rw [part_iff,part_iff]
  rintro ⟨k,rfl⟩ ⟨h,eq⟩
  have same := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
  have := congrArg (· % m) same
  simp [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at this
  exact ne this

private theorem combine (m : Nat) (pos : 0 < m) (n : Nat) :
    l.Has n ↔ ∃ i < m, (l.part m i).Has n := by
  simp only [part_iff]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k%m,Nat.mod_lt _ pos,k/m,by rw [Nat.mod_add_div]⟩
  rintro ⟨i,_,k,e⟩
  exact ⟨_,e⟩

private theorem children2 (l : Line) :
    l.Has = fun n => (l.part 2 0).Has n ∨ (l.part 2 1).Has n := by
  funext n
  rw [propext (combine 2 (by decide) n)]
  apply propext
  constructor
  · rintro ⟨i,hi,h⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [h]
  rintro (h|h)
  · exact ⟨0,by decide,h⟩
  exact ⟨1,by decide,h⟩

private theorem children3 (l : Line) :
    l.Has = fun n => (l.part 3 0).Has n ∨ (l.part 3 1).Has n ∨ (l.part 3 2).Has n := by
  funext n
  rw [propext (combine 3 (by decide) n)]
  apply propext
  constructor
  · rintro ⟨i,hi,h⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp [h]
  rintro (h|h|h)
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  exact ⟨2,by decide,h⟩

theorem Tree.sound (ok : t.check f s l) (pos : 0 < l.stride) :
    Partition l.Has s t.book t.todo ∧ ∀ a ∈ t.book, a.Lemma f := by
  induction t generalizing l with
  | keep b =>
    simp only [check,decide_eq_true_eq] at ok
    subst l
    exact ⟨⟨by simp [Used,Pending,book,todo],by simp [Used,book],by simp [todo]⟩,by simp [book]⟩
  | via a =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,_⟩,h⟩ := ok
    exact ⟨⟨by simp [Used,Pending,book,todo],by simp [Pending,todo],by simp [todo]⟩,
      by simpa [book] using Link.generalize h⟩
  | two x y hx hy =>
    simp only [check,Bool.and_eq_true] at ok
    have hp : 0 < l.stride*2 := by omega
    obtain ⟨a,u⟩ := hx ok.1 hp
    obtain ⟨b,v⟩ := hy ok.2 hp
    rw [children2 l]
    refine ⟨glue a b (disjoint pos (by decide) (by decide) (by decide)),?_⟩
    simp only [book,List.mem_append]
    exact fun i h => h.elim (u i) (v i)
  | three x y z hx hy hz =>
    simp only [check,Bool.and_eq_true] at ok
    have hp : 0 < l.stride*3 := by omega
    obtain ⟨a,u⟩ := hx ok.1 hp
    obtain ⟨b,v⟩ := hy ok.2.1 hp
    obtain ⟨c,w⟩ := hz ok.2.2 hp
    have bc := glue b c (disjoint pos (by decide) (by decide) (by decide))
    rw [children3 l]
    refine ⟨glue a bc ?_,?_⟩
    · rintro n h (k|k)
      · exact disjoint pos (by decide) (by decide) (by decide) n h k
      exact disjoint pos (by decide) (by decide) (by decide) n h k
    simp only [book,List.mem_append]
    exact fun i h => h.elim (u i) (fun h => h.elim (v i) (w i))


def query (b w : Nat) : Meaning Nat (Nat → Prop) :=
  ⟨none, fun n => 2 ≤ n ∧ n%w = b%w, .all⟩

def compiled (l : Line) : Meaning Nat (Nat → Prop) := ⟨none,l.Has,.all⟩

theorem canonical {b w : Nat} (lo : 2 ≤ b) (hi : b < 2+w) (n : Nat) :
    (2 ≤ n ∧ n%w = b%w) ↔ (Line.mk b w).Has n := by
  constructor
  · rintro ⟨p,h⟩
    have e : n + w*(b/w) = b + w*(n/w) := by
      have := Nat.mod_add_div n w
      have := Nat.mod_add_div b w
      omega
    have le : b/w ≤ n/w := by
      apply Classical.byContradiction
      intro ht
      have i := Nat.mul_le_mul_left w (show n/w + 1 ≤ b/w by omega)
      rw [Nat.mul_succ] at i
      omega
    refine ⟨n/w - b/w,?_⟩
    change n = b + w*(n/w - b/w)
    have := Nat.mul_le_mul_left w le
    rw [Nat.mul_sub]
    omega
  rintro ⟨k,rfl⟩
  exact ⟨Nat.le_trans lo (Nat.le_add_right _ _),by simp [Line.atK]⟩

structure Report (f : Map) (b w s : Nat) (t : Tree) : Prop where
  certified : Released (query b w) (compiled ⟨b,w⟩) (compiled ⟨b,w⟩).problem
    (fun n => Used t.book n ∨ Pending s t.todo n)
  coverage : Coverage (query b w).feasible (some b)
  partition : Partition (Line.mk b w).Has s t.book t.todo
  lemmas : ∀ a ∈ t.book, a.Lemma f
  low : 2 ≤ b
  high : b < 2+w

theorem report {b w : Nat} (lo : 2 ≤ b) (hi : b < 2+w)
    (ok : t.check f s ⟨b,w⟩) : Report f b w s t := by
  have pos : 0 < w := by omega
  obtain ⟨p,u⟩ := Tree.sound ok pos
  exact ⟨⟨⟨rfl,funext fun n => propext (canonical lo hi n),rfl,rfl⟩,trivial,
    fun n => (p.cover n).symm⟩,⟨lo,rfl⟩,p,u,lo,hi⟩

variable {b w : Nat}

theorem Report.remainder (h : Report f b w s t) (n : Nat) :
    Pending s t.todo n ↔ (2 ≤ n ∧ n%w = b%w) ∧ ¬ Used t.book n := by
  rw [canonical h.low h.high,h.partition.cover]
  exact ⟨fun p => ⟨.inr p,fun a => h.partition.apart n a p⟩,fun p => p.1.resolve_left p.2⟩

theorem Report.minimal (h : Report f b w s t) (keep : Nat → Prop) :
    (∀ n, (2 ≤ n ∧ n%w = b%w) → keep n ∨ Used t.book n) ↔
      ∀ n, Pending s t.todo n → keep n := by
  rw [Dependency.minimum]
  simp only [h.remainder,and_imp]

theorem Report.reduce (h : Report f b w s t) (inv : Invariant f P) :
    (∀ n, 0 < n → P n) ↔
      ∀ n, 0 < n → (¬ (2 ≤ n ∧ n%w = b%w) ∨ Pending s t.todo n) → P n := by
  rw [(method h.lemmas inv).reduce]
  have e (n : Nat) : (¬ (2 ≤ n ∧ n%w = b%w) ∨ Pending s t.todo n) ↔ ¬ Used t.book n := by
    rw [h.remainder, canonical h.low h.high,h.partition.cover]
    grind
  simp only [e]

def collatz : Map := ⟨3,1⟩
def Reaches (n : Nat) := ∃ i, Collatz.orbit n i = 1

private theorem next (n : Nat) : Reaches (Collatz.step n) ↔ Reaches n := by
  have shift (i : Nat) : Collatz.orbit (Collatz.step n) i = Collatz.orbit n (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Collatz.orbit,ih];rfl
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i+1,(shift i).symm.trans e⟩
  rintro ⟨_|i,e⟩
  · change n = 1 at e
    subst n
    exact ⟨2,rfl⟩
  exact ⟨i,(shift i).trans e⟩

theorem collatz_invariant : Invariant collatz Reaches := by
  intro n
  by_cases even : n%2 = 0
  · have eq : collatz.step n = Collatz.step n := by simp [Map.step,Collatz.step,even]
    rw [eq,next]
  have eq : collatz.step n = Collatz.step (Collatz.step n) := by
    simp only [collatz,Map.step,Collatz.step,ite_eq_right even]
    split <;> omega
  rw [eq,next,next]

theorem Report.collatz_iff (h : Report collatz b w s t) :
    (∀ n, 0 < n → ∃ i, Collatz.orbit n i = 1) ↔
      ∀ n, 0 < n → (¬ (2 ≤ n ∧ n%w = b%w) ∨ Pending s t.todo n) → Reaches n :=
  h.reduce collatz_invariant


/-- Even an arbitrary choice of smaller start cannot join a maximal
    climb with at most as many accelerated steps as the larger start. -/
def Shortcut (f : Map) (d n : Nat) :=
  ∃ x < n, ∃ i ≤ d, ∃ j ≤ i, f.walk x j = f.walk n i

private theorem climb (n d i : Nat) (h : 2^(d+i) ∣ n+1) :
    2^d ∣ collatz.walk n i + 1 ∧ n ≤ collatz.walk n i ∧
    ∀ x < n, ∀ j ≤ i, collatz.walk x j < collatz.walk n i := by
  induction i generalizing d with
  | zero =>
    refine ⟨h,Nat.le_refl _,fun x hx j le => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact hx
  | succ i ih =>
    rw [show d+i.succ = d+1+i by omega] at h
    obtain ⟨⟨k,e⟩,le,lt⟩ := ih (d+1) h
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    have big : collatz.walk n (i+1) = (3*collatz.walk n i+1)/2 := by
      have hodd : collatz.walk n i % 2 ≠ 0 := by omega
      rw [Map.walk,Map.step,ite_eq_right hodd]
      rfl
    rw [big]
    refine ⟨⟨k*3,?_⟩,by omega,?_⟩
    · rw [← Nat.mul_assoc]
      omega
    intro x hx j hj
    cases j with
    | zero => change x < _; omega
    | succ j =>
      have := lt x hx j (by omega)
      rw [Map.walk,Map.step]
      by_cases even : collatz.walk x j % 2 = 0
      · rw [ite_eq_left even]; omega
      rw [ite_eq_right even]
      change (3*collatz.walk x j+1)/2 < _
      omega

theorem delayed (d n : Nat) (h : 2^d ∣ n+1) : ¬ Shortcut collatz d n := by
  rintro ⟨x,hx,i,hi,j,hj,e⟩
  have hh : 2^(0+i) ∣ n+1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h
  exact Nat.ne_of_lt ((climb n 0 i hh).2.2 x hx j hj) e

/-- No common window works above any cutoff. This quantifies over
    every possible witness, including strategies outside the generator. -/
theorem blocked (cutoff : Nat) :
    Coverage (fun d => ∀ n, cutoff ≤ n → Shortcut collatz d n) none := by
  apply Dependency.obstruction
  intro d
  have := Nat.mul_le_mul_right (cutoff+1) (Nat.two_pow_pos d)
  refine ⟨2^d*(cutoff+1)-1,by omega,delayed d _ ?_⟩
  exact ⟨cutoff+1,by omega⟩


end Problema.Links
