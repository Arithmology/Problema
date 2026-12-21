import Problema.Family

namespace Problema.Ranking

/- A rank is meaningful on an inductive invariant. No global limit on
    states or paths is required. -/
variable {X : Type} {R : X → X → Prop}

def Infinite (R : X → X → Prop) (x : X) :=
  ∃ path : Nat → X, path 0 = x ∧ ∀ i, R (path i) (path (i+1))

def Strict (R : X → X → Prop) (inv : X → Prop) (rank : X → Nat) :=
  ∀ x y, inv x → R x y → inv y ∧ rank y < rank x

theorem finite {inv : X → Prop} {rank : X → Nat} (h : Strict R inv rank)
    (path : Nat → X) (start : inv (path 0)) (d : Nat)
    (steps : ∀ i < d, R (path i) (path (i+1))) :
    inv (path d) ∧ rank (path d) + d ≤ rank (path 0) := by
  induction d with
  | zero => exact ⟨start,by omega⟩
  | succ d ih =>
    obtain ⟨ok,le⟩ := ih (fun i hi => steps i (by omega))
    obtain ⟨next,lt⟩ := h _ _ ok (steps d (by omega))
    exact ⟨next,by omega⟩

theorem terminates {inv : X → Prop} {rank : X → Nat} (h : Strict R inv rank)
    (x : X) (hx : inv x) : ¬ Infinite R x := by
  rintro ⟨p,rfl,t⟩
  have := (finite h p hx (rank (p 0)+1) (fun i _ => t i)).2
  omega

theorem productive {inv : X → Prop} (h : ∀ x, inv x → ∃ y, R x y ∧ inv y)
    (x : X) (hx : inv x) : Infinite R x := by
  let next (u : Subtype inv) : Subtype inv :=
    ⟨Classical.choose (h u u.property),(Classical.choose_spec (h u u.property)).2⟩
  let path : Nat → Subtype inv := Nat.rec ⟨x,hx⟩ (fun _ u => next u)
  exact ⟨fun i => (path i).val,rfl,fun i => (Classical.choose_spec (h _ (path i).property)).1⟩

/-- Finite control, unbounded reserve. Consume before replenishing.
    Runs may choose any enabled edge, including parallel edges. -/
structure Edge where
  src : Nat
  dst : Nat
  take : Nat
  give : Nat
  deriving DecidableEq

abbrev State := Nat × Nat

def Step (es : List Edge) (x y : State) :=
  ∃ e ∈ es, ∃ n, x = (e.src,e.take+n) ∧ y = (e.dst,e.give+n)

def In (qs : List Nat) (x : State) := x.1 ∈ qs

def price (w : Nat) (v : Nat → Nat) (x : State) := w*x.2 + v x.1

def Rules (qs : List Nat) (es : List Edge) (w : Nat) (v : Nat → Nat) :=
  ∀ e ∈ es, e.src ∈ qs → e.dst ∈ qs ∧ w*e.give + v e.dst < w*e.take + v e.src

theorem exact (qs : List Nat) (es : List Edge) (w : Nat) (v : Nat → Nat) :
    Rules qs es w v ↔ Strict (Step es) (In qs) (price w v) := by
  constructor
  · rintro ok x y hx ⟨e,he,n,rfl,rfl⟩
    obtain ⟨m,l⟩ := ok e he hx
    refine ⟨m,?_⟩
    simp only [price,Nat.mul_add]
    omega
  · intro h e he src
    exact h (e.src,e.take) (e.dst,e.give) src ⟨e,he,0,rfl,rfl⟩

def passes (qs : List Nat) (es : List Edge) (w : Nat) (v : Nat → Nat) :=
  es.all fun e => decide (e.src ∈ qs →
    e.dst ∈ qs ∧ w*e.give + v e.dst < w*e.take + v e.src)

theorem sound {qs : List Nat} {es : List Edge} {w : Nat} {v : Nat → Nat}
    (ok : passes qs es w v) : Strict (Step es) (In qs) (price w v) := by
  apply (exact ..).mp
  simpa only [passes,List.all_eq_true,decide_eq_true_eq,Rules] using ok

/-- A failing transition forces a lower bound at its source. A derivation
    need only retain the last effective repairs, in reverse order. -/
def repairs (w : Nat) : List Edge → Nat → Nat
  | [], _ => 0
  | e :: tail, i =>
    if i = e.src then w*e.give + repairs w tail e.dst + 1 - w*e.take
    else repairs w tail i

private theorem necessary {w : Nat} {qs : List Nat} {es : List Edge} {v : Nat → Nat}
    (h : Rules qs es w v) (rs : List Edge) (valid : ∀ e ∈ rs, e ∈ es ∧ e.src ∈ qs) (i : Nat) :
    repairs w rs i ≤ v i := by
  induction rs generalizing i with
  | nil => exact Nat.zero_le _
  | cons e rs ih =>
    obtain ⟨he,hq⟩ := valid e List.mem_cons_self
    specialize ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))
    rw [repairs]
    split
    · subst i
      have := (h _ he hq).2
      have := ih e.dst
      omega
    exact ih i

theorem least {w : Nat} {qs : List Nat} {es rs : List Edge} {v : Nat → Nat}
    (valid : rs.all fun e => decide (e ∈ es ∧ e.src ∈ qs))
    (eq : qs.all fun i => decide (repairs w rs i = v i)) :
    ∀ u, Strict (Step es) (In qs) (price w u) → ∀ i ∈ qs, v i ≤ u i := by
  intro u h i hi
  rw [← of_decide_eq_true (List.all_eq_true.mp eq i hi)]
  exact necessary ((exact ..).mpr h) rs
    (fun e he => of_decide_eq_true (List.all_eq_true.mp valid e he)) i

/-- Certificates for the other outcome use a reachable repeatable circuit. -/
def follow (es : List Edge) (x : State) : List Edge → Option State
  | [] => some x
  | e :: rest =>
    if e ∈ es ∧ x.1=e.src ∧ e.take ≤ x.2 then
      follow es (e.dst,e.give+(x.2-e.take)) rest
    else none

private theorem spare {es path : List Edge} {x y : State} (h : follow es x path = some y)
    (k : Nat) : follow es (x.1,x.2+k) path = some (y.1,y.2+k) := by
  induction path generalizing x with
  | nil => simp only [follow,Option.some.injEq] at h; rw [h];rfl
  | cons e path ih =>
    rw [follow] at h ⊢
    split at h
    · rename_i ok
      rw [ite_eq_left (show e ∈ es ∧ x.1=e.src ∧ e.take ≤ x.2+k from
        ⟨ok.1,ok.2.1,by omega⟩)]
      change follow es (e.dst,e.give+(x.2+k-e.take)) path = _
      rw [show e.give+(x.2+k-e.take) = e.give+(x.2-e.take)+k by omega]
      exact ih h
    contradiction

private theorem head {es : List Edge} {x y : State} {e : Edge} {path : List Edge}
    (h : follow es x (e::path) = some y) :
    ∃ z, Step es x z ∧ follow es z path = some y := by
  rw [follow] at h
  split at h
  · rename_i ok
    exact ⟨_,⟨e,ok.1,x.2-e.take,Prod.ext ok.2.1 (by simp;omega),rfl⟩,h⟩
  contradiction

theorem lasso {es path loop : List Edge} {x q n gain : Nat} {start : Nat}
    (stem : follow es (start,x) path = some (q,n))
    (cycle : follow es (q,n) loop = some (q,n+gain)) (pos : loop ≠ []) :
    Infinite (Step es) (start,x) := by
  let live (s : State) := ∃ rest k, follow es s rest = some (q,n+k)
  refine productive (inv:=live) ?_ _ ⟨path,0,stem⟩
  rintro s ⟨rest,k,h⟩
  cases rest with
  | cons e rest =>
    obtain ⟨z,t,u⟩ := head h
    exact ⟨z,t,rest,k,u⟩
  | nil =>
    simp only [follow,Option.some.injEq] at h
    subst s
    cases loop with
    | nil => contradiction
    | cons e loop =>
      obtain ⟨z,t,u⟩ := head (spare cycle k)
      exact ⟨z,t,loop,gain+k,by rw [← Nat.add_assoc];exact u⟩


/-- Start with a singleton and add destinations of edges refuting closure.
    The edge list is chronological. -/
def grow (qs : List Nat) : List Edge → List Nat
  | [] => qs
  | e :: tail => grow (if e.src ∈ qs then e.dst :: qs else qs) tail

def Closed (es : List Edge) (P : Nat → Prop) := ∀ e ∈ es, P e.src → P e.dst

theorem invariant {es tree : List Edge} {start : Nat} {qs : List Nat}
    (used : tree.all (fun e => decide (e ∈ es))) (eq : grow [start] tree = qs)
    (ok : es.all fun e => decide (e.src ∈ qs → e.dst ∈ qs)) :
    ∀ q, q ∈ qs ↔ ∀ P, P start → Closed es P → P q := by
  have grow_start (xs : List Nat) (rs : List Edge) (h : start ∈ xs) :
      start ∈ grow xs rs := by
    induction rs generalizing xs with
    | nil => exact h
    | cons e rs ih =>
      rw [grow];apply ih;split
      · exact List.mem_cons_of_mem _ h
      exact h
  have minimal (P : Nat → Prop) (closed : Closed es P)
      (rs : List Edge) (valid : ∀ e ∈ rs, e ∈ es) (xs : List Nat)
      (base : ∀ q ∈ xs, P q) : ∀ q ∈ grow xs rs, P q := by
    induction rs generalizing xs with
    | nil => exact base
    | cons e rs ih =>
      rw [grow]
      apply ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))
      split
      · rename_i h
        intro q hq
        rcases List.mem_cons.mp hq with rfl|m
        · exact closed _ (valid _ List.mem_cons_self) (base _ h)
        exact base _ m
      exact base
  intro q
  constructor
  · intro h P s c
    rw [← eq] at h
    exact minimal P c tree (fun e he => of_decide_eq_true (List.all_eq_true.mp used e he))
      [start] (by simpa) q h
  intro h
  apply h (· ∈ qs)
  · rw [← eq]; exact grow_start _ _ List.mem_cons_self
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp ok e he)

end Problema.Ranking
