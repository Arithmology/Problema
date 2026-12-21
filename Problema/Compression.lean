import Problema.Family

namespace Problema.Compression

-- Edges are indexed within the source state. Two identical entries are
-- still two choices. The pair is (destination, nonnegative cost).
abbrev Edge := Nat × Nat
abbrev Row := List Edge
abbrev Machine := List (Bool × Row)

def accept (m : Machine) (i : Nat) := (m.getD i (false,[])).1
def choices (m : Machine) (i : Nat) := (m.getD i (false,[])).2

def follow (m : Machine) (i : Nat) : List Nat → Option Nat
  | [] => if accept m i then some 0 else none
  | a::w => do
    let e ← (choices m i)[a]?
    let v ← follow m e.1 w
    return e.2 + v

def pay (c : Nat) (xs : List Nat) := xs.map (c + ·)
def join (f : Nat → List Nat) (row : Row) :=
  row.flatMap (fun e => pay e.2 (f e.1))

/-- The specification has one entry for every accepting edge sequence. -/
def costs (m : Machine) : Nat → Nat → List Nat
  | 0, i => if accept m i then [0] else []
  | k+1, i => join (costs m k) (choices m i)

theorem faithful (m : Machine) (k i c : Nat) :
    c ∈ costs m k i ↔ ∃ w, w.length = k ∧ follow m i w = some c := by
  induction k generalizing i c with
  | zero =>
    simp [costs,follow]
    intro;exact eq_comm
  | succ k ih =>
    rw [costs,join,List.mem_flatMap]
    constructor
    · rintro ⟨e,he,h⟩
      obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨w,hw,q⟩ := (ih _ _).mp hv
      exact ⟨a::w,by simp [hw],by simp [follow,ha,q]⟩
    rintro ⟨_|⟨a,w⟩,len,eq⟩
    · simp at len
    cases h : (choices m i)[a]? with
    | none => simp [follow,h] at eq
    | some e =>
      cases q : follow m e.1 w with
      | none => simp [follow,h,q] at eq
      | some v =>
        simp [follow,h,q] at eq
        exact ⟨e,List.mem_iff_getElem?.mpr ⟨a,h⟩,
          List.mem_map.mpr ⟨v,(ih _ _).mpr ⟨w,by simpa using len,q⟩,eq⟩⟩

-- A reference records a shared state and an additive cost offset.
-- Block zero is always empty. Dead arcs can be omitted from signatures.
abbrev Refs := List Edge
def ref (r : Refs) (i : Nat) := r.getD i (0,0)
def view (r : Refs) (f : Nat → List Nat) (i : Nat) :=
  pay (ref r i).2 (f (ref r i).1)

def adjust (c : Nat) (e : Edge) : Edge := (e.1,c+e.2)

def project (r : Refs) (row : Row) :=
  row.filterMap fun e =>
    let to := ref r e.1
    if to.1 = 0 then none else some (adjust e.2 to)

structure Layer where
  ids : Refs
  rows : List Row

def Layer.read (l : Layer) (i : Nat) := l.rows.getD i []

def Layer.check (l : Layer) (m : Machine) (r : Refs) :=
  decide (l.ids.length = m.length ∧ l.read 0 = []) &&
  (List.range m.length).all fun i =>
    let a := ref l.ids i
    (project r (choices m i)).isPerm ((l.read a.1).map (adjust a.2))

private theorem joined {f g : Nat → List Nat} (h : ∀ i, (f i).Perm (g i)) (row : Row) :
    (join f row).Perm (join g row) := by
  induction row with
  | nil => exact List.Perm.refl _
  | cons e xs ih => exact ((h e.1).map (e.2 + ·)).append ih

private theorem projected (f : Nat → List Nat) (dead : f 0 = []) (r : Refs) (row : Row) :
    join (view r f) row = join f (project r row) := by
  induction row with
  | nil => rfl
  | cons e xs ih =>
    by_cases h : (ref r e.1).1 = 0 <;>
      simp [project,join] at ih <;>
      simp [view,project,join,pay,h,dead,adjust,List.map_map,Function.comp_def,Nat.add_assoc] at ih ⊢ <;>
      exact ih

private theorem shifted (f : Nat → List Nat) (row : Row) (c : Nat) :
    join f (row.map (adjust c)) = pay c (join f row) := by
  induction row with
  | nil => rfl
  | cons e xs ih =>
    simp [join,pay,adjust,List.map_map,Function.comp_def,Nat.add_assoc] at ih ⊢
    exact ih

def terminal (m : Machine) : Refs := m.map fun x => (if x.1 then 1 else 0,0)
def ids (m : Machine) : List Layer → Refs
  | [] => terminal m
  | l::_ => l.ids

def check (m : Machine) : List Layer → Bool
  | [] => true
  | l::ls => l.check m (ids m ls) && check m ls

def shared : List Layer → Nat → List Nat
  | [], i => if i = 1 then [0] else []
  | l::ls, i => join (shared ls) (l.read i)

private theorem local_check {l : Layer} {m : Machine} {r : Refs}
    (h : l.check m r) (i : Nat) :
    (project r (choices m i)).Perm ((l.read (ref l.ids i).1).map (adjust (ref l.ids i).2)) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨len,zero⟩ := of_decide_eq_true a
  by_cases hi : i < m.length
  · exact List.isPerm_iff.mp (List.all_eq_true.mp b i (List.mem_range.mpr hi))
  simp [choices,ref,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : m.length ≤ i),
    List.getElem?_eq_none (by omega : l.ids.length ≤ i),zero,project]

/-- Every accepting path cost is preserved with multiplicity. -/
theorem equivalent {m : Machine} {ls : List Layer} (ok : check m ls) :
    shared ls 0 = [] ∧ ∀ i, (costs m ls.length i).Perm (view (ids m ls) (shared ls) i) := by
  induction ls with
  | nil =>
    refine ⟨rfl,fun i => ?_⟩
    simp only [costs,List.length_nil,view,ref,ids,terminal,accept,
      List.getD_eq_getElem?_getD,List.getElem?_map]
    cases m[i]? with
    | none => exact List.Perm.refl _
    | some p => obtain ⟨b,w⟩ := p;cases b <;> exact List.Perm.refl _
  | cons l ls ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨dead,prev⟩ := ih t
    have empty := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2
    refine ⟨by rw [shared,empty];rfl,fun i => ?_⟩
    rw [List.length_cons,costs]
    apply (joined prev _).trans
    rw [projected _ dead]
    have perm := (local_check h i).flatMap_right (fun e => pay e.2 (shared ls e.1))
    apply perm.trans
    unfold view
    rw [ids,shared,← shifted]
    exact List.Perm.refl _

-- Count and bounds are folded together. The original transition indices
-- of both extrema are checked separately, including acceptance.
abbrev Stats := Nat × Nat × Nat
def noneLeft : Stats := (0,0,0)
def add (a b : Stats) : Stats :=
  if a.1 = 0 then b else if b.1 = 0 then a else
    (a.1+b.1, min a.2.1 b.2.1, max a.2.2 b.2.2)
def inc (c : Nat) (a : Stats) : Stats :=
  if a.1 = 0 then noneLeft else (a.1,c+a.2.1,c+a.2.2)
def foldRow (f : Nat → Stats) : Row → Stats
  | [] => noneLeft
  | e::es => add (inc e.2 (f e.1)) (foldRow f es)

def table : List Layer → List Stats
  | [] => [noneLeft,(1,0,0)]
  | l::ls =>
    let t := table ls
    l.rows.map (foldRow (fun j => t.getD j noneLeft))

def result (m : Machine) (ls : List Layer) (i : Nat) :=
  let a := ref (ids m ls) i
  inc a.2 ((table ls).getD a.1 noneLeft)

def Sound (xs : List Nat) (a : Stats) :=
  xs.length = a.1 ∧ ∀ c ∈ xs, a.2.1 ≤ c ∧ c ≤ a.2.2

private theorem combine {x y : List Nat} {a b : Stats} (s : Sound x a) (t : Sound y b) :
    Sound (x++y) (add a b) := by
  obtain ⟨len,lo⟩ := s
  obtain ⟨len',hi⟩ := t
  unfold add
  split
  · rw [show x = [] from List.length_eq_zero_iff.mp (by omega),List.nil_append]
    exact ⟨len',hi⟩
  split
  · rw [show y = [] from List.length_eq_zero_iff.mp (by omega),List.append_nil]
    exact ⟨len,lo⟩
  refine ⟨by simp [len,len'],fun c hc => ?_⟩
  rcases List.mem_append.mp hc with u | v
  · have := lo c u;dsimp;omega
  · have := hi c v;dsimp;omega

private theorem increase {xs : List Nat} {a : Stats} (h : Sound xs a) (c : Nat) :
    Sound (pay c xs) (inc c a) := by
  obtain ⟨len,ok⟩ := h
  unfold inc
  split
  · rw [show xs = [] from List.length_eq_zero_iff.mp (by omega)]
    simp [Sound,pay,noneLeft]
  refine ⟨by simp [pay,len],fun v hv => ?_⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  have := ok u hu
  dsimp;omega

private theorem row_sound {f : Nat → List Nat} {g : Nat → Stats}
    (h : ∀ i, Sound (f i) (g i)) (row : Row) : Sound (join f row) (foldRow g row) := by
  induction row with
  | nil => simp [Sound,join,foldRow,noneLeft]
  | cons e xs ih => exact combine (increase (h _) _) ih

private theorem table_sound (ls : List Layer) (i : Nat) :
    Sound (shared ls i) ((table ls).getD i noneLeft) := by
  induction ls generalizing i with
  | nil =>
    cases i with
    | zero => simp [Sound,table,shared,List.getD,noneLeft]
    | succ i => cases i <;> simp [Sound,table,shared,List.getD,noneLeft]
  | cons l ls ih =>
    simp only [shared,table,Layer.read,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases l.rows[i]? with
    | none => simp [Sound,join,noneLeft]
    | some row => exact row_sound ih row

theorem correct {m : Machine} {ls : List Layer} (ok : check m ls) (i : Nat) :
    Sound (costs m ls.length i) (result m ls i) := by
  have p := (equivalent ok).2 i
  have a : Sound (view (ids m ls) (shared ls) i) (result m ls i) :=
    increase (table_sound _ _) _
  exact ⟨p.length_eq.trans a.1,fun c h => a.2 c (p.mem_iff.mp h)⟩

def feasible (m : Machine) (k i : Nat) (w : List Nat) (c : Nat) :=
  w.length = k ∧ follow m i w = some c

theorem optimum {m : Machine} {ls : List Layer} {i k n lo hi : Nat} {u v : List Nat}
    (ok : check m ls) (depth : ls.length = k) (h : result m ls i = (n,lo,hi))
    (a : feasible m k i u lo) (b : feasible m k i v hi) :
    (costs m k i).length = n ∧ feasible m k i u lo ∧ feasible m k i v hi ∧
    ∀ w c, feasible m k i w c → lo ≤ c ∧ c ≤ hi := by
  have ans := correct ok i
  rw [depth,h] at ans
  exact ⟨ans.1,a,b,fun w c hw => ans.2 c ((faithful _ _ _ _).mpr ⟨w,hw⟩)⟩

theorem impossible {m : Machine} {ls : List Layer} {i k : Nat}
    (ok : check m ls) (depth : ls.length = k) (h : result m ls i = noneLeft) :
    costs m k i = [] ∧ ∀ w c, ¬ feasible m k i w c := by
  have ans := correct ok i
  rw [depth,h] at ans
  have nil : costs m k i = [] := List.length_eq_zero_iff.mp ans.1
  refine ⟨nil,fun w c hw => ?_⟩
  have := (faithful m k i c).mpr ⟨w,hw⟩
  simp [nil] at this

def valid (m : Machine) (start : Nat) :=
  decide (start < m.length) &&
  m.all (fun s => s.2.all (fun e => decide (e.1 < m.length)))

-- Equal blocks have identical cost distributions after accounting for
-- the two offsets. Equality of the number of paths alone would be weaker.
theorem state_equivalence {m : Machine} {ls : List Layer} (ok : check m ls)
    (i j : Nat) (same : (ref (ids m ls) i).1 = (ref (ids m ls) j).1) :
    (pay (ref (ids m ls) j).2 (costs m ls.length i)).Perm
      (pay (ref (ids m ls) i).2 (costs m ls.length j)) := by
  have a := (equivalent ok).2
  apply ((a i).map _).trans
  apply List.Perm.trans _ ((a j).map _).symm
  simp only [pay,view,List.map_map,Function.comp_def,same]
  simp only [Nat.add_left_comm]
  exact List.Perm.refl _

/-- Lexicographic rank in the original machine. At each position count
    all accepting completions through earlier choices before descending. -/
def ordinal (m : Machine) (i : Nat) : List Nat → Nat
  | [] => 0
  | a::w =>
    (join (costs m w.length) ((choices m i).take a)).length +
      ordinal m ((choices m i).getD a (0,0)).1 w

def rank (m : Machine) : List Layer → Nat → List Nat → Nat
  | _::ls, i, a::w =>
    (foldRow (result m ls) ((choices m i).take a)).1 +
      rank m ls ((choices m i).getD a (0,0)).1 w
  | _, _, _ => 0

theorem indexed {m : Machine} {ls : List Layer} (ok : check m ls)
    (i : Nat) (w : List Nat) (len : w.length = ls.length) :
    ordinal m i w = rank m ls i w := by
  induction ls generalizing i w with
  | nil => cases w <;> simp_all [ordinal,rank]
  | cons l ls ih =>
    cases w with
    | nil => simp at len
    | cons a w =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      have valid := (Bool.and_eq_true_iff.mp ok).2
      rw [ordinal,rank,len,ih valid _ _ len,(row_sound (correct valid) _).1]

theorem ordered {m : Machine} {i c : Nat} {w : List Nat} (ok : follow m i w = some c) :
    (costs m w.length i)[ordinal m i w]? = some c := by
  induction w generalizing i c with
  | nil =>
    simp [follow] at ok
    simp [costs,ordinal,ok.1,← ok.2]
  | cons a w ih =>
    cases h : (choices m i)[a]? with
    | none => simp [follow,h] at ok
    | some e =>
      cases q : follow m e.1 w with
      | none => simp [follow,h,q] at ok
      | some v =>
        simp [follow,h,q] at ok
        have item := ih q
        obtain ⟨index,eq⟩ := List.getElem?_eq_some_iff.mp h
        have decomp : choices m i = (choices m i).take a ++ (e::(choices m i).drop (a+1)) := by
          rw [← eq,← List.drop_eq_getElem_cons index,List.take_append_drop]
        rw [List.length_cons,costs,ordinal,List.getD_eq_getElem?_getD,h]
        change (join _ _)[(join _ _).length + ordinal m e.1 w]? = _
        conv => lhs; lhs; arg 2; rw [decomp]
        unfold join
        rw [List.flatMap_append,List.getElem?_append_right (Nat.le_add_right _ _)]
        rw [Nat.add_sub_cancel_left,List.flatMap_cons]
        have lt := (List.getElem?_eq_some_iff.mp item).choose
        rw [List.getElem?_append_left (by simpa [pay] using lt),pay,List.getElem?_map,item]
        simp [ok]

end Problema.Compression
