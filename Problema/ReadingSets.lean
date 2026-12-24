import Problema.Reading
import Problema.Sets
import Problema.Graph
import Problema.Network
import Problema.Coloring
import Problema.Arrangement
/-!
The dictionary for Boolean assignments, sets and relations. A row holds one bit
for each name, or one bit for each possible member of each set.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters] {R : Type}

/-! ### Conditions -/

def all : List (R → Bool) → R → Bool
  | [], _ => true
  | [a], r => a r
  | a :: b :: as, r => bif a r then all (b :: as) r else false

def any : List (R → Bool) → R → Bool
  | [], _ => false
  | [a], r => a r
  | a :: b :: as, r => bif a r then true else any (b :: as) r

/-- Both conditions hold, or neither of them. -/
def same (a b : R → Bool) (r : R) : Bool :=
  let t := b r; bif a r then t else (bif t then false else true)

/-- Exactly one of the conditions holds. -/
def differ (a b : R → Bool) (r : R) : Bool :=
  let t := b r; bif a r then (bif t then false else true) else t

/-- A comparison of two given numbers. -/
def fixed : Data → Option (R → Bool)
  | e!["le", a, b] => do let a ← int a; let b ← int b; some fun _ => decide (a ≤ b)
  | e!["lt", a, b] => do let a ← int a; let b ← int b; some fun _ => decide (a < b)
  | e!["ge", a, b] => do let a ← int a; let b ← int b; some fun _ => decide (a ≥ b)
  | e!["gt", a, b] => do let a ← int a; let b ← int b; some fun _ => decide (a > b)
  | _ => none

mutual
/-- A condition on a row. `atom` reads the parts that have no connective. -/
def condition (atom : Data → Option (R → Bool)) : Data → Option (R → Bool)
  | .bool b => some fun _ => b
  | e!["and", a, b | xs] => do
    some (all ((← condition atom a) :: (← condition atom b) :: (← conditions atom xs)))
  | e!["or", a, b | xs] => do
    some (any ((← condition atom a) :: (← condition atom b) :: (← conditions atom xs)))
  | e!["not", a] => do
    let a ← condition atom a; some fun r => bif a r then false else true
  | e!["implies", a, b] => do
    let a ← condition atom a; let b ← condition atom b
    some fun r => bif a r then b r else true
  | e!["if", c, a, b] => do
    let c ← condition atom c; let a ← condition atom a; let b ← condition atom b
    some fun r => bif c r then a r else b r
  | e!["iff", a, b] => do some (same (← condition atom a) (← condition atom b))
  | e!["xor", a, b] => do some (differ (← condition atom a) (← condition atom b))
  | e!["eq", a, b] =>
    atom e!["eq", a, b] <|> do some (same (← condition atom a) (← condition atom b))
  | e!["ne", a, b] =>
    atom e!["ne", a, b] <|> do some (differ (← condition atom a) (← condition atom b))
  | x => atom x <|> fixed x
termination_by structural x => x
def conditions (atom : Data → Option (R → Bool)) : Items → Option (List (R → Bool))
  | .nil => some []
  | .cons x xs => do some ((← condition atom x) :: (← conditions atom xs))
termination_by structural x => x
end

/-! ### Boolean assignments -/

/-- The place of a name in a list of names. -/
def position (n : Nat) : List Nat → Option Nat
  | [] => none
  | m :: ms => if n = m then some 0 else (position n ms).map (· + 1)

/-- The bit with a name. The first name has the highest number. -/
def bit (n : Nat) (names : List Nat) : Data → Option (Logic.Bits n → Bool)
  | e!["var", .word v] =>
    (position v names).map fun i r => Logic.fill n r Logic.blank (n - 1 - i)
  | _ => none

/-- The sum of the weights of the bits that are set. -/
def weight : (n : Nat) → List Int → Logic.Bits n → Int
  | n + 1, w :: ws, r => (bif r.1 then w else 0) + weight n ws r.2
  | _, _, _ => 0

/-! ### Sets and relations -/

/-- The same number, truth value or word. -/
def identical : Data → Data → Bool
  | .int a, .int b => decide (a = b)
  | .bool a, .bool b => a == b
  | .word a, .word b => Nat.beq a b
  | _, _ => false

/-- The place of a member in its universe. -/
def find (x : Data) : (xs : List Data) → Option (Fin xs.length)
  | [] => none
  | y :: ys => if identical x y then some ⟨0, Nat.succ_pos _⟩ else (find x ys).map Fin.succ

/-- The universes by their names, with their members in order. -/
abbrev Universes := List (Nat × List Data)

def members (us : Universes) (u : Nat) : List Data := (us.lookup u).getD []

/-- The universe of the rows and the universe of the columns. A set has one column. -/
abbrev Axes := Nat × Option Nat

abbrev rows (us : Universes) (a : Axes) : Nat := (members us a.1).length
abbrev columns (us : Universes) (a : Axes) : Nat :=
  match a.2 with
  | none => 1
  | some v => (members us v).length

/-- The cells of a set or a relation: for each member or pair whether it belongs to it. -/
abbrev Cells (us : Universes) (a : Axes) := Sets.Grid (rows us a) (columns us a)

/-- A set or relation that depends on a row. -/
structure Table (us : Universes) (R : Type) where
  axes : Axes
  value : R → Cells us axes

variable {us : Universes}

/-- The same table over the axes a. -/
def Table.as (a : Axes) (t : Table us R) : Option (R → Cells us a) :=
  if h : t.axes = a then some (h ▸ t.value) else none

/-- The name of a universe. -/
def named (us : Universes) : Data → Option Nat
  | .word u => (us.lookup u).map fun _ => u
  | _ => none

/-- One universe for a set, two for a relation. -/
def axes (us : Universes) : Items → Option Axes
  | i![u] => do some (← named us u, none)
  | i![u, v] => do some (← named us u, some (← named us v))
  | _ => none

/-- The cell of a member, or of a pair. -/
def spot (us : Universes) : (a : Axes) → Items → Option (Fin (rows us a) × Fin (columns us a))
  | (u, none), i![x] => do some (← find x (members us u), (0 : Fin 1))
  | (u, some v), i![x, y] => do some (← find x (members us u), ← find y (members us v))
  | _, _ => none

/-- A table with exactly the listed cells. -/
def listed (a : Axes) (cells : List (Fin (rows us a) × Fin (columns us a))) : Table us R :=
  let pairs : List (Nat × Nat) := cells.map fun c => (c.1.val, c.2.val)
  ⟨a, fun _ i j => decide ((i.val, j.val) ∈ pairs)⟩

/-- Arcs with their universe of names, the universe of their ends, and both ends of each arc. -/
structure Arcs (us : Universes) where
  arcs : Nat
  ends : Nat
  value : Network.Arcs (members us arcs).length (members us ends).length

def arcs (us : Universes) : Data → Option (Arcs us)
  | e!["arcs", e, v | pairs] => do
    let e ← named us e; let v ← named us v
    let ends ← each (fun
      | e!["pair", s, t] => do some (← find s (members us v), ← find t (members us v))
      | _ => none) pairs
    some ⟨e, v, ← entries ends⟩
  | _ => none

/-- A set or a relation. `names` has the chosen ones. -/
def table (us : Universes) (names : List (Nat × Table us R)) : Data → Option (Table us R)
  | e!["var", .word v] => names.lookup v
  | e!["set", u | xs] => do
    let a := (← named us u, none)
    some (listed a (← each (fun x => spot us a i![x]) xs))
  | e!["relation", u, v | xs] => do
    let a := (← named us u, some (← named us v))
    some (listed a (← each (fun | e!["pair", x, y] => spot us a i![x, y] | _ => none) xs))
  | e!["empty" | us'] => do some ⟨← axes us us', fun _ _ _ => false⟩
  | e!["full" | us'] => do some ⟨← axes us us', fun _ _ _ => true⟩
  | e!["union", x, y] => do
    let a ← table us names x; let b ← (← table us names y).as a.axes
    some ⟨a.axes, fun r => Sets.union (a.value r) (b r)⟩
  | e!["intersection", x, y] => do
    let a ← table us names x; let b ← (← table us names y).as a.axes
    some ⟨a.axes, fun r => Sets.inter (a.value r) (b r)⟩
  | e!["difference", x, y] => do
    let a ← table us names x; let b ← (← table us names y).as a.axes
    some ⟨a.axes, fun r => Sets.diff (a.value r) (b r)⟩
  | e!["complement", x] => do
    let a ← table us names x
    some ⟨a.axes, fun r => Sets.compl (a.value r)⟩
  | e!["product", x, y] => do
    let x ← table us names x; let y ← table us names y
    let a ← x.as (x.axes.1, none); let b ← y.as (y.axes.1, none)
    some ⟨(x.axes.1, some y.axes.1), fun r => Sets.product (a r) (b r)⟩
  | e!["compose", x, y] => do
    let x ← table us names x; let y ← table us names y
    let a ← x.as (x.axes.1, some y.axes.1)
    some ⟨(x.axes.1, y.axes.2), fun r => Sets.compose (a r) (y.value r)⟩
  | e!["inverse", x] => do
    let x ← table us names x; let v ← x.axes.2; let a ← x.as (x.axes.1, some v)
    some ⟨(v, some x.axes.1), fun r => Sets.inverse (a r)⟩
  | e!["project", x] => do
    let a ← table us names x
    some ⟨(a.axes.1, none), fun r => Sets.project (a.value r)⟩
  | e!["row", x, k] => do
    let x ← table us names x; let v ← x.axes.2; let a ← x.as (x.axes.1, some v)
    let i ← find k (members us x.axes.1)
    some ⟨(v, none), fun r => Sets.row (a r) i⟩
  | e!["paths", x] => do
    let x ← table us names x; let a ← x.as (x.axes.1, some x.axes.1)
    some ⟨(x.axes.1, some x.axes.1), fun r => Graph.paths (a r)⟩
  | e!["crossing", x, g] => do
    let g ← arcs us g; let a ← (← table us names x).as (g.ends, none)
    some ⟨(g.arcs, none), fun r => Network.crossing (a r) g.value⟩
  | _ => none
termination_by structural x => x

/-- A graph on one universe. -/
def graph (us : Universes) (names : List (Nat × Table us R)) (x : Data) :
    Option ((u : Nat) × (R → Cells us (u, some u))) := do
  let x ← table us names x
  some ⟨x.axes.1, ← x.as (x.axes.1, some x.axes.1)⟩

/-- How many members a table has, compared with a number. -/
def sized (us : Universes) (names : List (Nat × Table us R)) (test : Int → Int → Bool)
    (x k : Data) : Option (R → Bool) := do
  let a ← table us names x; let k ← int k
  some fun r => Sets.checkSize (fun t => test (Int.ofNat t) k) (Sets.entries (a.value r)) 0

/-- Units on arcs that leave s and arrive at t. Each unit has a column of its own. -/
def flow (us : Universes) (names : List (Nat × Table us R)) (f g s t : Data)
    (amount : Option Int) : Option (R → Bool) := do
  let g ← arcs us g; let f ← table us names f; let units ← f.as (g.arcs, f.axes.2)
  let s ← find s (members us g.ends); let t ← find t (members us g.ends)
  some fun r => Network.flow (units r) g.value s t amount

/-- A condition on sets and relations without connectives. -/
def relation (us : Universes) (names : List (Nat × Table us R)) : Data → Option (R → Bool)
  | e!["member", x | entry] => do
    let a ← table us names x; let c ← spot us a.axes entry
    some fun r => a.value r c.1 c.2
  | e!["eq", x, y] => do
    let a ← table us names x; let b ← (← table us names y).as a.axes
    some fun r => Sets.equal (a.value r) (b r)
  | e!["ne", x, y] => do
    let a ← table us names x; let b ← (← table us names y).as a.axes
    some fun r => bif Sets.equal (a.value r) (b r) then false else true
  | e!["subset", x, y] => do
    let a ← table us names x; let b ← (← table us names y).as a.axes
    some fun r => Sets.subset (a.value r) (b r)
  | e!["disjoint", x, y] => do
    let a ← table us names x; let b ← (← table us names y).as a.axes
    some fun r => Sets.disjoint (a.value r) (b r)
  | e!["exactly", x, k] => sized us names (fun t k => decide (t = k)) x k
  | e!["atleast", x, k] => sized us names (fun t k => decide (t ≥ k)) x k
  | e!["atmost", x, k] => sized us names (fun t k => decide (t ≤ k)) x k
  | e!["function", x] => do
    let a ← table us names x
    some fun r => Coloring.total (a.value r)
  | e!["coloring", x, g] => do
    let a ← table us names x; let g ← (← table us names g).as (a.axes.1, some a.axes.1)
    some fun r => Coloring.check (a.value r) (g r)
  | e!["permutation", x] => do
    let a ← table us names x
    some fun r => Arrangement.check (a.value r) fun _ => 1
  | e!["arrange", x | counts] => do
    let a ← table us names x; let counts ← entries (← each int counts)
    some fun r => Arrangement.check (a.value r) counts
  | e!["matching", x] => do
    let a ← table us names x
    some fun r => Network.matching (a.value r)
  | e!["path", x, g] => do
    let ⟨u, g⟩ ← graph us names g
    let x ← table us names x; let a ← x.as (x.axes.1, some u)
    some fun r => Graph.path (a r) (g r)
  | e!["connected", g] => do
    let ⟨_, g⟩ ← graph us names g; some fun r => Graph.connected (g r)
  | e!["acyclic", g] => do
    let ⟨_, g⟩ ← graph us names g; some fun r => Graph.acyclic (g r)
  | e!["tree", g] => do
    let ⟨_, g⟩ ← graph us names g; some fun r => Graph.tree (g r)
  | e!["flow", f, g, s, t] => flow us names f g s t none
  | e!["flow", f, g, s, t, q] => do flow us names f g s t (some (← int q))
  | e!["cut", x, s, t] => do
    let x ← table us names x; let a ← x.as (x.axes.1, none)
    let s ← find s (members us x.axes.1); let t ← find t (members us x.axes.1)
    some fun r => Network.cut (a r) s t
  | _ => none

/-- The declared universes. -/
def universes : Fields → Option Universes
  | .nil => some []
  | .cons u (.list xs) fs => do some ((u, ← each some xs) :: (← universes fs))
  | _ => none

/-- A declared set: its name and its universes. -/
def declaration (us : Universes) : Data → Option (Nat × Axes)
  | .list (.cons (.word n) xs) => do some (n, ← axes us xs)
  | _ => none

/-- The numbers of rows and columns of the declared sets. -/
def schema (us : Universes) (ds : List (Nat × Axes)) : Sets.Schema :=
  ds.map fun d => (rows us d.2, columns us d.2)

/-- The chosen sets by their names. -/
def chosen (us : Universes) :
    (ds : List (Nat × Axes)) → (R → Sets.Values (schema us ds)) → List (Nat × Table us R)
  | [], _ => []
  | d :: ds, f => (d.1, ⟨d.2, fun r => (f r).1⟩) :: chosen us ds fun r => (f r).2

/-- The memberships of all chosen sets, one after the other. -/
def memberships : List (Nat × Table us R) → R → List Bool
  | [], _ => []
  | t :: ts, r => Sets.entries (t.2.value r) ++ memberships ts r

/-- One weight for each membership. `cells` gives each its own weight. -/
def weights : List (Nat × Table us R) → Items → Option (List Int)
  | [], .nil => some []
  | t :: ts, .cons w ws => do
    let size := rows us t.2.axes * columns us t.2.axes
    let w ← match w with
      | e!["cells" | xs] => (each int xs).bind fun xs => if xs.length = size then some xs else none
      | w => (int w).map (List.replicate size)
    some (w ++ (← weights ts ws))
  | _, _ => none

/-- Weight 1 for the members of one set. -/
def selected (n : Nat) : List (Nat × Table us R) → List Int
  | [] => []
  | t :: ts =>
    List.replicate (rows us t.2.axes * columns us t.2.axes) (if n = t.1 then 1 else 0) ++
      selected n ts

/-- The size of a set, or the sum of the weights of the members. -/
def objective (names : List (Nat × Table us R)) : Data → Option (R → Int)
  | e!["size", e!["var", .word n]] => do
    let _ ← names.lookup n
    some fun r => Sets.dot (memberships names r) (selected n names)
  | e!["weights" | ws] => do
    let ws ← weights names ws
    some fun r => Sets.dot (memberships names r) ws
  | _ => none

end Problema.Reading
