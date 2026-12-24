import Problema.Reading
import Problema.LinearSystem
import Problema.Subspace
import Problema.Spectrum
import Problema.Factors
import Problema.PolynomialRoot
import Problema.Matrix
import Problema.Polynomial
import Problema.Equation
import Problema.PolySystem
import Problema.Radical
import Problema.Group
import Problema.Ring
import Problema.Field
import Problema.Symmetry
import Problema.TrigIdentity
import Problema.Divisors
import Problema.Nonlinear
import Problema.Summation
import Problema.Recurrence
import Problema.Generating
import Problema.CountingSieve
/-!
The dictionary for algebra. Each family has one entry, named after the word
that starts its rules, and one reader for the words of its questions.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-! ### Linear systems -/

def linsolveQuery (n : Nat) : Data → Option LinearSystem.Query
  | e!["rank"] => some .rank
  | e!["nullity"] => some .nullity
  | e!["consistent"] => some .consistent
  | e!["determined"] => some .determined
  | e!["isfree", i] => do some (.isFree (← below n i))
  | e!["solution", i] => do some (.solution (← below n i))
  | e!["particular", i] => do some (.particular (← below n i))
  | e!["specified", i, v] => do some (.specified (← below n i) (← column w!"values" v))
  | e!["kernel", j, i] => do some (.kernel (← below n j) (← below n i))
  | _ => none

def linsolve : Items → Option Values
  | i![n, e!["equations" | rows] | qs] => do
    let n ← nat n
    some (LinearSystem.reading n (← each (column w!"equation") rows)
      (← each (linsolveQuery n) qs))
  | _ => none

/-! ### Subspaces -/

def vector (n : Nat) (v : Data) : Option Values :=
  (column w!"vector" v).bind fun xs => if xs.length = n then some xs else none

def subspacesQuery (n m : Nat) : Data → Option (Subspace.Query n)
  | e!["dimension"] => some .dimension
  | e!["independent"] => some .independent
  | e!["basis", k, i] => do some (.basis (← below m k) (← place n i))
  | e!["contains", v] => do some (.contains (← vector n v))
  | e!["perpendicular", v] => do some (.perpendicular (← vector n v))
  | e!["distancesq", v] => do some (.distancesq (← vector n v))
  | e!["project", v, i] => do some (.project (← vector n v) (← place n i))
  | e!["residual", v, i] => do some (.residual (← vector n v) (← place n i))
  | _ => none

def subspaces : Items → Option Values
  | i![e!["span", n | vs] | qs] => do
    let n ← nat n
    let vs ← each (vector n) vs
    some (Subspace.reading n vs (← each (subspacesQuery n vs.length) qs))
  | _ => none

/-! ### Spectra of matrices with two rows -/

def spectrumQuery : Data → Option Spectrum.Query
  | e!["eigenvalues"] => some .eigenvalues
  | e!["eigenpair", t, x, y] => do
    some (.eigenpair (← fraction t) (← fraction x) (← fraction y))
  | e!["eigenvector", t, i] => do some (.eigenvector (← fraction t) (← place 2 i))
  | e!["diagonalizable"] => some .diagonalizable
  | e!["diagonal", i] => do some (.diagonal (← place 2 i))
  | e!["basis", i, j] => do some (.basis (← place 2 i) (← place 2 j))
  | e!["projector", t, i, j] => do
    some (.projector (← fraction t) (← place 2 i) (← place 2 j))
  | _ => none

def spectrum : Items → Option Values
  | i![e!["matrix", a, b] | qs] => do
    some (Spectrum.reading [← column w!"row" a, ← column w!"row" b] (← each spectrumQuery qs))
  | _ => none

/-! ### Factors and roots of a polynomial -/

def factorsQuery : Data → Option Factors.Query
  | e!["quotient", d, i] => do some (.quotient (← column w!"values" d) (← nat i))
  | e!["remainder", d, i] => do some (.remainder (← column w!"values" d) (← nat i))
  | e!["divisible", d] => do some (.divisible (← column w!"values" d))
  | e!["residue", x] => do some (.residue (← fraction x))
  | e!["multiplicity", x] => do some (.multiplicity (← fraction x))
  | e!["reconstruct" | ds] => do some (.reconstruct (← each (column w!"values") ds))
  | _ => none

def factors : Items → Option Values
  | i![p | qs] => do some (Factors.reading (← column w!"values" p) (← each factorsQuery qs))
  | _ => none

def polyrootsQuery : Data → Option PolynomialRoot.Query
  | e!["rational", p] => do some (.rational, ← column w!"values" p)
  | e!["integral", p] => do some (.integral, ← column w!"values" p)
  | e!["infinite", p] => do some (.infinite, ← column w!"values" p)
  | _ => none

def polyroots (qs : Items) : Option Values := do
  some (PolynomialRoot.reading (← each polyrootsQuery qs))

/-! ### Matrices -/

/-- A matrix with its numbers of rows and columns. -/
structure Shaped where
  rows : Nat
  columns : Nat
  value : Matrix.Expr rows columns

/-- Combine two matrices of the same shape. -/
def Shaped.join (f : {m n : Nat} → Matrix.Expr m n → Matrix.Expr m n → Matrix.Expr m n)
    (a b : Shaped) : Option Shaped :=
  if h : b.rows = a.rows ∧ b.columns = a.columns then
    some ⟨a.rows, a.columns, f a.value (h.1 ▸ h.2 ▸ b.value)⟩
  else none

def Shaped.mul (a b : Shaped) : Option Shaped :=
  if h : b.rows = a.columns then some ⟨a.rows, b.columns, .mul a.value (h ▸ b.value)⟩ else none

/-- A square matrix. -/
def Shaped.square (a : Shaped) : Option ((n : Nat) × Matrix.Expr n n) :=
  if h : a.columns = a.rows then some ⟨a.rows, h ▸ a.value⟩ else none

def matrix : Data → Option Shaped
  | e!["matrix" | rows] => do
    let rows ← each (column w!"row") rows
    let first ← rows.head?
    if rows.all (·.length = first.length) then
      some ⟨rows.length, first.length, .literal rows.length first.length rows⟩ else none
  | e!["identity", n] => do let n ← nat n; some ⟨n, n, .unit n⟩
  | e!["scale", c, a] => do
    let a ← matrix a; some ⟨a.rows, a.columns, .scale (← fraction c) a.value⟩
  | e!["transpose", a] => do let a ← matrix a; some ⟨a.columns, a.rows, .transpose a.value⟩
  | e!["inverse", a] => do
    let ⟨n, a⟩ ← (← matrix a).square
    if h : n ≤ 3 then some ⟨n, n, .inverse a h⟩ else none
  | e!["power", a, k] => do
    let ⟨n, a⟩ ← (← matrix a).square; some ⟨n, n, .power a (← nat k)⟩
  | e!["add", a, b] => do (← matrix a).join .add (← matrix b)
  | e!["sub", a, b] => do (← matrix a).join .sub (← matrix b)
  | e!["mul", a, b] => do (← matrix a).mul (← matrix b)
  | _ => none
termination_by structural d => d

def matricesQuery : Data → Option Matrix.Query
  | e!["entries", a] => do some (.entries (← matrix a).value)
  | e!["entry", a, i, j] => do
    let a ← matrix a; some (.entry a.value (← place a.rows i) (← place a.columns j))
  | e!["trace", a] => do let ⟨_, a⟩ ← (← matrix a).square; some (.trace a)
  | e!["determinant", a] => do
    let ⟨n, a⟩ ← (← matrix a).square
    if h : n ≤ 3 then some (.determinant a h) else none
  | _ => none

def matrices (qs : Items) : Option Values := do
  some (Matrix.reading (← each matricesQuery qs))

/-! ### Polynomials in d variables -/

/-- One exponent for each variable. -/
def exponents (d : Nat) (ks : Items) : Option (Polynomial.Key d) := do
  let ks ← each nat ks
  if h : ks.length = d then some ⟨ks, h⟩ else none

def polynomialExpr (d : Nat) : Data → Option (Option (Polynomial.Expr d))
  | e!["monomial" | ks] => do some (some (.monomial (← exponents d ks)))
  | e!["mul", a, b] => do
    let a ← polynomialExpr d a; let b ← polynomialExpr d b
    some (a.bind fun u => b.map fun v => .mul u v)
  | e!["sub", a, b] => do
    let a ← polynomialExpr d a; let b ← polynomialExpr d b
    some (a.bind fun u => b.map fun v => .sub u v)
  | e!["add", a, b] => do
    let a ← polynomialExpr d a; let b ← polynomialExpr d b
    some (a.bind fun u => b.map fun v => .add u v)
  | e!["pow", a, k] => do
    let a ← polynomialExpr d a; let k ← nat k
    some (a.map fun u => .pow u k)
  | e!["neg", a] => do
    let a ← polynomialExpr d a
    some (a.map fun u => .mul (.const (-1)) u)
  | x => (fraction x).map fun c => c.map .const
termination_by structural x => x

def polynomialQuery (d : Nat) : Data → Option (Polynomial.Query d)
  | e!["evaluate" | xs] => do some (.evaluate (← each fraction xs))
  | e!["identity", q] => do some (.identity (← polynomialExpr d q))
  | e!["coefficient" | ks] => do some (.coefficient (← exponents d ks))
  | e!["coefficients"] => some .coefficients
  | _ => none

def polynomial : Items → Option Values
  | i![d, p | qs] => do
    let d ← nat d
    some (Polynomial.reading d (← polynomialExpr d p) (← each (polynomialQuery d) qs))
  | _ => none

/-! ### Equations between quotients of polynomials -/

def quotients (l r : Data) : Option (Equation.Equality (Option Rat)) :=
  match l, r with
  | e!["over", a, b], e!["over", c, d] => do
    some ⟨← column w!"values" a, ← column w!"values" b,
      ← column w!"values" c, ← column w!"values" d⟩
  | _, _ => none

def equationsQuery : Data → Option Equation.Query
  | e!["rational", l, r] => do some (.rational, ← quotients l r)
  | e!["integral", l, r] => do some (.integral, ← quotients l r)
  | e!["infinite", l, r] => do some (.infinite, ← quotients l r)
  | _ => none

def equations (qs : Items) : Option Values := do
  some (Equation.reading (← each equationsQuery qs))

/-! ### Triangular polynomial systems -/

/-- One term: a coefficient and the exponents of the earlier variables. -/
def sparseTerm : Data → Option (Option Rat × List Nat)
  | e!["term", c | ks] => do some (← fraction c, ← each nat ks)
  | _ => none

def sparse : Data → Option PolySystem.Sparse
  | e!["sparse" | ts] => each sparseTerm ts
  | c => do some [(← fraction c, [])]

def monic : Data → Option (List PolySystem.Sparse)
  | e!["monic" | cs] => each sparse cs
  | _ => none

def polysys : Items → Option Values
  | i![e!["triangular" | rows], e!["zeros" | zs], target] => do
    some (PolySystem.reading
      (PolySystem.input (← each monic rows) (← each sparse zs) (← sparse target)))
  | _ => none

/-! ### Numbers with one square root -/

def radical : Data → Option Radical.Expr
  | e!["surd", x, y] => do some (.surd (← fraction x) (← fraction y))
  | e!["add", a, b] => do some (.add (← radical a) (← radical b))
  | e!["sub", a, b] => do some (.sub (← radical a) (← radical b))
  | e!["mul", a, b] => do some (.mul (← radical a) (← radical b))
  | e!["conjugate", a] => do some (.conjugate (← radical a))
  | e!["power", a, k] => do some (.power (← radical a) (← nat k))
  | _ => none
termination_by structural d => d

def radicalsQuery : Data → Option Radical.Query
  | e!["sign", a] => do some (.sign (← radical a))
  | e!["compare", a, b] => do some (.compare (← radical a) (← radical b))
  | e!["value", a] => do some (.value (← radical a))
  | e!["constant", a] => do some (.constant (← radical a))
  | e!["coefficient", a] => do some (.coefficient (← radical a))
  | e!["trace", a] => do some (.trace (← radical a))
  | e!["norm", a] => do some (.norm (← radical a))
  | _ => none

def radicals : Items → Option Values
  | i![d | qs] => do some (Radical.reading (← fraction d) (← each radicalsQuery qs))
  | _ => none

/-! ### Finite groups, rings and fields, given by their tables -/

/-- A multiplication table and its size. -/
def cayley : Data → Option ((n : Nat) × Group.Op n)
  | e!["cayley" | rows] => do some ⟨rows.length, ← square rows.length rows⟩
  | _ => none

def morphism (n : Nat) (r : Group.Request) (t f : Data) : Option (Group.Query n) := do
  let ⟨m, t⟩ ← cayley t
  some (.morphism r m t (Group.mapping (← column w!"map" f)))

def finitegroupsQuery (n : Nat) : Data → Option (Group.Query n)
  | e!["isgroup"] => some .isgroup
  | e!["identity"] => some .unit
  | e!["abelian"] => some .abelian
  | e!["center"] => some .center
  | e!["generated", a] => do some (.generated (Group.elements (← column w!"elements" a)))
  | e!["generatedsize", a] => do some (.generatedsize (Group.elements (← column w!"elements" a)))
  | e!["subgroup", a] => do some (.subgroup (Group.elements (← column w!"elements" a)))
  | e!["image", t, f] => morphism n .image t f
  | e!["kernel", t, f] => morphism n .kernel t f
  | e!["homomorphism", t, f] => morphism n .homomorphism t f
  | _ => none

def finitegroups : Items → Option Values
  | i![g | qs] => do
    let ⟨n, g⟩ ← cayley g
    some (Group.reading n g (← each (finitegroupsQuery n) qs))
  | _ => none

def ringExpr : Data → Option Ring.Expr
  | e!["indeterminate"] => some .indeterminate
  | e!["label", q] => do some (.label (← fraction q))
  | e!["plus", a, b] => do some (.plus (← ringExpr a) (← ringExpr b))
  | e!["times", a, b] => do some (.times (← ringExpr a) (← ringExpr b))
  | _ => none
termination_by structural d => d

def ringsQuery : Data → Option Ring.Query
  | e!["isring"] => some .isRing
  | e!["ideal"] => some .ideal
  | e!["order"] => some .order
  | e!["units"] => some .units
  | e!["coset", x] => do some (.coset (← fraction x))
  | e!["roots", p, q] => do some (.roots (← ringExpr p) (← ringExpr q))
  | _ => none

def rings : Items → Option Values
  | i![e!["ring", z, o, e!["addition" | add], e!["multiplication" | mul]], s | qs] => do
    let n := add.length
    let ids ← labels n w!"subset" s
    let member ← entries (n := n) ((List.range n).map fun k => decide (k ∈ ids))
    some (Ring.reading n ⟨← place n z, ← place n o, ← square n add, ← square n mul⟩ member
      (← each ringsQuery qs))
  | _ => none

/-- Addition or multiplication in a field with n elements, one row after the other. -/
def cells (n tag : Nat) (t : Data) : Option (Fin n → Fin n → Fin n) := do
  let xs ← places n tag t
  if xs.length = n * n then entries (← (split n xs).mapM fun r => entries r) else none

/-- A field, its size and its tables. The elements 0 and 1 are zero and one. -/
def field : Data → Option ((n : Nat) × Field.Table n)
  | e!["field", n, plus, times] => do
    let n ← nat n
    if h : 1 < n then
      some ⟨n, ⟨0, by omega⟩, ⟨1, h⟩, ← cells n w!"plus" plus, ← cells n w!"times" times⟩
    else none
  | _ => none

def fieldExpr (n : Nat) : Data → Option (Field.Expr n)
  | e!["fadd", a, b] => do some (.apply .add (← fieldExpr n a) (← fieldExpr n b))
  | e!["fsub", a, b] => do some (.apply .sub (← fieldExpr n a) (← fieldExpr n b))
  | e!["fmul", a, b] => do some (.apply .mul (← fieldExpr n a) (← fieldExpr n b))
  | e!["fdiv", a, b] => do some (.apply .div (← fieldExpr n a) (← fieldExpr n b))
  | e!["lift", g, u, a] => do
    let ⟨m, g⟩ ← field g
    some (.lift m g (← entries (← places n w!"map" u)) (← fieldExpr m a))
  | x => do some (.label (← fraction x))
termination_by structural x => x

def extensionsQuery (n : Nat) : Data → Option (Field.Query n)
  | e!["value", a] => do some (.value (← fieldExpr n a))
  | e!["isfield"] => some .field
  | e!["embedding", g, u] => do
    let ⟨m, g⟩ ← field g
    some (.embedding m g (← entries (← places n w!"map" u)))
  | e!["subfield", s] => do
    let ids ← labels n w!"points" s
    some (.subfield fun x => decide (x.val ∈ ids))
  | _ => none

def extensions : Items → Option Values
  | i![f | qs] => do
    let ⟨n, f⟩ ← field f
    some (Field.reading n f (← each (extensionsQuery n) qs))
  | _ => none

/-! ### Colorings of a ring up to symmetry -/

def symmetryQuery : Data → Option Symmetry.Query
  | e!["necklaces", n, k] => do some (.ring .necklaces (← nat n) (← fraction k))
  | e!["bracelets", n, k] => do some (.ring .bracelets (← nat n) (← fraction k))
  | e!["add", a, b] => do some (.add (← symmetryQuery a) (← symmetryQuery b))
  | e!["mul", a, b] => do some (.mul (← symmetryQuery a) (← symmetryQuery b))
  | _ => none
termination_by structural d => d

def symmetry (qs : Items) : Option Values := do
  some (Symmetry.reading (← each symmetryQuery qs))

/-! ### Trigonometric polynomials in n angles -/

/-- One integer multiple for each angle. -/
def frequencies (n : Nat) (ks : Items) : Option (TrigIdentity.Key n) := do
  let ks ← each int ks
  if h : ks.length = n then some ⟨ks, h⟩ else none

def trigpolyExpr (n : Nat) : Data → Option (Option (TrigIdentity.Expr n))
  | e!["cos" | ks] => do some (some (.cos (← frequencies n ks)))
  | e!["sin" | ks] => do some (some (.sin (← frequencies n ks)))
  | e!["mul", a, b] => do
    let a ← trigpolyExpr n a; let b ← trigpolyExpr n b
    some (a.bind fun u => b.map fun v => .mul u v)
  | e!["add", a, b] => do
    let a ← trigpolyExpr n a; let b ← trigpolyExpr n b
    some (a.bind fun u => b.map fun v => .add u v)
  | e!["sub", a, b] => do
    let a ← trigpolyExpr n a; let b ← trigpolyExpr n b
    some (a.bind fun u => b.map fun v => .sub u v)
  | e!["neg", a] => do
    let a ← trigpolyExpr n a
    some (a.map .neg)
  | e!["pow", a, k] => do
    let a ← trigpolyExpr n a; let k ← nat k
    some (a.map fun u => .pow u k)
  | x => (fraction x).map fun c => c.map .const
termination_by structural x => x

def trigpolyQuery (n : Nat) : Data → Option (TrigIdentity.Query n)
  | e!["evaluate" | cs] => do some (.evaluate (← each (column w!"circle") cs))
  | e!["identity", q] => do some (.identity (← trigpolyExpr n q))
  | e!["offset", q] => do some (.offset (← trigpolyExpr n q))
  | _ => none

def trigpoly : Items → Option Values
  | i![n, p | qs] => do
    let n ← nat n
    some (TrigIdentity.reading n (← trigpolyExpr n p) (← each (trigpolyQuery n) qs))
  | _ => none

/-! ### Divisibility -/

def divisorsExpr : Data → Option Divisors.Expr
  | e!["gcd", a, b] => do some (.binary .gcd (← divisorsExpr a) (← divisorsExpr b))
  | e!["lcm", a, b] => do some (.binary .lcm (← divisorsExpr a) (← divisorsExpr b))
  | e!["divides", a, b] => do some (.binary .divides (← divisorsExpr a) (← divisorsExpr b))
  | e!["coprime", a, b] => do some (.binary .coprime (← divisorsExpr a) (← divisorsExpr b))
  | e!["exactdiv", a, b] => do some (.binary .exactdiv (← divisorsExpr a) (← divisorsExpr b))
  | x => do some (.scalar (← fraction x))
termination_by structural x => x

def divisorsQuery : Data → Option Divisors.Query
  | e!["commondivisors", a, n | xs] => do
    some (.within .divisor (← divisorsExpr a) (← nat n) (← each divisorsExpr xs))
  | e!["commonmultiples", a, n | xs] => do
    some (.within .multiple (← divisorsExpr a) (← nat n) (← each divisorsExpr xs))
  | x => do some (.value (← divisorsExpr x))

def divisors (qs : Items) : Option Values := do
  some (Divisors.reading (← each divisorsQuery qs))

/-! ### Conics cut by lines -/

def level : Data → Option Values
  | e!["line", a, b] => each fraction i![a, b]
  | e!["split", a, b, c] => each fraction i![a, b, c]
  | _ => none

def nonlinearQuery : Data → Option Nonlinear.Query
  | e!["pairs"] => some .pairs
  | e!["infinite"] => some .infinite
  | e!["contains", x, y] => do some (.contains (← fraction x) (← fraction y))
  | e!["project", a, b, c] => do
    some (.project (← fraction a) (← fraction b) (← fraction c))
  | _ => none

def nonlinear : Items → Option Values
  | i![l, e!["equations" | rows] | qs] => do
    some (Nonlinear.reading (← level l) (← each (column w!"conic") rows)
      (← each nonlinearQuery qs))
  | _ => none

/-! ### Finite sums -/

def sequence : Data → Option (Option Summation.Series)
  | e!["powers", x, d, p] => do
    some (Summation.grid (← fraction x) (← fraction d) (some 1) (← column w!"values" p))
  | e!["geometric", q, x, d, p] => do
    some (Summation.grid (← fraction x) (← fraction d) (← fraction q) (← column w!"values" p))
  | e!["delta", s] => do some (Summation.delta (← sequence s))
  | e!["add", a, b] => do some (Summation.add (← sequence a) (← sequence b))
  | e!["sub", a, b] => do some (Summation.sub (← sequence a) (← sequence b))
  | _ => none
termination_by structural d => d

def summationQuery : Data → Option Summation.Query
  | e!["sum", n, s] => do some (← nat n, ← sequence s)
  | _ => none

def summation (qs : Items) : Option Values := do
  some (Summation.reading (← each summationQuery qs))

/-! ### Linear recurrences -/

def recurrenceQuery : Data → Option Recurrence.Query
  | e!["at", t, r] => do some (← nat t, ← column w!"affine" r)
  | _ => none

def recurrence : Items → Option Values
  | i![start, e!["step" | rows] | qs] => do
    some (Recurrence.reading (← column w!"initial" start) (← each (column w!"affine") rows)
      (← each recurrenceQuery qs))
  | _ => none

/-! ### Power series -/

def series : Data → Option Generating.Expr
  | e!["series" | cs] => do some (.series (← each fraction cs))
  | e!["pow", a, k] => do some (.pow (← series a) (← nat k))
  | e!["add", a, b] => do some (.combine (fun x y => x + y) (← series a) (← series b))
  | e!["sub", a, b] => do some (.combine (fun x y => x - y) (← series a) (← series b))
  | e!["mul", a, b] => do some (.mul (← series a) (← series b))
  | e!["div", a, b] => do some (.div (← series a) (← series b))
  | _ => none
termination_by structural d => d

def generating : Items → Option Values
  | i![f, e!["coefficients" | is]] => do
    some (Generating.reading (← series f) (← each nat is))
  | _ => none

/-! ### Words and injections that hit a number of groups -/

def countingQuery : Data → Option Counting.Query
  | e!["words", n, t] => do some ⟨.words, ← nat n, ← fraction t⟩
  | e!["injections", n, t] => do some ⟨.injections, ← nat n, ← fraction t⟩
  | _ => none

def counting : Items → Option Values
  | i![m, e!["groups" | gs] | qs] => do
    some (Counting.reading (← fraction m) (← each (column w!"labels") gs)
      (← each countingQuery qs))
  | _ => none

end Problema.Reading
