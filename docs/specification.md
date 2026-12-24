# Problema specification

The mathematics of questions, promises and certificates, with proofs.

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md)

**Abstract.** A mathematical contract describes the question's promises and the
candidate's response condition. Publishing a generated solution introduces a third
obligation, fidelity of the translation into that contract. A solver can prove the
correct answer to a different question. We require evidence for all three judgments.

## 1. Semantics

Fix a foundation and its interpretation. In the reference system the foundation is Lean's
dependent type theory. A problem over an answer sort $A$ consists of

$$P = (C : \mathrm{Prop},\ R : A \to \mathrm{Prop}).$$

Parameters are ordinary function arguments. They may determine the answer sort itself.
The public problem fixes both obligations. A submission provides an answer $a:A$
and proofs of $C$ and $R(a)$. An accepted pair has type `Certified P a`.
A predicate describes even a solution space too large to list. A proof problem can take
a proposition as the answer sort, so that supplying the answer entails proving it.

### Visible information

Let $W$ be a space of possible interpretations, $G(w)$ the visible givens,
$H(w)$ the promises, and $T(w,a)$ the response condition. The elaboration in
[`Model.spec`](../Problema/Core.lean) is

$$C = (\exists w, G(w)) \land (\forall w, G(w) \to H(w)),$$
$$R(a) = \forall w, G(w) \to T(w,a).$$

Here consistency means an inhabitant of the stated model, relative to the foundation.
A response is uniform across admissible worlds. If it may depend on observations, give
it a function type and apply it to those observations in $T$. A hidden construction
seed contributes no extra premise. An empty set of solutions can be a valid answer.
An empty space of admissible worlds makes $C$ false. These are different quantifiers.

**Contract theorem.** A certified answer has at least one admissible world. In every
admissible world the promises and the response condition both hold.

*Proof.* Project the existential from the first proof. Apply its universal half and
the second proof to the same arbitrary world and witness of $G$. Pair the results.
The kernel checks this argument as `release_sound`, without additional axioms.
Conversely these conclusions separate into the two required proofs by projection.

**Representation theorem.** For any definable $A,C,R$, take $W$ to be the one-point
type, $G$ identically true, $H$ constantly $C$, and $T(w,a)=R(a)$. Substitution gives
an equivalent contract. See `represent`. This is relative to what the foundation can
state. It gives no automatic interpretation of informal text.

### Fidelity of a translation

For the executable fragments, [`Meaning X A`](../Problema/Fidelity.lean) records a
domain restriction on assignments of type $X$, a rule on $X$ and a typed question
with answers in $A$. Missing domain restrictions mean all of $X$. The question
stores its role, including the direction and original objective for optimization
or the pointwise claim for a universal proof. Its application to the feasible
predicate produces a mathematical contract.

Let $S$ be the reference meaning, $T$ the compiled meaning and $P$ the actual
contract checked by the solution verifier. The judgment `Faithful S T P` requires
equality of the domain restrictions, rules and questions, and equality of
`T.problem` with $P$. The equalities concern whole functions, before taking a
count, selecting an optimum or quantifying over feasible assignments. Equal
counts can conceal different sets. Identical optimizers can conceal different
cost functions. Even a constant objective retains its direction.

**Release theorem.** From `Released S T P a` one obtains `Certified S.problem a`.
The first three equalities give $S=T$ by record equality (`Faithful.agree`).
Applying `Meaning.problem` and composing with the fourth equality gives
`S.problem = P` (`Faithful.transfer`). Transporting the coherence and validity
proofs along this equality proves the result (`release_faithful`). The same
equality transports proofs of negation.

The verifier enforces this contract per instance.

1. [Controlled wording](../src/language.rs) must parse to the original typed data and
   print back identically. An optional separately supplied statement fixes the
   exact wording expected by the reader.
2. The [reference translation](../src/reference.rs) uses the parsed wording, directly
   interprets integer constraints and binds finite coordinates by pattern.
   The primary translation uses `Expr.holds` or tuple projections. Both use the
   public data grammar. The reference receives no answer or search result.
3. Lean checks the four equalities by definitional equality with the assignment
   still arbitrary. Nanoda rechecks the exported terms. A mathematically
   equivalent rewrite can fail this conservative check.
4. [Comparison](../src/diagnostics.rs) searches the union of finite products or integer
   boundary points and their neighbors. It proves the exact observed difference.
   Rule differences require a point in both domains. Claims and costs require
   feasibility under both readings. Failure to find a point is inconclusive.
5. [Mutation tests](../src/tests.rs) replace the primary translation with
   plausible incorrect ones, including a different rule with the same count.
   These regression tests supply evidence about the checker, independent of the
   proof obligations on each release.

### Reading of the texts

Fidelity relates the reference meaning to the compiled goal. A second theorem
relates the reference meaning to the texts that a reader sees. Every certificate
that checks fidelity, as `generate` and `verify` do by default, proves

```lean
theorem stated : Stated Topic.domains "<JSON>" "<English>" reference := by stated
```

with the problem as compact JSON and its controlled wording as string literals.
[`Stated`](../Problema/Stated.lean) says that three functions written in Lean
agree on them:

1. [`Json.read`](../Problema/Text.lean) reads the JSON text into data, and
   [`Statement.ofJson`](../Problema/Question.lean) turns the data into a
   statement: what the unknowns range over, the rule and the request.
2. [`Wording.read`](../Problema/Wording.lean) reads the English text into the
   same statement.
3. The [dictionary](../Problema/Meaning.lean) gives that statement the meaning
   `reference`, the one that `faithful` compares with the compiled goal.

Each reader refuses a text unless it is, letter by letter, what the writer
prints for what was read. Reading undoes writing for all data
(`Json.read_write`) and for every statement that has a wording
(`Wording.read_write`): its rule uses known shapes, its names are words of
letters, and a family has its opening line. So such a question has a text, and a
text has at most one meaning. The kernel does not run the readers. It runs fast
writers from [`Problema.Print`](../Problema/Print.lean) and compares letters,
and `read_json` and `read_wording` turn that comparison into a reading. For a
text with letters beyond ASCII, such as a name in another script or the opening
line of `fieldsolve` and `ringpoly`, the kernel runs both readers instead
(`Stated.read`), which is slower. The tactic `stated` only builds the
term. Lean's kernel and Nanoda check every equation, so a changed number, a
swapped operator, a wrong opening line or a different JSON object fails in Lean
([test](../src/tests.rs)). The kernel reports an `application type mismatch`, or
the tactic finds no reading of the text.

The theorem names one topic of the dictionary, so a certificate exports only
the entry it uses. Topics have distinct words, so `Stated.json_meaning` and
`Stated.english_meaning` give the same meaning in the whole dictionary,
`Problema.meaning`. `released`, `refused` for a refutation and `rebutted` for a
counterexample conjoin `stated` with the rest of the contract.

Two things stay outside the proof. The words must mean what the dictionary says:
a person checks this once by reading the `Reading` files. A program must show
the reader the same characters as the literals in the theorem.

Not covered yet: a family without a topic, such as one added after this
dictionary, is certified as before, and its status says `UNPROVED wording`. So
does a proof for all values of a parameter (`family --symbolic`). Lean does not
read the text of the answer.

### Coverage

For the reference feasible predicate $F$, [`Coverage`](../Problema/Family.lean)
has two cases. A report of `some x` proves $F(x)$. A report of `none` proves
$\neg\exists x, F(x)$. The absence of a witness from a search is insufficient.
The joint release theorem emitted for a concrete answer conjoins `Released`
with this coverage judgment. Refutations carry their own coverage judgment.

For $\forall x, F(x)\to C(x)$, empty coverage implies the claim is vacuously
true. The optional strict publication policy requires an inhabited report.
Ordinary mathematical validity is unchanged. For example, an empty set still
has cardinality zero. A nonempty set can also fail a promise of uniqueness
or attainment of an optimum.

For a finite guard $B$ under enclosing conditions $G_1,\ldots,G_k$, [the
audit](../src/diagnostics.rs) constructs two questions with feasible predicates
$F\land G_1\land\cdots\land G_k\land B$ and
$F\land G_1\land\cdots\land G_k\land\neg B$. The consequent of an
implication inherits the positive guard. The two arms of a conditional
inherit the corresponding truth value. Named probes conjoin a user-specified
test with $F$. Each derived specification undergoes the ordinary fidelity and
coverage checks. The selection and labeling of probes are Rust operations.
Reachability alone says nothing about whether a condition changes an answer.

### Universal families

Let $t$ be a tuple of integer parameters. Write $S_t$ for the reference
reading, $T_t$ for the compiled meaning, $P_t$ for its actual contract,
$w_t$ for optional coverage evidence and $r_t$ for an optional answer.
Define `Resolved P (some a)` to mean `Certified P a`, and `Resolved P none`
to mean $\neg P.\mathrm{coherent}$. An unchecked or timed-out result supplies
neither proof.

For each template question [the symbolic compiler](../src/family.rs) emits a Lean
function `evaluate` and five general theorems universally quantified over $t$.

| Theorem | Conclusion for arbitrary parameters |
|---|---|
| `faithful` | `Faithful S T P`, including the question role and exact target |
| `coverage` | `Coverage T.feasible w` |
| `resolved` | `Resolved P r` |
| `verified` | `Coverage S.feasible w ∧ Resolved S.problem r` |
| `covered` | Both outputs are present exactly when the reference has a feasible assignment and keeps its promise |

*Proof.* The evaluator carries a decision for `Ask.one T.feasible` and a
decision for $P$. The first supplies coverage by projection or refutation.
The second supplies the response judgment. Transport both along the fidelity
equalities (`family_checked`). Split on each optional output. A witness proves
existence and a successful answer proves coherence. The two absent cases
provide their respective negations (`covered_iff`). All statements hold
before specializing any parameter. No assumption of universal feasibility
or universal solvability enters the proof.

For upper-bound questions, `criterion` additionally characterizes the parameters
that pass both tests. For $x^2=n$ and bound $b$, put
$k=\lfloor\sqrt{\max(n,0)}\rfloor$. The condition is $k^2=n\land k\le b$,
since $k$ is then the greatest root. For linear constraints the normalized
band must have a finite upper endpoint $h$ satisfying the band and $h\le b$.
The proofs are `IntSpace.square_upper` and `IntSpace.band_upper`.
For unions, `Region.upper` requires an attained maximum at most $b$.
This also excludes the empty set even though its upper bound holds vacuously.
For general quadratics, `Quadratic.upper` excludes the zero polynomial
and requires a nonempty filtered root list with every value below or equal
to the bound. The analogous `Power.upper` test excludes the identity
$x^0=1$ and checks every exact power root.

The [finite evaluator](../Problema/Family.lean) uses complete, duplicate-free
domains. It derives counts from list lengths and folds over candidates for an
optimum, with a proof of membership and minimality. The [integer evaluator](../Problema/IntegerFamily.lean)
normalizes linear constraints to endpoints and reasons directly about
intervals, rays and the whole line. For squares it proves the floor-root
bounds and tests at most two distinct candidates. An outer absent result
means a false promise. A present result containing an absent count represents
infinity.

These are universal correctness proofs for the generated Lean functions.
The sample grid has separate concrete certificates, including for alternative
answers or tied optima. The templates, parameter binding, controlled grammar
and choice of generated statements remain subject to review. A symbolic
proof gives no general running-time guarantee for evaluating a finite product.

## 2. What is minimal?

For a fixed translation, at fixed response sort and candidate, the two mathematical judgments can realize any two
propositions. Take $A$ to be the one-point type and make $R$ constant. Even reporting
only coherence and *joint acceptance* requires distinguishing three outcomes.

| Coherent | Accepted | Example for the candidate 3 |
|---|---|---|
| No | No | Find the unique integer root of $x^2=9$ |
| Yes | No | Find an integer root of $x^2=4$ |
| Yes | Yes | Find an integer root of $x^2=9$ |

Any Boolean encoding identifies two rows. A decoder for at least one column must
then be wrong. Two bits suffice when the truths are known. See `independent` and
`one_bit_impossible`. This is a lower bound on semantic information. One tagged
predicate could encode both obligations. No absolute count of syntax tokens follows.

For a separate vocabulary result, fix first-order logic with equality and count only
nonlogical symbols. [ZFC uses membership alone](https://plato.stanford.edu/entries/set-theory/).
With zero such symbols, [pure equality is decidable](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math260_2012WS/Apr27_Aisenberg.pdf).
An effective reduction of arithmetic truth to validity in that empty signature would
decide halting. Thus one symbol is minimal for this particular comparison. This
metatheoretic observation is separate from the Lean development.

## 3. Question operators

Write $F$ for a public predicate. These operators in [`Ask`](../Problema/Core.lean)
construct the obligations. A submission cannot set its own acceptance criterion.

| Question | Coherence obligation | Validity obligation |
|---|---|---|
| One | $\exists x, F(x)$ | $F(a)$ |
| Unique | Exactly one satisfying value exists | $F(a)$ |
| All | True | $\forall x, S(x) \leftrightarrow F(x)$ |
| Optimize | An optimum is attained | Feasibility and global optimality |
| Count | True | A bijection from a finite index type or an injection from the naturals into the set |
| Classify | True | The stated predicate for the selected class |
| Prove | The asserted claim holds | A proof of that claim |

For total questions, coherence follows from the well-formed fixed-domain question.
There is no promise that an answer has been found. For a finite count, the indexing
function is injective and its range is exactly $F$. For infinity, the image of the
injection is only required to lie inside $F$. For an upper bound on an empty set
the universal statement is vacuously true, as the question makes no existence promise.
The proof question assumes the claim is true. A decision question would instead
admit either a proof or a refutation as its answer.

**Composition.** Reindex a problem by a decoding map, or pair two problems and conjoin
their obligations. Certification commutes with both operations by projection and
pairing (`via_iff`, `both_iff`). In particular, a different representation is admissible
when it decodes to a correct answer. Reindexing alone makes no surjectivity guarantee.

### Progress under fixed proof rules

[`Progress`](../Problema/Progress.lean) represents legal completion costs by
a predicate on natural numbers. `Distance` uses optimization. `Saves p q g`
means that for every cost $n$ admitted by $p$, some cost $m$ admitted by
$q$ satisfies $m+g\le n$. Savings are signed, compose by addition and
transfer impossibility backwards. Given only the existence of an old
completion, `Saves.realized` certifies the difference between the two
minima is at least $g$ without taking either cost as input.

`Via` adds entry and continuation costs at a common state. The comparison
holds for every assignment of undisclosed continuations exactly when it
holds at each state. Necessity follows by allowing only that state to
finish at cost zero. For finite nonempty tables of certified entry minima,
`guarantee` returns the smallest old minus new price. Negating the reverse
guarantee gives the sharp upper bound. Applications must justify that the
decomposition accounts for every permitted route and that matched states
allow exactly the same remaining work.

`Direction` minimizes worst-case extra cost over finite tables of entry
prices, proposed observations and deterministic responses. Every method
must reach every listed state. A test partitions the states and charges a
fixed fee. Its observation must agree with a state on a globally optimal
completion, including any tie. `informed` converts that evidence to a
signed comparison. The ranking alone supplies neither an observation nor
a way to discover it.

## 4. Executable fragments

### Finite sets and relations

For each pair of finite dimensions $(m,n)$ a [grid](../Problema/Sets.lean)
is a function $\mathrm{Fin}(m)\to\mathrm{Fin}(n)\to\mathrm{Bool}$.
A set uses one column. An assignment is a product of grids. The codec
for an empty product has exactly one value. Prepending one Boolean
preserves both inverse laws. Induction over columns, rows and variables
therefore gives both inverse laws for the entire layout. In particular
`Sets.count_iff` equates the counts of assignments and encoded bit vectors
for any constraint. Empty axes require no dummy bits.

The [independent reading](../src/logic/sets/reading.rs) applies grid operations
to decoded assignments. A literal lookup includes a proof that the index
names the requested member. Union, intersection, difference, complement,
subset and equality are pointwise. Projection is existential quantification
over the second axis. Composition of $R$ and $S$ accepts $(x,z)$ exactly
when some $y$ satisfies $R(x,y)\land S(y,z)$. Repeated witnesses give a
single true result. `checkSize_eq` relates the cardinality recursion to
counting true cells. A weighted sum with unit coefficients gives that
same count.

The [compiler](../src/logic/sets/circuit.rs) builds conditional gates in
row-major order. Cardinality states share the same suffix and accumulated
count. The [equality tactic](../Problema/SetProof.lean) asks the Lean kernel
to check definitional equality of the independent reading and the circuit.
It emits an ordinary reflexivity proof that Lean and Nanoda check again.
The symbolic proof keeps the evaluator folded during elaboration so that
proving a general decision contract does not run the entire search.

A definition maps $x$ to $(f(x),x)$ and enforces equality of every cell
of the added table with the expression $f(x)$. Dropping that table inverts
the extension on feasible rows. This bijection preserves assignments even
when $f$ itself is a many-to-one projection. The original variables remain
in the assignment. The question-specific proof checks the objective or
claim after decoding and removing the defined fields.

### Certified counting reformulations

The [planner](../src/logic/sets/reform.rs) proposes a closed recipe, a smaller
predicate when available and a count. The proposed integer is untrusted.
For predicates $p,q$, the [plan](../Problema/Reformulation.lean) supplies a
`Reduction p q` and a proof of `Size q n`. The latter requires a list
without duplicates containing exactly the satisfying rows and having length
$n$. It lives in Prop. Checking the resulting number evaluates the arithmetic
recursion without constructing that list. A compiler error in a concrete
plan must still pass two predicate equalities, one on the original bit
layout and one on the independently read reduced layout. `counted` states
the exact cardinality of **both** predicates. Its dependencies are reported
even for a witness or a rejected uniqueness promise.

The [counting laws](../Problema/Counting.lean) require disjointness for sums,
containment for subtraction, and independent factors for products. A
coordinate change must recover every feasible row in both directions.
For a two-symbol word, retain the first symbol's positions and fill every
remaining position with the second. For other quotas, interleave identical
copies of each symbol by [choosing positions](../Problema/WordCount.lean).
The [matching proof](../Problema/MatchingCount.lean) splits on the first row.
The [DAG proof](../Problema/DagCount.lean) partitions by the first source,
subtracting intersections with earlier sources. In particular it counts
graphs, even if they admit several topological orders.

`Plan.run` accepts a finite codec for the reduced type. It uses the inverse
map for witnesses, the complete solution set, integer costs and Boolean
claims. The objective order, including ties, and the truth of every claim
are preserved by evaluating them on the restored row. `Plan.composable`
covers the eight typed roles and arbitrary subsequent reversible steps.
Counting and size classification use arithmetic directly. The full answer
is the inverse image of the reduced solutions under the forward map.
The CLI checks witnesses in the original coordinates and resolves uniqueness
from cardinality. For `all`, `answer.image` identifies the reduction in the
certificate. Its denotation is the image of the reduced predicate under
the inverse. The planner checks that the formula belongs to this input.

For [weighted quotas](../Problema/Prices.lean), subtract a price $t$ from
each selected option, minimize each item independently, then add $kt$
for the required $k$ selections. This lower bound certifies the submitted
row if it attains equality. Maximization negates costs first. Size claims
follow from the quota or one symbol per position. Other objectives and
claims can use a [finite table](../Problema/Residual.lean). Feasibility,
distinctness and equality with the proved cardinality establish completeness.
The inverse then transports the table to the original predicate. A failed
claim requires an original counterexample. Diagram search remains available
outside these rules.

For integer [arithmetic](../Problema/Arithmetic.lean), the `counted` target
concerns the original predicate directly. Proofs establish an interval
length, an unbounded ray, a complete list of integral roots by completing
the square, or a translated triangle count by induction. A blocked finite
listing instead proves equality with the flattened list and rejects duplicate
rows. All routes retain the original release checks.

### Permutations and arrangements

An [arrangement](../Problema/Arrangement.lean) maps $n$ positions to $k$
symbols. Its independent meaning counts each symbol in the sequence
of outputs. For a requested vector $q$, `Matches` requires each of
those counts to equal the corresponding integer in $q$. The theorem
`word_iff` proves equivalence to Lean's `List.Perm` for the multiplicities
of any source word. `permutation_iff` identifies the all-ones case with
injectivity and surjectivity.

Each position contributes one occurrence. The `balance` theorem proves
that checking the sum of all requested counts and checking every column
after the first suffices. This argument also covers an empty alphabet and
signed counts. The compiler checks the sum symbolically for parameters and
directly for constants. It restricts the total-function diagram one column
at a time. When a decision tests a single bit before both children,
`Logic.selectBit` proves that one ordered node implements that conditional.

The independent reading evaluates `Arrangement.check` on decoded grids.
`check_iff` proves that the accepted grids are exactly the encodings of
matching words. Applying the graph coloring count theorem to a graph
without edges proves `Arrangement.count_iff` under arbitrary extra
table constraints. Equal copies have no additional coordinates to permute.

### Flows, cuts and matchings

[Network](../Problema/Network.lean) uses labeled directed arcs and an
ordered set of unit positions on each arc. `initial_iff` characterizes
a row as a run of selected units followed by a run of unused units.
`unique` shows that equal quantities determine equal canonical tables.
A unary set has one unit per arc. Capacities can restrict the allowed
prefix on each row. This is a finite unary representation.

For each vertex the Rust circuit counts outgoing bits and complemented
incoming bits, subtracting the number of incoming positions.
`balance_iff` equates this to outflow minus inflow. A self-loop occurs
on both sides. `total_zero` proves that net flows sum to zero, so
`flow_iff` checks the value at the source and conservation away from
both terminals and derives the sink equation. A negative requested
value or coincident terminals yield no assignments.

`across_eq` sums net flows over a vertex set. Internal arcs cancel,
outgoing arcs contribute positively and incoming arcs negatively.
`cut_bound` bounds every feasible shipment by every directed separating
cut under the same pointwise capacities. `optimal` establishes both
optima given equal feasible values. It does not assert existence of a
tight pair under arbitrary additional constraints.

The matching test checks row and column cardinalities independently.
`Network.Test.correct` relates the executable checks, compositions and
claims to their mathematical statements. Every question then uses the
finite grid solver. The independent reading binds each endpoint to its
declared universe separately from the circuit compiler.

### Graph paths, connectivity and trees

[Graph.Walk](../Problema/Graph.lean) starts with an edge and permits
concatenation. Its length is unbounded. For a pivot $k$, Warshall's
algorithm replaces $R(i,j)$ with
$R(i,j) \lor (R(i,k) \land R(k,j))$ using only the preceding round.
The invariant preserves all edges, supplies a walk for every accepted pair
and closes the relation under concatenation at every processed pivot.
Once every vertex has been processed, induction on walks gives the converse.
`paths_iff` therefore covers all nonempty walks, including returns to the
source. No identity edges are inserted.

Strong connectivity requires all off-diagonal pairs. Directed acyclicity
requires an empty diagonal in the closure. For trees the reference uses
the finite edge-count characterization directly. A nonempty symmetric
loop-free connected relation on $n$ vertices must have exactly $2(n-1)$
true cells to qualify. A symmetric edge represents one undirected edge.

A simple path is an injective function from a nonempty ordered set of
positions to vertices, with an edge at each consecutive pair. The compiler
enforces distinctness by coloring the complete graph on the positions.
`path_iff` proves the grid check equivalent to that definition.
`Simple.walk` proves reachability between positions in increasing order.
`count_iff` transports exact path counts through the encoding under any
additional table predicate.

Graph tests may be combined with conjunction, negation and arbitrary
decidable side conditions on the same assignment. `Test.correct` checks
both constraints and claims against the direct definitions. The Rust
compiler and the grid reading build their conditions separately.
Reachability introduces no witness variables. The [design](../examples/graph-design.json)
adds the whole closure and one row as uniquely determined fields.

### Graph coloring

A graph has $v$ vertices and an adjacency relation $G$. A proper coloring
with $k$ labeled colors is a function $f : \mathrm{Fin}(v) \to \mathrm{Fin}(k)$
satisfying $G(i,j) \Rightarrow f(i) \ne f(j)$. The
[typed solver](../Problema/Standard.lean) enumerates functions by extending a
smaller assignment with one color. This gives one empty function for $v=0$
and no function when $v>0$ and $k=0$. Side conditions, costs and claims can
inspect the whole function.

The [encoding](../Problema/Coloring.lean) sets $A(i,c)$ exactly when $f(i)=c$.
`single_iff` characterizes a row by a unique selected color. Finite
choice by induction assembles the rows into a function. Two such rows
are disjoint exactly when their colors differ. Therefore `check_iff`
identifies the accepted tables with the images of proper colorings.
`paint_injective` prevents collisions. `count_iff` transports finite counts
in both directions with arbitrary additional table constraints, including
when there is no function into the palette.

The Rust compiler tracks zero and one selected bits per row suffix and
checks the outgoing edges of each vertex. The independent reading
applies `Coloring.total` or `Coloring.check` to decoded tables. Fidelity
checks the entire predicate and question. For a fixed graph each bit
assignment represents one table. Extra declared variables contribute to
multiplicity unless determined by the coloring.

### Propositional logic

For $n$ ordered bits, [the typed procedure](../Problema/Logic.lean) reads a
predicate in an environment populated by the assignment and false elsewhere.
Its reference solver splits on each bit. Induction proves agreement with the
predicate, exact membership of the accepted rows, absence of duplicates and
equality of their length to the sum of the accepting leaves. This is a total
procedure for all finite arities. Evaluating it can cost exponential time.

The [Rust solver](../src/logic/diagram.rs) shares identical subproblems and
collapses nodes with identical children. Each gate supplies a proof that
its reduced function agrees with the original on **every** environment
under the chosen coordinate order. For a conjunction the solver groups
connected sets of variables, retaining declaration order within each group.
It includes claim dependencies when forming these groups. Lean verifies
the permutation of conjuncts, both inverse laws for the bit mapping and
the correspondence between environments. Optimization also requires
equality of the weighted scores for every assignment. The public `all`
diagram keeps its original coordinate order.
The count at a node with $k$ remaining bits is the sum of the counts at
its two children with $k-1$ bits. A skipped bit uses the same child twice.
Consequently the cache key includes both the node and $k$. A terminal
accepting $k$ free bits contributes $2^k$. For optimization, each child
supplies a lower bound, adding the weight on the true branch. Negating
the objective handles maxima. A feasible row attaining the bound certifies
optimality. Entailment checks for zero models of the assumptions conjoined
with the negated claim, or supplies an actual counterexample.

For `all`, the verifier reconstructs the submitted graph separately and
checks equality with the proved function. The `diagram` rule reconstructs
proofs from the public input. The mathematical completeness theorem covers
the typed procedure. Each successful optimized run has its own replayed
proof. The theorem gives no guarantee that a diagram fits the operational
budgets or that a Rust search will finish.

A [two-choice encoding](../Problema/Encoding.lean) proves that decoding any
bit vector lands in scope, encoding after decoding is the identity and
decoding after encoding is the identity on the source scope. Each template
must also prove agreement of the source predicate and the generated rule
on decoded rows. A helper variable adds a defining equation with a unique
extension. Composition preserves the full solution bijection. The design
theorem checks the question role and transports objectives and claims
through the inverse map.

### Finite domains

A [`Domain A`](../Problema/Finite.lean) pairs a predicate $P$ on any Lean type
$A$ with a list $L$, a proof that $x$ belongs to $L$ exactly when $P(x)$
holds, and a proof that $L$ has no duplicates. The predicate specifies the
problem independently of enumeration order.

**Closure under composition.** A list of distinct values realizes membership.
An integer interval enumerates offsets from its lower endpoint. For a product,
enumerate each left value paired with every right value. Membership is the
conjunction of the two coordinate conditions. A repeated pair would require
either a repeated left value or a repeated right value within one block.
Filtering by any Boolean test preserves distinctness and conjoins the predicate
with the test. These are the proof fields of `ofList`, `interval`, `product`
and `restrict`. They apply at every nesting depth.

**Consequences.** A constrained domain of length $n$ gives an injection from
$\mathrm{Fin}\, n$ by list indexing, with image exactly the feasible set.
This proves `Ask.count`. Length one is equivalent to the uniqueness promise.
Matching the complete list proves `Ask.all`. Minimization checks feasibility
and compares the submitted cost with every feasible cost. Maximization
negates the objective. Universal claims check the predicate on every member.
A counterexample must satisfy the original constraints.

The JSON translation uses names in sorted order to form typed tuples. It
builds the public predicate from the coordinate conditions and the constraint.
Lean checks that the predicate of the composed enumeration agrees with this
definition. Only the public predicate appears in the question. Submitted
lists are canonicalized as sets before comparison. The generator cannot set
the search space or supply its own list as evidence of completeness.

### Integer constraints

**Affine constraints.** The domain is all integers. An atom $a x \le b$ with $a>0$
has upper endpoint $\lfloor b/a\rfloor$. For $a<0$, apply the positive case to $-x$
with coefficient $-a$ and negate the endpoint. For $a=0$ the constraint selects the
whole line or the empty set. Intersection takes the larger lower and smaller upper
endpoint. Translation moves finite endpoints, and reflection negates and exchanges them.
Missing endpoints express unboundedness. Inverted endpoints express emptiness.

**Exactness theorem.** For every expression and integer $x$, the normalized interval
contains $x$ if and only if the original expression holds at $x$. Structural induction
reduces the atom to Euclidean division and the constructors to the corresponding
endpoint operations. [`Expr.exact`](../Problema/Linear.lean) proves both directions.
The verifier recomputes normalization in Lean before replacing the predicate.

**Exact rational values.** A list of [terms](../Problema/Fractions.lean)
defines the set of rational numbers denoted by at least one entry.
Division requires a nonzero divisor $y$ and a result $z$ satisfying
$zy=x$. A guard requires two defined operands in the specified order
and a defined result. The theorem `Fraction.Term.correct` proves by
structural induction that evaluation yields exactly this relation.
`Fraction.exact` proves that discarding undefined results and repeated
values preserves the set. Every `Rat` carries a positive denominator and
a proof of coprimality with its numerator.

The Rust proposer uses integer arithmetic and gcd reduction. The second
reading of the decoded statement composes partial operations directly
on Lean rationals. A concrete proof checks the submitted numerator and
denominator as a reduced `Rat`. Both Lean and Nanoda check the proof.
For an upper-bound claim, `Fraction.upper_exact` requires a defined
bound for each feasible value. `Fraction.criterion` characterizes the
joint success of the claim and the coverage test.

For extrema the existing integer objective is the number of distinct
values strictly below a candidate. If $x<y$ and $x$ occurs, every value
below $x$ is below $y$ and $x$ contributes one more. Thus the rank
preserves strict order on the solution set. `Fraction.minimum` and
`Fraction.maximum` prove equivalence in both directions between optimal
rank and the corresponding rational extremum.

**Ratios, proportions and rates.** A proportion has the form
$(ax+b)/(cx+d)=r$ over the rationals. A missing coefficient or rate
makes the atom false. For defined inputs, [the reduction](../Problema/Ratios.lean)
keeps the original denominator restriction and proves equivalence to

$$cx\ne -d \quad\land\quad (a-rc)x=rd-b.$$

An affine equality can change from its default truth value only at its
single root when its slope is nonzero. A zero slope gives a constant
test. Conjunction and disjunction preserve this property on the union of
the candidate points. Lean filters that list to the points at which the
formula differs from its default and removes duplicates.
`Ratio.Formula.exact` proves that this finite set or its complement is
exactly the solution set. The [Rust solver](../src/ratios.rs) independently
combines finite sets and complements by union and intersection.

A finite answer uses rational rank for its integer objective. For a finite
exclusion list the floor objective suffices. Beyond the absolute floors of
the exclusions, arbitrarily large positive and negative integers are
feasible. They witness both failure of the extrema and an injection of the
naturals. `Ratio.Space.min_exact` and `Ratio.Space.max_exact` prove the two
objective encodings agree with actual rational extrema on these sets.
`Ratio.Formula.criterion` characterizes a nonempty solution set satisfying
the upper bound. Listings are checked by mutual inclusion and the correct
choice between included and excluded points.

**Several unknowns.** In `["ratios",formula,["observe",q]]` the numerators, denominators and the observed quantity $q$ are affine in a finite list of unknowns, sorted by name, and the answer set is $\{q(v) : v \text{ satisfies the formula}\}$. [The proof](../Problema/Proportions.lean) clears each denominator into an equation row, keeps the denominator as an excluded hyperplane and distributes conjunction over disjunction. On a branch with equations $E$ and denominators $p_1,\dots,p_k$, `LinearSystem.consistent_iff` decides whether $E$ has a solution, and its back solution gives one, $v_0$. A denominator that is constant on the solution set and vanishes at $v_0$ empties the branch. If $q$ is constant on the solution set, the image is $\{q(v_0)\}$. Otherwise elimination gives a direction $d$ with $q(d)=1$. A denominator with $\lambda_j=p_j(d)\ne0$ whose remainder $p_j-\lambda_j q$ is constant on the solution set removes the single value $q(v_0)-p_j(v_0)/\lambda_j$. Every other value is attained, by `Proportion.avoid`: finitely many affine hyperplanes, each missing one point of a set closed under lines, cannot cover it. The proof moves along the line through two points by $t=1+\sum_i r_i^2$, which is never a root $-r_i$ because $r^2+r+1>0$. `Proportion.cut_iff` and `Proportion.image_iff` state the image of one branch, `Proportion.union_iff` the union in the representation of `Ratio.Space`, and `Proportion.Problem.exact` that this space is exactly the answer set, so every existing ratio decision applies. The [Rust candidate](../src/ratios.rs) eliminates with exact fractions and combines branches with the same set algebra as one unknown.

**Finite probability events.** For a vector of nonnegative rational
weights, the [reference](../Problema/Probability.lean) sums the weights at
the selected indices. Let $m$ denote this sum. Given $G$ with $m(G)>0$,
the probability of $A$ is $m(A\cap G)/m(G)$. Omitting $G$ selects the
whole space. Independence compares the conditional joint probability with
the product of the two conditional marginal probabilities. Its indicator
is 1 for equality and 0 otherwise. A zero conditioning mass leaves that
query undefined. An undefined or negative weight invalidates the whole
space, including queries on other outcomes.

`Probability.mass_exact` proves that recursively accumulating mass by
shifting the event agrees with the indexed sum. The proofs establish
additivity for disjoint events, normalization and Bayes’ identity for
events of positive mass. `Probability.range` places every returned
value in the unit interval, including independence indicators.
`Probability.independent_iff` justifies the division-free test
$m(A\cap B\cap G)m(G)=m(A\cap G)m(B\cap G)$ for positive conditioning
mass. `Probability.exact` also checks the weight validation and agreement
for every list of queries. The [candidate solver](../src/probability.rs)
uses bit masks and integer cross products. The [second reading](../src/reference.rs)
translates the displayed events into predicates over indices, independently
of these masks. The fidelity proof rewrites the reading using the agreement
theorem. The finite rational procedure then handles distinct values, rank,
upper bounds and all eight judgments under composition.

**Population moments.** In [the reference](../Problema/Moments.lean),
each weight and each observation occupies a fixed position in a joint
finite space. All columns must have the same length. An undefined or
negative weight invalidates the space. A zero weight contributes zero
even when an observation is undefined. At positive weight both required
observations must exist. Without positive total mass the query has no
result. An undefined query leaves the other results intact.

For total weight $W$, the reference forms probabilities $w_i/W$ and
computes covariance as $E[(X-E[X])(Y-E[Y])]$. The engine pairs columns
recursively and computes $E[XY]-E[X]E[Y]$. The proofs establish alignment,
agreement of both normalization orders, linearity of expectation,
the covariance identity, symmetry and nonnegativity of every returned
variance. `Moment.exact` covers the entire query list. The [independent
reading](../src/reference.rs) binds the weights and the order of both columns
to the displayed question. The shared rational solver preserves the
distinct defined values and their order through all eight question types.

The [Rust candidate](../src/moments.rs) clears denominators separately in
each column. With integer weights $u_i$ totaling $T$ and observations
$a_i/d_x$ and $b_i/d_y$, its covariance numerator is
$T\sum_i u_i a_i b_i-(\sum_i u_i a_i)(\sum_i u_i b_i)$ with denominator
$T^2 d_x d_y$. The same calculation with identical columns gives population
variance. Lean and Nanoda verify the result independently of this shortcut.

**Weighted linear regression.** The [reference](../Problema/Regression.lean)
minimizes the weighted mean of $(y_i-a-bx_i)^2$ over all rational
intercepts $a$ and slopes $b$. It uses the aligned observations and
weight conditions of population moments. `Regression.Query.denotes`
requires existence of a minimizing line and the same defined answer
on every minimizer.

Write $V$ for predictor variance, $C$ for covariance and $b_*$ for
$C/V$ when $V>0$, or zero otherwise. The fitted line passes through
the weighted means. `Regression.normal` proves $b_* V=C$, including
the singular case. `Regression.excess` proves that every candidate's
loss exceeds or equals the minimum by exactly

$$
(a+b\bar x-\bar y)^2 + V(b-b_*)^2.
$$

Both terms are nonnegative. `Regression.best_iff` characterizes all
minimizers, and `Regression.singular_iff` identifies the zero-variance
case with a constant predictor on the positive support. In this case
checking the lines of slopes zero and one suffices for every supported
query. A prediction or signed residual is affine in the free slope, and
the losses are constant. The coefficient of determination is undefined
at zero response variance and otherwise lies in the unit interval.

The direct reading evaluates residuals on the original rows. The engine
computes the minimum as response variance minus $b_* C$.
`Regression.identified` and `Regression.exact` connect both paths to the
global specification. The [Rust candidate](../src/regression.rs) uses
integer determinants after clearing denominators in each column.
The [second reading](../src/reference.rs) preserves the pairing of the
predictor, response and weight columns and each requested evaluation point.

**Several predictors.** `["regression",weights,["predictors",column,…],responses,query,…]` fits an intercept and one coefficient per listed predictor. [The proof](../Problema/LeastSquares.lean) sweeps out one design column at a time under the weighted product of the positive-weight rows, which is Gram–Schmidt. `LeastSquares.fit_best` proves that the sweep minimizes the weighted mean squared residual, so a minimizer always exists. `LeastSquares.best_iff` characterizes all minimizers: a vector of the right length is optimal exactly when it matches the sweep at every row of positive weight. A linear result $g\cdot b$, that is a coefficient, a prediction or a residual, is shared by all minimizers exactly when $g$ lies in the row space of the positive-weight design. `LeastSquares.fixed_iff` decides this with `LinearSystem.consistent_iff`. The mean loss, the total loss and $R^2$ are shared whenever a fit exists. `LeastSquares.identified` and `LeastSquares.exact` connect the semantic reading with the computed values, as `Regression.identified` and `Regression.exact` do for one predictor.

**Estimators and sampling distributions.** A design represents a finite
weighted law on rational estimates. A leaf pairs weights with estimates
under the same validity conditions as population moments. A map applies a
total rational function. A binary operation acts on the independent product,
multiplying the weights. Repetition takes a left fold over independent copies,
with zero copies defined to yield no estimates. The sample mean divides a
nonempty sum by the number of copies.

The [reference](../Problema/Estimation.lean) enumerates ordered samples.
For support it removes duplicates with `Fraction.domain` and sorts the
result. A point probability sums weights where the estimate equals the
target, divided by total weight. The cumulative probability uses an
inclusive upper bound. Bias is the mean minus the target. Squared and
absolute error are expectations of the corresponding losses.
`Estimation.bias_variance` proves that mean squared error equals variance
plus squared bias for every nonempty law and every target.

The checker combines equal estimates after each step. For $k>0$ independent
draws, a maximum is at most $x$ precisely when all draws are at most $x$.
If the cumulative weight changes from $u$ to $v$ at $x$, the maximum
has weight $v^k-u^k$ there. Minima use the reverse order. Lean proves
the scan agrees with the ordered sample space and returns ascending support.
For every statistic
$f$ on rational estimates, `Estimation.Design.preserve` proves that the
sum of $w f(x)$ is unchanged. Taking $f=1$ gives total mass and taking an
indicator gives each point mass. Strict ordering and equality of reachable
values give `Design.outcomes_eq`. Theorems `Estimation.exact` and
`Estimation.identified` establish equality of the query results and
membership on the original samples. The [Rust solver](../src/estimation.rs)
clears weight denominators and accumulates integer multiplicities in an
ordered map. Its output still requires replay against the rational law.

**Finite statistical inference.** Each model $i$ gives a rational label
$\theta_i$ and an estimation design for the same observable $T$. Fix a
score $s(\theta,t)$ and a level $\alpha\in[0,1]$. The [reference](../Problema/Inference.lean)
integrates indicators over the ordered samples of each model. It rejects
$i$ at $z$ precisely when

$$
p_i(z)=P_i\{s(\theta_i,T)\ge s(\theta_i,z)\}\le\alpha.
$$

The CLI scores are $t$, $-t$ and $|t-\theta|$. Power against $j$ integrates
the rejection indicator under $j$. Type II error integrates its complement.
`Inference.power_beta` proves that these sum to one. For $j=i$ the rejection
probability is the realized size. If there are rejected outcomes, the tail
at the smallest rejected score contains them all. This gives
`Inference.size_le` even with ties or unequal weights.

`Inference.confidence_iff` characterizes inversion by the existence of
a model with the given label and $p_i(z)>\alpha$. Under any listed true
model its label is therefore retained with probability at least
$1-\alpha$. The same guarantee applies to the closed interval between
the extreme retained labels, empty when none survive. These are
`Inference.coverage` and `Inference.interval_coverage`. The guarantees
apply to the specified finite models.

The [Rust candidate](../src/inference.rs) accumulates integer tail counts
in descending score order. The Lean evaluator filters the grouped
distribution by the event and divides its mass by the full mass.
`Inference.grouped_exact` transfers every event probability through
`Estimation.Design.preserve`. `Inference.exact` then equates all
results, including partial observations and invalid models.

**Finite sums.** The [reference](../Problema/Summation.lean) enumerates
$i=0,\ldots,n-1$ and sums the terms in order. A basic term is
$q^i P(a+hi)$ for a rational polynomial $P$ of arbitrary degree. Series
admit pointwise addition and subtraction. The typed forward difference
accepts any total $f:\mathbb N\to\mathbb Q$. Its sum is $f(n)-f(0)$.
Undefined scalar data excludes the affected sum.

The solver converts $P(a+hi)$ to the basis $B_k(i)=\binom{i}{k}$ by
Horner's rule and $iB_k(i)=kB_k(i)+(k+1)B_{k+1}(i)$.
For $W_k=\sum_{i<n}q^i B_k(i)$, Pascal's identity gives
$W_k=B_{k+1}(n)$ when $q=1$. Otherwise
$W_0=(q^n-1)/(q-1)$ and
$W_{k+1}=(q^n B_{k+1}(n)-qW_k)/(q-1)$.
`Summation.closed_form` proves that taking the dot product with these
weights gives the enumerated sum. `Summation.exact` extends the result to
every query list. The [Rust candidate](../src/summation.rs) clears
denominators and takes forward differences of polynomial samples. It
directly sums bounded geometric terms. Lean and Nanoda check each release.

**Coordinate geometry.** The [reference](../Problema/Coordinate.lean) describes
points over $\mathbb Q^2$ by their defining equations. Collinearity uses
the signed area determinant. A radical axis compares squared distances
minus offsets. Equal offsets give the equidistance locus. Each expression
is affine in the test point. `Locus.sample_exact` proves that its values at
$(0,0),(1,0),(0,1)$ recover the same coefficients as direct compilation.

`Coordinate.meet_exact` proves that Cramer's rule returns a point exactly
when it is the unique common solution. At determinant zero every common
point admits a nonzero translation preserving both equations.
`Coordinate.project_exact` characterizes the foot by minimum squared
distance over the entire locus. If $F$ is the computed foot of $P$, every
point $R$ on the locus satisfies
$d(P,R)^2=d(P,F)^2+d(F,R)^2$. A zero normal gives the whole plane or
the empty locus according to the constant.

`Coordinate.identified` relates the finite rational results to the original
construction predicates, including midpoint equations, coordinate readings,
squared distances and incidence indicators. `Coordinate.exact` proves
agreement with the executable solver. The [Rust candidate](../src/coordinate.rs)
uses homogeneous integer triples and cross products for lines, intersections
and perpendiculars. Its reduced fractions still require replay.

**Rational matrices.** The [typed language](../Problema/Matrix.lean) indexes
expressions by their finite row and column counts. It admits compatible
rectangular sums, differences and products, scaling, transposition,
identities and all natural powers, with determinants and inverses of every
order. A literal with a missing coefficient or incorrect
shape is undefined. Operations require every operand, including the base
of a zeroth power. Queries select one entry, all entries in row order,
the trace or the determinant. The domain contains distinct defined rationals.

The reference defines products by finite sums, powers by iteration,
determinants by cofactor expansion and inverses by $AB=BA=I$.
`Matrix.inverse_iff` characterizes the adjugate computation by those two
identities. Multiplicativity and `Matrix.singular_iff` establish that the
inverse is absent exactly when the determinant vanishes. The checker
tabulates products and squares repeatedly. `Matrix.determinant` is the
first-row cofactor expansion at every order, and `determinant_exact` proves
that `Matrix.memo` computes it from the stored minors of every set of
columns. The checker inverts by `Matrix.eliminate`, one linear system per
column, and `eliminate_some`, `eliminate_none` and `inverse_eliminate` tie the
result to the classical inverse. `Matrix.exact` proves equality of the complete query
lists for every expression tree. The [Rust solver](../src/matrices.rs)
uses pivoted row reduction and repeated multiplication. Its proposals
require independent replay.

**Multivariate polynomial identities.** For any finite dimension $d$,
the [reference](../Problema/Polynomial.lean) expands sums, products and
natural powers over $\mathbb Q$ by distribution, retaining repeated terms.
An exponent vector $k$ denotes $\prod_i x_i^{k_i}$. Its coefficient
is the sum of all matching contributions. Evaluation uses the original
expression tree.

`Polynomial.Expr.sparse` proves that normalization retains each key at
most once with a nonzero coefficient. `Expr.preserve` proves equality
of $\sum_k c_k f(k)$ for every rational-valued function of the exponent vector.
This preserves individual coefficients and values at every point.
For the converse, two distinct monomials differ at a point with one
coordinate 2 and the rest 1. Subtracting a scaled evaluation eliminates
one monomial at a time. `Expr.identity_iff` proves that the finite
coefficient test succeeds exactly when the expressions agree on
$\mathbb Q^d$. `Polynomial.exact` transfers all query results to the
reference. The [Rust solver](../src/polynomial.rs) uses ordered maps and
binary exponentiation. Lean checks the results by collecting like terms
after each operation, including each multiplication in a power.

**Polynomial identities over rings.** [RingPolynomial.lean](../Problema/RingPolynomial.lean)
repeats the expansion over any commutative ring with decidable equality. A
`Number.Ring` bundles the ring with the coordinates of its elements, its
adjoined roots, division where it is defined, and the list of all elements
when the ring is finite. Bundles exist for the integers, `Fin n`, every
bundled field and `extend R m`, the quotient $R[r]/(m)$ by any monic $m$.
`Expr.preserve` and `Expr.normalization` prove that collecting like terms
keeps every weighted sum of coefficients and the value at every point.
`agrees_iff` proves that the identity query compares every coefficient.
`everywhere_iff` proves that the functional query, which evaluates both sides
at every point of a finite ring, holds exactly when the polynomials agree as
functions. Over a finite ring the two can differ: $x^p$ and $x$ agree at
every point of $\mathbb F_p$. `coefficients_exact` and `RingPolynomial.same`
transfer all query results to the reference. The [Rust solver](../src/ringpoly.rs)
multiplies in the flattened coordinates of the tower and reduces by each
monic relation.

**Affine recurrences.** The [reference](../Problema/Recurrence.lean)
defines the unique trajectory $x_0=s$, $x_{k+1}=b+A x_k$ by recursion.
A query returns $c+w x_t$ at a specified natural index $t$. Missing
values in $s,b,A$ invalidate the system. Missing query coefficients omit
only that observation. The typed dot product treats absent coordinates
as zero. The public input requires full rows.

`Recurrence.substitution` proves that substituting the affine rows into
another row preserves evaluation. Squaring the update therefore advances
twice as far. `Recurrence.jump_exact` halves the index at each squaring
and adds a final step for odd indices. For the scalar update
$x\mapsto b+a x$, `Recurrence.affine` gives $s+t b$ at $a=1$ and
$a^t(s-b/(1-a))+b/(1-a)$ otherwise. `Recurrence.exact` equates the
observation lists before deduplication and rational ranking.

The [Rust candidate](../src/recurrence.rs) prepends a constant 1 to the state
and shares powers of the resulting homogeneous matrix across observations.
A separate translation reads the original terms and indices into the
recursive model. The checked solver uses binary composition for replay.

**Counting by inclusion-exclusion.** The [reference](../Problema/CountingSieve.lean)
enumerates ordered tuples on $[0,m)$, optionally requires distinct entries
and counts tuples meeting exactly $t$ listed groups. Each group contributes
one hit if any of its labels occurs. The alphabet size, labels and hit
counts must be defined nonnegative integers. Invalid shared inputs yield
no results. Invalid hit counts omit individual queries.

`Counting.inclusion_exclusion` works for any population with a formula
counting simultaneous misses. Let $C(B,G,t)$ count objects missing every
group in $B$ and hitting exactly $t$ groups in $G$. For $t>0$,

$$
C(B,g::G,t) = C(g::B,G,t) +
  \big(C(B,G,t-1) - C(g::B,G,t-1)\big).
$$

The first term counts misses of $g$. The difference counts hits by removing
a proved subset. At $t=0$ only the first term remains. Once $G$ is empty,
the zero-hit case uses the simultaneous miss count. For words, exclude
the distinct in-range labels in $B$. With $a$ letters left, the count is
$a^k$ or the falling factorial $(a)_k$ for injections. `Counting.count_exact`
proves equality with direct enumeration and `Counting.exact` transports
all queries. Rust proposes counts independently by binomial inversion on
subsets of missed groups.

**Ordinary generating functions.** The [reference](../Problema/Generating.lean)
interprets a series as a function $\mathbb N\to\mathbb Q$. Finite inputs
continue with zeros. Sums and differences act pointwise, multiplication
uses $[z^n](AB)=\sum_{i=0}^n a_i b_{n-i}$ and powers iterate this product
from one. Every operand must be defined. Division by $B$ requires
$b_0\ne0$. Starting from zero, the reference repeatedly substitutes
$q_n=(a_n-\sum_{i=1}^n b_i q_{n-i})/b_0$. After $k$ substitutions the
first $k$ coefficients are fixed. `Generating.quotient_iff` proves that
this series uniquely solves $BQ=A$.

The checker truncates after each operation. In division it stores
previous coefficients in reverse order for a dot product with the
divisor tail. `Generating.Expr.correct` proves agreement on every positive
prefix length, including definedness. `Generating.exact` specializes this
to any finite list of degrees. The eight questions range over distinct
defined coefficients. The [Rust candidate](../src/generating.rs) distributes
products and subtracts successive multiples of the divisor from the
numerator. Its answers require replay in Lean and Nanoda.

**Discrete and continuous distributions.** A finite mixture allows repeated
point masses and overlapping continuous uniforms, with rational weights,
locations and query arguments. Weights must be defined and nonnegative
with positive sum $W$. Every positive component requires a defined point
or defined endpoints $a<b$. An invalid law yields no values. Partial query
arguments and levels outside $0<p\le1$ omit that result.

The [reference](../Problema/Distribution.lean) averages event probabilities
with weights $w/W$. A point contributes its membership indicator. A uniform
contributes the intersection length divided by $b-a$. For the cumulative
cuts $F(x)=P(X\le x)$ and $F^-(x)=P(X<x)$, both uniform contributions are
$(\min(b,\max(a,x))-a)/(b-a)$. The solver normalizes after summing and
subtracts the appropriate cuts for each interval. `Distribution.interval_exact`
proves equality for all four endpoint conventions, including singletons
and empty intervals. Point mass is $F(x)-F^-(x)$. Theorems
`interval_bounds` and `partition` establish bounds and additivity when
either half takes the shared interior endpoint.

The lower quantile is characterized by $Q(p)\le x\iff p\le F(x)$ for every
rational $x$. Lean narrows a bracket at component endpoints, then
interpolates between $F(a)$ and $F^-(b)$ or selects the jump at $b$.
`Distribution.cdf_mono`, `cdf_bounds`, `cdf_linear` and `quantile` establish
monotonicity, probability bounds, affinity between breakpoints and the
inverse characterization. `Distribution.exact` and `identified` connect
the resulting finite list to the reference rule. The independent
[Rust solver](../src/distribution.rs) sweeps jumps and density changes in
sorted order. This fragment certifies rational interval probabilities
and quantiles for these mixtures.

**Finite topological spaces.** The [typed reference](../Problema/Topology.lean)
defines openness by local refinement with finite intersections of subbasic
sets, including the empty intersection. `generated`, `generator_open` and
`least` prove this is the least topology containing the generators.
`represented` shows that every topology on $\mathrm{Fin}\,n$ has such a
presentation. The reference ranges over all opens for neighborhoods,
interiors, closures, bases and continuous maps.

Write $x\preceq y$ when every generator containing $x$ contains $y$.
The principal upper set $N_x$ is the smallest open neighborhood of $x$.
`upper_iff` identifies opens with upper sets, including when distinct points
have identical neighborhoods. A point is interior to $A$ precisely when
$N_x\subseteq A$, and belongs to its closure precisely when
$N_x\cap A\ne\varnothing$. The boundary is closure minus interior.
A basis consists of opens refining every $N_x$ at $x$. Continuity defined
by open preimages is equivalent to monotonicity for $\preceq$.

`Topology.exact` proves agreement for arbitrary finite sizes, nested
selections and query lists. The [candidate solver](../src/topology.rs)
intersects masks and tests inverse images of target generators. Lean
checks the answers using the preorder without enumerating all opens.
`Standard.Topologies.composable` transports all eight judgments on distinct
defined indices, sizes and indicators through the allowed coordinate changes.

**Rational linear systems.** For any finite width $d$ and list of rows
$A,b$, the [reference](../Problema/LinearSystem.lean) defines solutions by
$Ax=b$ and null vectors by $Ax=0$. Column $j$ depends on its predecessors
if a null vector has entry one at $j$ and zero everywhere to its right.
These free columns count toward nullity and the remaining columns toward
rank. The reference selects a solution by prescribing its free entries.
A kernel query uses the corresponding unit assignment in the homogeneous
system. A unique-solution query requires exactly one solution.

`LinearSystem.elimination` proves that eliminating a pivot preserves the
equations and determines the removed coordinate. `free_iff` identifies
the skipped columns and `rank_nullity` proves the two counts sum to $d$.
`parametrization` proves that each free assignment extends uniquely whenever
the system is consistent. `decomposition` reconstructs each solution from the
particular solution and the null vectors scaled by their free coordinates.
`consistent_iff` and `unique_iff` justify both
indicators. `LinearSystem.exact` proves the complete query lists agree for
every input, including empty and singular systems. The [Rust solver](../src/linsolve.rs)
uses Gauss–Jordan reduction. Lean checks the distinct defined results with
forward elimination and back substitution.

**Linear systems over finite and number fields.** [Elimination.lean](../Problema/Elimination.lean)
repeats the rational development over any field with decidable equality.
`Elimination.elimination`, `free_iff`, `rank_nullity`, `parametrization`,
`decomposition`, `consistent_iff` and `unique_iff` justify the same queries,
and `Elimination.exact` proves that the computed query lists agree with the
reference for every input. A `Number.Field` bundles a field with the
coordinates of its elements over $\mathbb Q$ or $\mathbb F_p$. Prime fields
are `Fin p`, admitted by `Prime.of_test`. A simple extension is the quotient
$K[r]/(m)$ of [Extension.lean](../Problema/Extension.lean).
`Extension.irreducible_iff` restates irreducibility as the absence of monic
factors of at most half the degree, and `Extension.inverse_correct` proves
that the extended Euclidean algorithm inverts every nonzero element when $m$
is irreducible. Over a finite field `Extension.finite_iff` decides
irreducibility by testing every candidate factor. Over the rationals
`certify_sound` accepts evidence by Kronecker's method, and
`Divides.integral`, Gauss's lemma, restricts the candidate factors to integer
polynomials. `FieldSystem.exact` transfers the agreement to every bundled
field. The [Rust solver](../src/fieldsolve.rs) eliminates in exact field
arithmetic and supplies the evidence. Lean checks both.

**Rational subspaces.** The [typed reference](../Problema/Subspace.lean)
defines the span in $\mathbb Q^d$ by closure under $au+v$ from zero
and the generators. Independence requires each generator to lie outside
the span of its predecessors. The exchange theorem `extend` and
`IsBasis.minimal` show that independent spanning lists have a common
length, the dimension. The residual $r$ of $x$ is characterized by
$x-r$ in the span and $r$ perpendicular to every member.
`IsResidual.unique` proves uniqueness and `nearest` proves that $x-r$
alone minimizes squared distance.

Lean subtracts $\sum_b (x\cdot b)/(b\cdot b)\,b$ over the current
orthogonal basis. `gram_schmidt` and `basis_correct` establish that
discarding zero remainders preserves the span and yields an orthogonal
basis. The [candidate solver](../src/subspaces.rs) updates integer numerators
against one direction at a time with a common denominator.
`Subspace.exact` proves agreement of the Lean evaluator and reference
for arbitrary finite dimensions and query lists.
`Standard.Subspaces.composable` transports all eight judgments on distinct
defined rational results through the permitted coordinate changes.

**Rational spectra.** The [reference](../Problema/Spectrum.lean) defines
an eigenvalue of a rational $2×2$ matrix $A$ by existence of a nonzero
$v$ with $Av=tv$. A diagonalization requires two independent rational
eigenvectors. The ordered pair of extreme eigenvalues describes the
entire rational spectrum when inhabited. The reference selects a
projector by its action on every eigenvector, fixing the specified
eigenspace and annihilating the others. It requires a rational
eigenbasis and an actual eigenvalue.

`Spectrum.endpoints_iff` and `Spectrum.absent` prove the root computation
complete using exact integer square roots of the reduced discriminant’s
numerator and denominator. Rotating a nonzero row of $A-tI$ supplies
an eigenvector. Distinct eigenvalues give independent columns, while a
repeated root admits an eigenbasis exactly for a scalar matrix.
`Spectrum.diagonalization` proves $A=PDP^{-1}$ with a two-sided inverse.
For distinct roots $t,u$, `Spectrum.projection_iff` identifies
$(A-uI)/(t-u)$ with the unique required projection. A scalar matrix
uses the identity. `Spectrum.exact` proves equality of query lists
including undefined observations. The [Rust solver](../src/spectrum.rs)
clears denominators, computes integer roots using trace and determinant,
and forms projections from the eigenbasis and its adjugate.

**Polynomial factors.** For $P,D\in\mathbb Q[X]$ and $D\ne0$, the
[reference](../Problema/Factors.lean) specifies the canonical pair $Q,R$
by $P(x)=D(x)Q(x)+R(x)$ for every rational $x$ and $R=0$ or
$\deg R<\deg D$. `Factors.division` proves long division produces
such a pair. `Factors.division_unique` proves uniqueness by comparing
leading powers. `Factors.divides_iff` equates zero remainder with the
existence of a polynomial cofactor.

`Factors.reconstruction` and `Factors.remainder` prove synthetic
division gives $P(x)=(x-a)Q(x)+P(a)$. `Factors.linear_remainder`
also identifies the Euclidean remainder coefficient with $P(a)$.
A polynomial vanishing on a rational ray
has zero coefficients, by successively removing roots on that ray.
This gives pointwise equality exactly when normalized coefficients
agree, including for supplied products (`Factors.factorization`).
For nonzero $P$, `Factors.multiplicity` proves that $m$ successive
exact divisions by $X-a$ before the first nonzero remainder give
$(X-a)^k\mid P$ exactly for $k\le m$. The zero polynomial has no
finite multiplicity. `Factors.exact` equates the two readings for
all finite query lists, preserving undefined operands. The
[Rust candidate](../src/factors.rs) detects orders by successive formal
derivatives. Lean and Nanoda replay the certificates.

**Rational and integer polynomial roots.** For any finite vector of rational
coefficients, [`PolynomialRoot.roots_iff`](../Problema/PolynomialRoot.lean)
identifies the list for a nonzero polynomial $P$ with all solutions of
$P(x)=0$ in the selected domain $\mathbb Q$ or $\mathbb Z$.
`infinite_iff` proves that the roots escape every finite list exactly when
all coefficients vanish. In this case the list queries are undefined
and `infinite` returns 1. Otherwise it returns 0. Undefined coefficients
exclude the affected query. Repeated roots and shared results count once.

The solver scales by the least common multiple of the denominators.
For a nonzero root $a/b$ in lowest terms, `divisibility` proves that
$|a|$ divides the first nonzero scaled coefficient. Applying the same
argument to the reversed polynomial at $b/a$ gives the corresponding
condition on $b$ and the last nonzero coefficient. The solver pairs
divisors up to the square root with their complements, checks both signs
and treats zero separately. `PolynomialRoot.exact` proves that integer
Horner evaluation agrees with rational evaluation for every query list.
The [Rust candidate](../src/polyroots.rs) sums even and odd monomials
separately. Lean and Nanoda check each release.

**Counting up to symmetry.** The [reference](../Problema/Symmetry.lean)
enumerates words $w:\mathrm{Fin}(m)\to\mathrm{Fin}(k)$ and keeps the last
word of each orbit. Necklaces allow $i\mapsto a+i$ modulo $m$. Bracelets
also allow $i\mapsto a-i$. The empty word forms one orbit. Each palette
must be a defined nonnegative integer, even at length zero. Sums and
products require both counts to be defined.

`Symmetry.Action.burnside` counts pairs $(g,w)$ with $g w=w$ by move and
by orbit. Within each orbit a choice of transporters gives a bijection
between these pairs and the moves. For $m>0$, `Symmetry.rotation_count`
proves that a shift by $a$ fixes $k^{\gcd(m,a)}$ words by reducing their
periods with Euclid’s algorithm. `Symmetry.reflection_count` splits a
reflection into two reversed segments. Their independent positions give
$k^{\lfloor(a+2)/2\rfloor+\lfloor(m-a)/2\rfloor}$ fixed words.
`Symmetry.orbit_count` averages these counts over the $m$ or $2m$ moves,
including distinct moves with identical effects. `Symmetry.exact` extends
the result to all queries. The [Rust candidate](../src/symmetry.rs) instead
traces cycles of each permutation and assigns one color per cycle.

**Connected components.** The [reference](../Problema/Connected.lean)
takes traces of ambient opens on a subspace $A$. A clopen subset and
its relative complement must both be traces. Two points of $A$ belong
to the same component precisely when no clopen separates them.
Connectedness means this holds for every pair, vacuously on the empty space.

`relative_iff` characterizes relative opens as upper sets for the
specialization preorder restricted to $A$. By `clopen_iff`, a subset is
clopen exactly when membership is constant along comparable pairs.
Joining such pairs in either direction therefore preserves membership.
Conversely, the points reachable from a given point form a clopen.
`same_eq` and `connected_iff` identify the reference with undirected walk
connectivity. `component_connected` and `component_maximal` prove that each
component through a selected point is the largest connected subset of
$A$ containing it.

Each component has a unique least index. Taking unions of components gives
a bijection between subsets of these $k$ representatives and clopen sets.
Thus `clopen_count` gives exactly $2^k$ clopens. The [candidate solver](../src/components.rs)
merges classes by inclusion of subbasis membership signatures. Lean
intersects generators and their complements to find comparable pairs,
then applies Warshall's algorithm to packed bit rows. `component_iff`
proves this computes exactly the walk relation. `Connected.exact` proves
agreement with direct enumeration for all finite sizes. `Standard.Connectivity.composable`
transports all eight judgments on distinct defined results.

**Homeomorphisms of finite spaces.** The [reference](../Problema/Homeomorphism.lean)
requires a continuous map and a continuous two-sided inverse, with
continuity defined by preimages of all opens. `homeomorphism_iff` proves
that a bijection suffices exactly when it preserves and reflects
specialization, $x\preceq y\iff f(x)\preceq f(y)$. `mem_bijections`
proves that choosing successive unused targets enumerates every bijection.
`mem_search` certifies the surviving maps, `search_iff` their existence
and `images_iff` the full set of possible images of a point.

`kolmogorov_invariant` and `profile_invariant` prove preservation of
$T_0$ and the multiset of smallest open neighborhood sizes, including
all size frequencies. Two spaces can agree on both and still fail the
bijection test. The [Rust solver](../src/homeomorphism.rs) prunes partial
matches by comparing generator memberships. `Homeomorphism.exact` proves
agreement of the Lean evaluator and reference at all finite sizes,
including empty and non-$T_0$ spaces. `Standard.Homeomorphisms.composable`
transports all eight judgments on distinct defined results through the
allowed coordinate changes.

**First-order logic on finite domains.** The
[typed language](../Problema/Quantified.lean) fixes the domain $\mathrm{Fin}\,n$
and a finite relational signature. Its types enforce table lengths,
arities, point indices and binder scope. `Formula.Holds` interprets
equality, relation membership, connectives and both quantifiers as
propositions. `Formula.correct` proves that Boolean evaluation agrees
under every assignment, including on an empty domain.

Each hole permits both truth values. Products enumerate completed tables
in lexicographic order, false before true. `models_iff` and
`models_distinct` prove that filtering returns each compatible model of
the theory exactly once. Codes are zero-based ranks before filtering.
For example, among the 256 completions of a three-point binary relation
with one prescribed loop, $7\cdot7\cdot4=196$ give every point a successor.

`Quantified.exact` covers model codes, counts, possibility, entailment and
individual witnesses under existential or universal model quantification.
Undefined fixed cells yield no results. The [candidate solver](../src/quantified.rs)
assigns holes from integer masks. These claims concern the specified finite
domain and partial tables. They do not establish unrestricted first-order
validity across all structures.

**Axis-aligned solids.** The [reference](../Problema/Solid.lean) interprets
finite unions, intersections and differences of half-open rational boxes
by point membership. It sums occupied cell volumes on an endpoint grid.
A face contributes its area exactly when the two sides disagree. This
includes cavity walls and excludes internal seams. Reversed or degenerate
boxes are empty. Missing coordinates invalidate the query.

`Solid.Expr.indicator` expands membership into a signed sum of box
indicators by inclusion–exclusion. Each volume contribution is the
product of the three nonnegative widths. For area the checker squares
the change in membership across a plane. Each pair of boxes contributes
the signed count of coincident endpoints times the two transverse overlap
widths. `Expr.grid_exact` proves both formulas on every sorted grid
containing the endpoints, including repeated cuts. `Expr.trace` identifies the left
trace with nearby membership. `Expr.extensional` shows that solids with
the same points have the same two measures. `Solid.exact` proves
agreement for every query list. The [Rust candidate](../src/solids.rs)
compresses each axis independently, clears denominators and counts both
end faces of each occupied run. Its answers require replay.

**Integer tuples with a bounded sum.** The [reference](../Problema/IntegerRegion.lean)
lists signed integer tuples in lexicographic order. `membership` and
`distinct` prove that each tuple satisfying $a_i\le x_i\le b_i$ and
$L\le\sum x_i\le H$ occurs exactly once. Reversed bounds yield no
tuples. Missing or nonintegral region data invalidate all observations.

For ordered bounds let $w_i=b_i-a_i+1$ and $B_d(t)=\binom{t+d}{d}$
for $t\ge0$, zero otherwise. The population is $F(H)-F(L-1)$ where
$$F(t)=\sum_{S\subseteq\{1,\ldots,d\}}(-1)^{|S|}
 B_d\left(t-\sum_i a_i-\sum_{i\in S}w_i\right).$$
`IntegerRegion.count_exact` proves this by telescoping iterated
differences over rows. The [Rust candidate](../src/regions.rs) sums signed
simplex sizes over subsets. Both avoid traversing axis lengths.

Rank sums the sizes of lexicographically earlier rows. Binary search
locates the row for each successive coordinate. `bijection`, `ranks`
and `indices` prove that rank and unrank are inverses between feasible
tuples and $[0,F(H)-F(L-1))$ for ordered bounds. `assignment_count` supplies the
typed cardinality proof with unranking as its enumeration. A JSON query
extracts one coordinate.

For any zero-one mask, selected and remaining totals fill a rectangle
$[u,v]\times[p,q]$ before the sum constraint. `projection` proves the
attainable selected sums form the integer interval
$[\max(u,L-q),\min(v,H-p)]$ for ordered bounds. `optimal_witness`
proves attainment by a feasible index for either objective direction. Rust
allocates spare capacity greedily. `IntegerRegion.exact` proves the checked evaluator
agrees with enumeration for every query list. The eight questions use
distinct defined results, so only `population` counts tuples.

## Quantified integer projections

`IntProjection.Formula.Holds` interprets nested Boolean formulas using
existential and universal quantification over $ℤ$. The single projected
coordinate $t$ is free. Comparisons use terms $y_i+at+b$ or $at+b$,
with integral $a$ and rational $b$. Each $y_i$ denotes the binder $i$
levels out from the innermost binder. The wire grammar rejects unbound
indices. The Lean predicate `feasible` starts with a zero environment.

`comparison` reduces a non-strict comparison to
$y_i-y_j ≤ (a_j-a_i)t+⌊b_j-b_i⌋$, allowing either variable to be zero.
`Edge.flip_exact` reverses an integer bound and subtracts one to express
its complement. In a conjunction, eliminating $z$ retains independent
bounds and requires each lower bound on $z$ to lie below or equal to
every upper bound. `witness_exact` starts at the minimum of zero and the
upper bounds and raises it to meet all lower bounds. This works even
when either list is empty. `existential` distributes projection over
disjunction and `universal` eliminates counterexamples by complementation.
`Formula.findWitness` recovers the innermost input variable of a predicate
from a feasible clause. `extraction` proves that its result satisfies
the predicate and that absence of a witness means infeasibility.
`elimination` proves equivalence under every environment and
`projection` identifies the resulting one-dimensional `Region`.

`Query.read` specifies extrema by attained order, finite sizes by
bijections and truth indicators by quantification. `Query.exact` verifies
endpoint extraction, threshold restriction, membership and cardinality
using normalized intervals. For example, $∀z,∃y, (z+t ≤ y ≤ z+2)$
projects to $t ≤ 2$ with greatest element 2 and no finite size.
`IntProjection.exact` preserves the partial result list.
`Standard.Projections.composable` lifts distinct defined results to the
eight rational questions and typed compositions.

The wire translator checks a width bound $w$ per clause. Conjunction
adds widths pairwise, disjunction concatenates lists and complementation
of $m$ clauses produces at most the product of their widths in clauses
of width $m$. Projection replaces each width by
$\max(w,⌊w^2/4⌋)$. The limits apply before specializing parameters.

**Integer divisibility.** The [reference](../Problema/Divisors.lean) reads
a scalar as $z$ exactly when its rational value is the integer $z$.
For integers $a,b$, the gcd is the unique nonnegative $g$ satisfying
$d\mid g\iff d\mid a\land d\mid b$ for all integers $d$. The lcm is
the unique nonnegative $l$ satisfying
$l\mid m\iff a\mid m\land b\mid m$ for all integers $m$. Coprimality
requires every common divisor to divide 1. Exact division requires
$b\ne0$ and $bz=a$. `Divisors.Expr.correct` proves these rules for
nested expressions, including signed and zero arguments.

For a finite list, Lean folds gcd from 0 or lcm from 1.
`Divisors.Mode.mem_list` proves that one remainder test per integer
in $[s,s+w)$ returns exactly the common divisors or common multiples.
The [Rust candidate](../src/divisors.rs) checks each operand separately.
`Divisors.exact` proves agreement of the Lean readings for every query
list and every finite width. `Standard.Divisibility.composable` preserves
all eight questions on distinct defined results under the permitted
transformations.

**Coupled nonlinear integer equations.** The [reference](../Problema/Nonlinear.lean)
uses every $(u,v)\in\mathbb Z^2$ satisfying the displayed conics and
one level equation on $z=mu+v$, either $z=t$ or $z^2+bz=c$.
Equation coefficients must be defined integers. The reference selects
the strictly lexicographically ordered list of all witnesses when finite.

`Nonlinear.substitution` proves that setting $v=t-mu$ on each integer
level preserves every equation. Lean skips identities, solves the first
remaining quadratic or lower-degree equation and filters its roots against
the others. If all rows vanish on a level, that entire line survives.
`enumeration` proves exhaustion and `infinite_iff` characterizes infinity
by escape from every finite list. For finite systems, `projection_iff`
relates each affine result to an actual witness. Pair counts precede
projection. Infinite systems expose only infinitude and membership.

The [Rust candidate](../src/nonlinear.rs) recovers each restricted polynomial
from evaluations at $-1,0,1$ and tests candidate pairs in the original
equations. `Nonlinear.exact` proves agreement of the Lean evaluator
with its reference. `Standard.NonlinearSystems.composable` preserves
all eight questions on distinct defined results.

**Rational equations with denominator restrictions.** For arbitrary finite
coefficient lists over $\mathbb Q$, the [reference](../Problema/Equation.lean)
requires $A/B$ and $C/D$ to have the same defined value at $x$.
`Equation.clearing` proves equivalence to $(AD-CB)(x)=0$ together with
$B(x)\ne0$ and $D(x)\ne0$. `Equation.infinite_iff` proves that solutions
escape every finite list in $\mathbb Q$ or $\mathbb Z$ exactly when the
residual vanishes identically and neither denominator does. In that case
one can avoid both finite sets of poles and any supplied finite list.

`Equation.listing_iff` characterizes all finite solutions via the original
quotients. Infinite sets contribute no list. The separate `infinite` query
returns 1 or 0. An undefined coefficient excludes its query.
`Equation.identified` relates distinct results to the mathematical predicate.
`Equation.exact` verifies the [polynomial root](../Problema/PolynomialRoot.lean)
search followed by both denominator tests. The [Rust candidate](../src/equations.rs)
uses integer convolutions and compares both partial quotients at each
candidate. Lean and Nanoda check the certificates.

**Triangular polynomial systems.** For a rational tuple $x$, row $i$
requires $x_i^{d_i}+\sum_{j<d_i} c_{ij}(x_1,\ldots,x_{i-1})x_i^j=0$.
Additional polynomials may constrain the whole tuple. The result set is
the image of their common rational solutions under one polynomial.
[PolySystem.solve_iff](../Problema/PolySystem.lean) proves both directions
of this characterization for unrestricted rational coordinates.

The implicit leading coefficient stays 1 under substitution. Linear rows determine the
next coordinate directly. For higher degrees, `PolynomialRoot.roots_iff`
covers every rational root after substitution. `PolySystem.extend_iff`
proves by induction that the resulting tuples satisfy precisely the
simultaneous equations. `PolySystem.exact` proves that homogeneous
integer testing agrees with direct rational power sums. The [Rust solver](../src/polysys.rs)
tests signed divisor pairs by summing powers after clearing denominators.
An undefined coefficient, constraint or image gives no results.
`Standard.PolySystems.composable` covers all eight questions on distinct
values and the standard changes of coordinates.

**Plane constructions and similarity.** The [reference](../Problema/Plane.lean)
compares ordered triples in $\mathbb Q^2$ by existence of a surjection
$f$ on the entire plane mapping corresponding vertices and satisfying
$d(f(x),f(y))^2=k\,d(x,y)^2$ for every $x,y$ and some $k>0$.
Congruence requires $k=1$. The squared scale query requires a unique $k$.

`Plane.sss` constructs a map from the three squared side equations.
In the frame of a nonzero edge the dot product is determined by the
lengths. The Gram identity determines the signed double area up to sign.
Both signs give surjective similarities. If the first edge vanishes the
proof uses the other incident edge. Two singletons admit both translation
and dilation, so `Plane.one_scale` excludes this case from unique scales.

`Plane.copy_exact` identifies the third vertex by its orientation and the
global map predicate. Reflection is the reversed copy onto the same edge.
It is an involutive isometry fixing exactly the line through that edge.
`Plane.center_exact` identifies a unique equidistant point by intersecting
two bisectors. `Plane.exact` proves agreement on all finite expressions,
including undefined constructions. The [Rust candidate](../src/plane.rs)
uses Gaussian integer quotients and normalizes squared sides by their sum.
Each released answer still requires Lean and Nanoda replay.

**Exact quadratic radicals.** The [reference](../Problema/Radical.lean)
interprets $a+bT$ in $\mathbb Q[T]/(T^2-d)$ by its multiplication
matrix $\left(\begin{smallmatrix}a&bd\\ b&a\end{smallmatrix}\right)$.
Products compose maps, conjugation reflects both input and output,
and powers iterate a map. The two columns give the formal coordinates,
trace and determinant. These remain formal even at square $d$.

For $d\ge0$, order uses the nonnegative root. A witness for
$a+b\sqrt d\ge0$ is a rational $q\ge0$. For $b\ge0$, require
$q^2\le b^2d$ and $a+q\ge0$. For $b<0$, require $q^2\ge b^2d$ and
$a-q\ge0$. `Radical.above_iff` eliminates this existential test by
squaring nonnegative quantities. Rational projection requires $b=0$ or
a rational nonnegative root. `Radical.value_exact` checks the reduced
numerator and denominator using [Spectrum](../Problema/Spectrum.lean).
The `Radical.Root` theorems establish multiplication, order, comparison
and rational projection in any linearly ordered commutative ring with
an ordered embedding of the rationals and a nonnegative square root
of the embedded radicand.

`Radical.exact` proves agreement of all query lists with pair arithmetic
and binary powering. Negative or missing radicands yield the empty
list. `Standard.Radicals.composable` transports all eight judgments.
For $d=p/q$, the [Rust candidate](../src/radicals.rs) uses integer
coordinates with a common denominator and generator $\sqrt{pq}$.

**Real polynomial and rational inequalities.** The [reference](../Problema/SignChart.lean)
interprets Boolean combinations of point and ray tests and sign tests on
$c\prod_i(z-r_i)^{m_i}/\prod_j(z-s_j)^{n_j}$ by ordered field arithmetic.
The scale and all roots are rational. Each atomic sign test excludes every
denominator zero, including common roots. A complement negates the whole
test. Regions use the same language. The fragment requires factored input.

`SignChart.on_interval` proves constant truth between consecutive distinct
cuts. Multiplicities enter the checker through zero tests and parity.
`below_bound` eliminates a real variable under any strict bound using
the tail, the cuts and their one-sided signs. In particular $t$ is the
infimum exactly when for every $b$, $t<b$ iff some solution lies below $b$.
`endpoint_exact` proves this characterization in both directions of the
order. Checking the endpoint itself distinguishes attainment.

`SignChart.field_exact` proves agreement for every linearly ordered field
with an order- and zero-preserving rational embedding, including the reals.
The standard reference specializes to the rational field. Existential and
universal tests, finite bounds and attained extrema agree across all these
fields. The eight roles concern distinct defined rational query results.
The [Rust candidate](../src/signs.rs) sorts the cuts and tests rational
mediants between them, the cuts themselves and representatives of both tails.

**Piecewise and absolute-value equations.** A rational affine function
plus finitely many continuous bends defines $f$ on the whole real line.
A bend through $(c,0)$ takes slopes $l,r$. Taking $l=-w$ and $r=w$ gives
$w|x-c|$ by `Piecewise.absolute_value`. Repeated or unordered centers
are allowed. Discontinuous branches and nonlinear pieces are outside
this fragment.

The [reference](../Problema/Piecewise.lean) asks on each closed cell whether
every rational input solves $f(x)=t$, some input solves it, or none do.
The evaluator computes the local slope and intercept. It reports either
the whole cell, a single rational root inside it, or nothing.
`Piecewise.description_exact` proves agreement. `Piecewise.level_set`
proves the union is exactly the solution set in every linearly ordered
field with an ordered rational embedding, including irrational points
on flat cells. `finite_iff` and `roots_exact` justify enumerating roots
precisely for finite levels. Any proposed finite list misses a rational
solution on a flat cell.

Other queries expose nonconstant-cell roots, finite flat endpoints and
indicators for flats and unbounded tails. `tails_exact` identifies each
tail with an entire ray of solutions past a rational cutoff. The eight roles apply to
distinct defined observations. `Piecewise.exact` proves agreement for
all finite input lists. The [Rust candidate](../src/piecewise.rs) sweeps
sorted changes of slope using a common integer scale. Lean and Nanoda
check the resulting certificates.

**Triangle measurements.** The [reference](../Problema/Triangle.lean)
takes an optional ordered triple in $\mathbb Q^2$ and a finite list of
measurements. Cycle the selected vertex to $A$. Write $a,b,c$ for the
squared lengths opposite $A,B,C$ and $D$ for signed twice-area.
The angle is represented by a rational unit pair $(x,y)$ with
$2rx=b+c-a$ and $ry=|D|$ for some positive rational $r$.
`Triangle.direction_exact` derives $r^2=bc$ and checks a single rational
square root. The cosine is $x$ and the sine is $y$. Tangent and cotangent
use the ratios of $2|D|$ and $b+c-a$ directly. Zero denominators give no
value. The spread $D^2/(bc)$ and its complement remain available even
when the unit pair is irrational. `Triangle.sine_squared` connects these
representations and `Triangle.sine_law` relates spreads at two vertices.
For rational side lengths, `Triangle.cosine_law` and `Triangle.sines`
recover the usual cosine and sine laws.

`Triangle.height_exact` proves that $D^2/a$ is the minimum squared
distance to the opposite line for $a\ne0$. `Triangle.radius_exact`
identifies $abc/(4D^2)$ with squared distance to a unique equidistant
point, which exists exactly when $D\ne0$. Lengths require nonnegative
rational roots. `Triangle.exact` proves agreement on all queries, including
missing coordinates. The [candidate solver](../src/triangles.rs) clears
coordinate denominators, computes integer quadrances and tests reduced
squares separately. Every release requires Lean and Nanoda replay.

**Trigonometric identities.** Each angle is a rational unit complex number
$z=c+is$, where $c^2+s^2=1$. The [reference](../Problema/TrigIdentity.lean)
interprets addition by the sine and cosine addition laws. The two components
of $\chi_k(z)=\prod_j z_j^{k_j}$ give the cosine and sine of the signed
integer combination of angles. Negative powers use conjugation. Identity
quantifies over every independent assignment of rational unit points.
An offset $r$ must satisfy $P(z)-Q(z)=r$ on that entire domain. Evaluation
uses the original expression at a supplied tuple of unit points.

The checker replaces cosine by $(\chi_k+\chi_{-k})/2$ and sine by
$(\chi_k-\chi_{-k})/(2i)$. It multiplies by convolution and groups equal
frequencies. The point $(3+4i)/5$ has infinite order because the imaginary
numerator of its positive $m$th power over $5^m$ is 4 modulo 5.
Consequently any two frequencies differ on some rational assignment.
Translating a vanishing sum and subtracting a scaled copy eliminates one
frequency at a time. `TrigIdentity.independent` proves that every grouped
coefficient must vanish. `Expr.identity_iff` and `Expr.counterexample`
give equivalence and existence of a separating point on failure.
`Expr.offset_iff` checks the only possible offset, obtained at the origin.
`TrigIdentity.exact` proves all query results agree with the reference.
The [Rust solver](../src/trigpoly.rs) independently uses real product-to-sum
formulas. The formal domain excludes irrational circle coordinates.

**Periodic sine and cosine equations.** The [reference](../Problema/Rotation.lean)
specifies the strictly increasing list of all rational turns satisfying the
endpoint tests and every equation. Each side is a sine or cosine of $ax+b$.
For cosine the reference compares the shorter arc to turn zero. For sine
it first subtracts a quarter turn. `Rotation.Problem.unit_circle` proves
agreement with coordinate equality in every unit-circle model over a field
with reflection symmetry, the quarter-turn law and points equal precisely
modulo whole turns. This requires no numerical trigonometric evaluations.

`Rotation.arc_eq` proves that two such projections agree exactly when the
sum or difference of their adjusted phases is integral. `Equation.period`
proves invariance under every shift advancing both angles by whole turns.
Unequal absolute rates in the first equation make both branch slopes
nonzero. The checker uses ceilings and floors of the two endpoint images
to bound the integers, solves each affine equation, tests open ends and
all further equations, and inserts roots in strict order. `Problem.coverage`
and `Problem.roots_exact` cover both signs of each slope. `Rotation.exact`
establishes list equality even when the branches share roots.

Lean allows any rational rates meeting the first-pair condition. The
CLI fixes the first two rates to integer literals and accepts rational
terms elsewhere. Undefined inputs give the empty set. All eight roles
concern distinct roots. The [Rust solver](../src/rotations.rs) clears
denominators and checks each candidate by Euclidean remainders. Lean
and Nanoda check the certificates.

**Function limits.** Each `approach` query selects the left side, right
side or both sides of a rational point $a$. A polynomial quotient on
each side gives a partial function $f(a+h)$. The
[reference](../Problema/FunctionLimit.lean) asks for $z$ such that for every
rational $\varepsilon>0$ there is a rational $\delta>0$ for which every
rational offset $h$ on the selected side with $0<|h|<\delta$ has a
defined value satisfying $|f(a+h)-z|<\varepsilon$.

`FunctionLimit.shift_eq` translates coefficients to the offset variable.
On a punctured neighborhood the strict inequality
$|P-zQ|<\varepsilon|Q|$ enforces $Q\ne0$ and allows cancellation of
common powers of $h$. A coefficient bound on $|h|<1$ proves that
$P(0)=zQ(0)$ is necessary and, when $Q(0)\ne0$, sufficient after
cancellation. `FunctionLimit.rational_limit` proves this decision for
each quotient, including the zero denominator. `FunctionLimit.both_iff`
combines two one-sided limits using the smaller radius.
`FunctionLimit.Query.limit_iff` and `FunctionLimit.exact` give agreement
for every query and every finite list. The [Rust solver](../src/approach.rs)
compares successive formal derivatives at $a$ using exact fractions.
The [interface](guide.md#function-limits) covers finite limits at finite
points on the rational line.

**Polynomial derivatives and strict local extrema.** For $P\in\mathbb Q[t]$,
[`Derivative.HasDerivative`](../Problema/Derivative.lean) requires a two-sided
$\varepsilon$–$\delta$ limit of $(P(a+h)-P(a))/h$ along nonzero rational
increments. Translating $P$ gives $P(a+h)-P(a)=hQ(h)$ exactly.
Continuity at zero and uniqueness of the limit identify $Q(0)$ with
the symbolic derivative evaluated at $a$ (`derivative_iff`). The theorem
`iterate` extends this to every order, starting at order zero with $P$.
The tangent query evaluates $P(a)+P'(a)(b-a)$.

For nonconstant $P$, `stationary_iff` identifies the result with every
rational point of derivative zero by the rational root theorem. For
constants this infinite list is undefined. A strict local extremum
compares $P(a)$ with all $P(a\pm h)$ for sufficiently small positive
rational $h$. The first nonzero term of $hQ(h)$ determines both signs,
including when $P''(a)=0$. Theorems `fermat` and `extrema_iff` prove that
filtering the stationary points this way finds exactly the strict local
extrema. A constant has none. Queries may return locations or their
images under $P$.

`Derivative.exact` proves agreement for every finite list, including
undefined data. The [Rust solver](../src/derivatives.rs) evaluates monomials
using falling factorials and classifies stationary points by the first
nonzero higher derivative. Lean and Nanoda check the certificates.

**Polynomial integrals.** The [reference](../Problema/Integral.lean) defines
a signed Riemann integral over the rationals. For $a\le b$ and every
positive rational tolerance, all finite tagged partitions of sufficiently
small mesh must give sums within that tolerance of the result. Endpoints,
tags and values are rational. `Integral.partition` constructs a partition
for every positive mesh bound. `Integral.unique` proves uniqueness.
Reversing the endpoints changes the sign.

For $P(x)=\sum_k c_kx^k$ the solver evaluates
$F_C(x)=C+\sum_k c_kx^{k+1}/(k+1)$ by Horner's rule.
`Integral.antiderivative` proves $F_C'=P$ by the two-sided rational
difference quotient. For each subinterval $[x,y]$ with tag $t$, the
polynomial secant slope of $F_C$ differs from $P(t)$ by at most $K$
times the mesh, with $K$ uniform on the interval. Summing the increments
telescopes. `Integral.fundamental` bounds the total error by
$K(b-a)$ times the mesh. `Integral.hasIntegral_iff` identifies the result
with $F_0(b)-F_0(a)$. `Integral.additive` permits any rational split point.

`Integral.exact` covers finite lists of definite integrals, primitives
anchored at zero, sums and differences. An undefined operand excludes
the affected result. The [Rust candidate](../src/integrals.rs) clears the
endpoint denominators and sums the signed monomial integrals. Lean and
Nanoda check the release. The fragment excludes improper integrals
and nonpolynomial integrands.

**Sequence limits and infinite sums.** The [reference](../Problema/Convergence.lean)
defines a rational limit $L$ by $\forall\varepsilon\in\mathbb Q_{>0}\,\exists N\,\forall n\ge N,\ |u_n-L|<\varepsilon$. It applies this condition
to the sequence itself or to the partial sums of its first $n$ terms.
The typed input admits finite sums of $a q^i$ and any $t_i$ proved to
tend to zero. For series the extra summand is $t_i-t_{i+1}$.
The CLI constructs $t_i$ from sums of $a/(i+b)^k$ with $b,k>0$.

Combine coefficients at equal ratios and discard zero coefficients.
For limits every remaining ratio must satisfy $|q|<1$ or $q=1$.
Only the constant modes contribute. For series every remaining ratio
must satisfy $|q|<1$ and the sum is $t_0+\sum a/(1-q)$.
`Convergence.wave_zero_iff` proves necessity for a vanishing sum of
distinct modes by eliminating one ratio $q$ at a time with the operator
$u_{i+1}-q u_i$. Applying the criterion to first differences detects
divergence. The bound $r^n(1+n(1-r))\le1$ for $0\le r<1$ proves decay.
`Convergence.evaluation` proves the exact limit equivalence and
`Convergence.exact` covers all query lists, including convergence indicators.
The [Rust candidate](../src/convergence.rs) groups only potentially divergent
modes. Lean and Nanoda check each release.

**Finite groups.** The [reference](../Problema/Group.lean) requires
associativity, a two-sided identity and two-sided inverses for a binary
operation on $\mathrm{Fin}\,n$. `left_iff` derives the right laws from
the left laws and associativity by cancellation. `check_iff` proves
that the checker finds precisely the identity of a group, including
when the identity has a nonzero label. A label expression must equal
the rational value of an index, as shown by `label_iff`.

The subgroup generated by $A$ is the intersection of all subgroups
containing $A$. The checker joins $x$ to $xa$ in both directions for
$a\in A$ and adds loops for the empty word. Left translation preserves
walks. The identity component therefore contains products and inverses,
and every subgroup containing $A$ contains that component. `generated_iff`
identifies the intersection with reachability computed by `Graph.paths`.
By `subgroup_iff`, $A$ is a subgroup exactly when it contains that component.

For two groups, `hom_iff` proves that preserving products suffices to
preserve the identity and inverses. `kernel_subgroup` and `image_subgroup`
verify the resulting subgroups. The [candidate solver](../src/finitegroups.rs)
checks associative Latin squares with an identity and iterates products
to saturation. `Group.exact` proves checker agreement with the reference
for arbitrary finite tables and query lists. `Standard.Groups.composable`
transports all eight judgments on distinct defined labels, orders and
indicators through the allowed coordinate changes.

**Finite rings and quotients.** The [reference](../Problema/Ring.lean)
checks an abelian additive group, associative multiplication with identity,
both distributive laws and a two-sided ideal $I$. It allows the zero ring
and $I=R$. If either check fails, only the two indicators can contribute.
For valid inputs it constructs $R/I$ by identifying $x$ and $y$ when
$y=x+k$ for some $k\in I$. `Ring.Valid.quotient_laws` proves the induced
operations satisfy the ring laws. `Ring.Valid.kernel` and
`Ring.Valid.universal` identify the projection kernel with $I$ and prove
that each unital homomorphism annihilating $I$ factors uniquely through
the projection.

The reference interprets products, sums, equations and two-sided unit
witnesses in the quotient. `Ring.representatives` proves each class has
one least label. The evaluator tests $x\le x+k$ for every $k\in I$ to
find these labels. It evaluates expressions in the original ring and
compares their values up to translation by an ideal element.
`Ring.Expr.map` proves transport of expression values. Constants must
denote defined source labels. The [Rust solver](../src/rings.rs) computes
coset minima and compares them directly.

`Ring.exact` proves agreement for every finite table size, subset and
query list. `Standard.Rings.complete` and `Standard.Rings.composable`
cover all eight questions on distinct defined results, rational order
and an optional rational upper bound through the permitted compositions.

**Finite fields and extensions.** [Field.lean](../Problema/Field.lean) takes two binary operations and designated
zero and one on any finite carrier $\mathrm{Fin}\,n$. `Field.IsField`
requires distinct identities, associativity, commutativity, distributivity,
additive inverses and multiplicative inverses for nonzero elements.
`Field.valid_iff` proves that checking cancellation for addition and for
nonzero multipliers suffices in place of the two inverse axioms. An injective
self-map of a finite subset is surjective, so the same argument derives
zero and both inverse laws from closure under addition and multiplication
and the presence of one (`Field.subfield_iff`).

`Field.embedding_iff` proves that preserving one and both operations
between fields forces preservation of zero and injectivity.
`Field.Embedding.range` proves that the image is a subfield.
`Field.Expr.Denotes` interprets a difference by $y+z=x$ and a quotient by
$y\ne0$ and $yz=x$. A lift requires a source field, an embedding and a
denotation in the source. `Field.Expr.correct` identifies this relation
with evaluation by inverse search. Invalid ambient fields yield zero
indicators and undefined expressions. `Field.exact` proves agreement on
the entire query list. `Standard.Fields.complete` and
`Standard.Fields.composable` cover all eight questions on distinct defined
rational labels and indicators with an optional rational upper bound.

**Ordinary differential equations.** The [reference](../Problema/ODE.lean)
ranges over functions $y$ represented by rational polynomials of any
finite degree. `ODE.Meets` starts with $y$ and applies two-sided rational
difference quotient derivatives. A pin fixes the current function at one
point and advances one derivative. Two values at distinct points advance
two derivatives. After $n$ advances the entire function must equal the
given polynomial $P$, so $y^{(n)}=P$ everywhere on $\mathbb Q$.

Lean integrates down from $P$. For a pin it adjusts the primitive by a
constant. For two endpoints it adds the line interpolating the residuals
of a double primitive. `ODE.increment` identifies each polynomial
increment with the tagged integral of its derivative. Equal first
derivatives thus leave only a constant difference. Equal second
derivatives leave an affine difference fixed by two endpoint values.
`ODE.exists_solution` and `ODE.unique` establish existence and function
uniqueness in the polynomial class. No claim extends to arbitrary
differentiable functions on the rational line.

`ODE.exact` identifies derivative evaluations and signed integrals of
this solution with the computed observations. Undefined forcing or
conditions, including repeated points within a two-point condition,
yield no observations. Undefined query arguments affect only their query.
The [Rust candidate](../src/ode.rs) solves for $y^{(i)}(0)$ by triangular
substitution in the basis $t^i/i!$. Lean and Nanoda check all eight
questions on the distinct defined results.

**Polynomial transport.** [`PDE.Solves`](../Problema/PDE.lean) requires a
bivariate polynomial function on $\mathbb Q^2$ with trace $u(x,a)=p(x)$
and equation $u_t+v(t)u_x=q(t)$ everywhere. The speed $v$, source $q$
and trace $p$ have rational coefficients. Both partials use the two-sided
rational limits of [`Derivative.HasDerivative`](../Problema/Derivative.lean).

Write $V(t)=\int_a^t v(s)\,ds$ and $Q(t)=\int_a^t q(s)\,ds$ using
[signed polynomial integrals](../Problema/Integral.lean). With $z=x-V(t)$,
`solution_gradient` and `existence` certify
$u(x,t)=p(z)+Q(t)$, $u_x=p'(z)$ and $u_t=q(t)-v(t)p'(z)$.

For any polynomial solution, `Bivariate.gradient` gives the chain rule
along the path $(y+V(t),t)$. The polynomial $u(y+V(t),t)-Q(t)$ has zero
derivative everywhere. Its derivative polynomial vanishes identically by
the rational root theorem, so the path value after subtracting $Q(t)$ is
constant. Evaluating at $a$ gives $p(y)$. Theorems `characteristic` and
`solves_iff` establish uniqueness in the bivariate polynomial class.

`PDE.reading` observes a solution selected from the differential equation
and trace. `PDE.exact` proves agreement with the evaluator for any finite
list of values and first partials, including undefined inputs.
The [Rust solver](../src/pde.rs) combines monomial integration and
differentiation. Lean and Nanoda check the certificates.

**Systems of differential equations.** The [reference](../Problema/Evolution.lean)
concerns unknowns $u_1,\ldots,u_m$ of time and $n$ space variables. Equation
$i$ is $\partial_t^{k_i}u_i=P_i$, where $P_i$ is a polynomial in $t$, $x$ and
the derivatives $\partial_t^l\partial_x^\alpha u_j$ with $l<k_j$. The data are
polynomials $\partial_t^lu_i(a,x)=p_{i,l}(x)$ for $l<k_i$. All of $m$, $n$,
$k_i$, $\alpha$ and the degrees are arbitrary. `Evolution.Solves` asks for
power series in $n+1$ variables around $(a,c)$ that satisfy these identities,
with derivatives taken term by term and Cauchy products.

Write $u_i=\sum_r u_{i,r}(x)(t-a)^r$. The coefficient of $(t-a)^r$ gives

$$
(r+1)\cdots(r+k_i)\,u_{i,r+k_i}=[(t-a)^r]\,P_i.
$$

The right side uses only $u_{j,s}$ with $s<r+k_j$, so `run` computes one more
coefficient of every unknown per step, as a polynomial in space.
`existence` shows that the result solves the system. `Solves.holds` shows by
induction that every solution has the computed coefficients, and `unique`
follows.

Series are formal, so convergence plays no role. `Functions` lists the laws
that connect them with calculus: linear, commuting partial derivatives,
Leibniz' rule, the derivatives of constants and coordinates, and evaluation at
a point. In any ring of functions with these laws, `Functions.Solves.value`
proves that every solution has the computed derivatives at the initial time.
The smooth real functions near a point have them by ordinary calculus. Lean
doesn't check that last step.

At another time the reading requires every unknown to be a polynomial in $t$
that ends after a given number of steps. `closes` substitutes the truncated
series into the equations, and `closes_iff` proves that they hold exactly when
all later coefficients vanish. `after_exact` then evaluates the finite sum.
Otherwise the reading has no observations.

`Evolution.reading` chooses a solution from the equations and data alone.
`Evolution.exact` identifies its observations with the computed list,
including undefined inputs. `Standard.Evolutions.complete` and
`Standard.Evolutions.composable` cover all eight questions. The
[Rust candidate](../src/evolution.rs) runs the same recurrence. Lean and
Nanoda check the certificates.

**Continuity and uniform convergence.** The [reference](../Problema/Continuous.lean)
uses the rational metric. For each rational $\varepsilon>0$, the patched
function must be defined and within $\varepsilon$ of its assigned value
on some neighborhood of $a$. `Continuous.extension_iff` characterizes that value by the common
limit of the left and right polynomial quotients. A pole, jump or identically
zero denominator precludes an extension.

For $F_k(t)=Q(t)+P(t)t^k$ on $[a,b]\cap\mathbb Q$, `Pointwise` requires a
finite rational limit at each point. `Uniform` requires one threshold
$N$ for each $\varepsilon>0$ that works for all $k\ge N$ and all $t$.
At a singleton, both hold exactly when $P(t)=0$ or $-1<t\le1$.
On a nondegenerate interval, the zero amplitude polynomial always works.
Otherwise pointwise convergence holds exactly when the interval
lies in $[-1,1]$ and $P(-1)=0$ if it contains $-1$. Uniform convergence
adds the requirement $P(1)=0$ if it contains 1. The limit is $Q(t)$
except at 1, where it is $Q(1)+P(1)$.

`zero_on_interval` rules out a nonzero polynomial vanishing on an exterior
interval. `uniform_zero` bounds the amplitude near the unit endpoints
and uses a common geometric bound in the interior. `Uniform.continuous`
proves preservation of continuity on arbitrary rational subspaces,
excluding an endpoint jump. `shifted_iff` and `value_iff` cover addition
of any fixed baseline. `Continuous.exact` proves agreement for all lists.
The [Rust solver](../src/continuity.rs) uses derivative orders at joins and
exact rational endpoint tests. Lean and Nanoda check all eight
[query roles](guide.md#continuity-and-uniform-convergence).

**Compactness on the rational line.** The [reference](../Problema/Compact.lean)
uses arbitrary open covers in the metric $d(x,y)=|x-y|$ on $\mathbb Q$.
The input is a finite union of tails $a+b/k$ for positive integers $k$,
including singletons when $b=0$. Each tail converges to $a$.
An open set containing $a$ covers all but finitely many terms.
Conversely, if an adherent point were absent from a compact set,
the exteriors of the positive-radius closed balls about it would
form an open cover with no finite subcover.

`Compact.closure` proves that adjoining the tail limits gives the closure.
`Compact.compact_iff` and `Compact.missing_iff` characterize compactness
and the missing points. A limit can be supplied by any component.
For $x\ne a$, membership in a tail requires $b/(x-a)$ to be a positive
integer. The checker reconstructs a candidate denominator and tests equality.

For a finite family of open balls, the first uncovered term either has
$k=1$ or follows a term inside a ball. Crossing the endpoint $e$ toward
$a$ then forces $k=\lceil b/(e-a)\rceil$. `Compact.gap_iff` and
`Compact.covers_iff` prove the least-index and coverage tests for all
positive denominators. The [Rust candidate](../src/compactness.rs) instead
intersects strict linear inequalities in $k$ and merges integer intervals.
`Compact.exact` proves agreement of the Lean evaluator with the reference
for all inputs. Lean and Nanoda check each release.

**Finite measures and simple integrals.** The [reference](../Problema/Measure.lean)
takes finite intersections and arbitrary unions of generators and their
complements on $\mathrm{Fin}\,k$. `generated`, `generator_event` and `least`
prove this gives the least sigma algebra containing the generators, using
the countable union axiom. `represented` covers every finite sigma algebra.
For defined nonnegative rational point weights, $\mu(A)=\sum_{i\in A}w_i$
is nonnegative and countably additive. `countable_additivity` proves that
partial sums for disjoint sets eventually equal the mass of their union.

`event_iff` and `measurable_iff` reduce membership and function measurability
to constancy on classes of points with identical generator memberships.
`preimages` proves equivalence to measurability of every rational preimage.
`inner_max` and `outer_min` prove that taking all atoms contained in a set
or meeting it attains the greatest inner or least outer mass respectively.
For a measurable rational function, `integral_exact` proves
$\sum_{z\in f(X)}z\mu(f^{-1}(\{z\}))=\sum_i f(i)w_i$ and `linear` proves
linearity. The test includes points of zero weight.

The [candidate solver](../src/measure.rs) groups points by membership signatures
and clears denominators. Lean checks pairs of points and sums individual
contributions. `Measure.exact` proves agreement for arbitrary finite sizes
and query lists. `Standard.Measures.composable` transports all eight judgments
on distinct defined results through the permitted transformations.

**Inductive definitions and induction proofs.** The
[reference](../Problema/Induction.lean) defines `Generated` by finite
derivation trees for positive Horn rules. For a predicate $P$, let
$T(P)$ collect conclusions of enabled rules with all premises in $P$.
Theorems `fixed` and `least` show that the generated predicate $D$ is a
fixed point contained in every $P$ with $T(P)\subseteq P$. A cycle can
belong to a larger fixed point without having a derivation.

`rule_induction` allows a different parameter at each premise.
`induction_iff` proves that $D\subseteq P$ exactly when $D\cap P$ is
closed. Lean checks this strengthened induction condition for invariants.
On $n$ atoms, `construct` adds a fresh justified atom at each step and
returns a shared proof in at most $n$ steps. `check_sound` verifies that
accepted proofs establish their goal. `check_complete` proves that the
constructed proof passes for every derivable goal.

The [Rust solver](../src/induction.rs) iterates $T$ on bit sets starting at
the empty set. `Induction.exact` proves the Lean evaluator agrees with
the reference for arbitrary finite carriers and query lists.
`Standard.InductiveRules.composable` transports all eight judgments on
distinct defined indices, labels, sizes and indicators. The CLI accepts
finite ground instances with guarded rules and parameterized predicates.

**Generating and proving Horn implications.** The
[reference](../Problema/Conjecture.lean) quantifies over all valuations on
$\mathrm{Fin}\,k$ satisfying the assumptions and every enabled definite
clause. A defined positive guard enables its clause. A minimal explanation is
a sublist of the hypothesis pool entailing the goal for which every
sufficient subcontext contains all its atoms. Thus both $\{0,1\}$ and
$\{2\}$ can be minimal, with codes 3 and 4.

`Conjecture.search_exact` equates each bit after $d$ rounds with an
inductive derivation of height at most $d$. Every unsaturated round gains
an atom. By round $k$ the derived atoms form a model, and soundness puts
them in every model. This proves completeness and yields a least
countermodel for every failed goal. `shortest` proves minimal proof
height. `explanations_exact` covers every candidate conjunction. By
monotonicity, checking each single deletion suffices to rule out all
proper subsets. For each generated implication, `explanation_evidence`
gives a shortest proof and a countermodel for each deletion.

The [Rust solver](../src/conjectures.rs) queues atoms by proof height and
skips supersets of successful hypotheses. Lean checks the query list by
synchronous derivation. `Conjecture.exact` proves agreement with the
reference for every finite theory and query list. `Standard.Conjectures.complete`
and `Standard.Conjectures.composable` cover the eight questions on
distinct defined results and their permitted changes of coordinates.

**Integer unions and exclusions.** The [Rust solver](../src/unions.rs) merges
adjacent or overlapping intervals and forms complements by taking gaps.
The [Lean checker](../Problema/Unions.lean) works from the source predicate.
A boundary $t$ separates $t-1$ and $t$. A lower endpoint $l$ contributes
$l$ and an upper endpoint $h$ contributes $h+1$. A shift by $k$ sends
$t$ to $t+k$. Reflection sends it to $1-t$. Structural induction shows
membership cannot change elsewhere, even under negation and disjunction.

Lean tests both sides of each candidate boundary, sorts actual changes
and scans the resulting constant pieces. `Region.normalized` proves
pointwise equivalence with the source, nonemptiness of each reported
piece and strict separation between pieces. The concrete certificate
must reproduce the computed list, including any infinite tails.
`Region.counted` adds finite lengths using disjointness. An infinite
tail supplies an injection from the naturals. Extrema must be attained
or the procedure constructs improvements beyond every bound. Neither
procedure iterates over the length of a span.

**Square equations.** For $x^2=n$ over the integers, a certificate presents zero
for negative $n$, or a nonnegative $k$ with $k^2\le n<(k+1)^2$. If a root exists,
strict increase of squaring on nonnegative integers forces $|x|=k$. Conversely either
sign works exactly when $k^2=n$. For negative $n$, nonnegativity excludes every
candidate. [`square_replay`](../Problema/Square.lean) proves the resulting predicate
equality without trusting the integer square root algorithm.

**Integer quadratics.** For $a\ne0$, [completing the square](../Problema/Arithmetic.lean)
gives $ax^2+bx+c=0$ iff $(2ax+b)^2=b^2-4ac$. A concrete certificate
supplies a checked floor root for the discriminant. The remaining two
affine equations are over integers, so a square discriminant alone need
not give an integral solution. The [typed solver](../Problema/Quadratic.lean)
computes both candidate quotients, removes duplicates and checks the
original equation. Every actual root occurs because the corresponding
division is exact. When $a=0$ the linear case uses a single candidate.
The constant case distinguishes the whole line from the empty set.

**Integer powers.** For $m>0$, the [solver](../Problema/Power.lean)
finds $k^m\le |n| < (k+1)^m$ by bisection. Strict monotonicity on the
naturals forces every solution of $x^m=n$ to satisfy $|x|=k$. When
$0<|n|<2^m$, a bit-length comparison certifies $k=1$. Testing both signs
recovers the exact roots. The candidate zero occurs once. For $m<0$,
$x^{|m|}n=1$ forces $|x|=1$, and the sign test still applies. At $m=0$
the predicate is constant. The whole line is feasible exactly when $n=1$.

The concrete certificate gives a magnitude and two truth values. Lean checks
the power bounds and both claims about the signed candidates. Evaluating a
power of 0, 1 or −1 only requires the exponent's zero test or parity.
The typed solver computes its own magnitude and establishes equivalence
with the original predicate for all integer exponents and targets.

**Counting.** For $[l,l+n)$ index by $i\mapsto l+i$ for $i$ in the finite type of
size $n$. The inverse is $x\mapsto x-l$. Two isolated roots use indices 0 and 1.
For a ray use $i\mapsto l+i$ or $i\mapsto h-i$. [Evidence](../Problema/Evidence.lean)
checks injectivity, and where appropriate exact coverage, for arbitrary parameters.

### Certified changes of coordinates

A [reduction](../Problema/Reduction.lean) between predicates $P$ on $X$ and
$Q$ on $Y$ supplies maps $f:X→Y$ and $g:Y→X$ with proofs

$$P(x) ⇔ Q(f(x)) ∧ g(f(x))=x,\qquad Q(y) ⇒ f(g(y))=y.$$

**Bijection theorem.** For any feasible $y$, substitute $x=g(y)$ into the
first law and rewrite by the second to get $P(g(y))$. For any feasible $x$,
the first law gives both membership and recovery. Thus the restrictions are
mutual inverses. The recovery condition matters when a fully determined row
uses a single index. An unrestricted constant map would count it repeatedly.
The laws are closed under inversion and composition by substitution.

Composing a finite enumeration with $f$ preserves injectivity by recovery and
exhaustiveness by reconstruction. The same argument transports an infinite
injection. Applying the inverse proves the converse for each count
(`Reduction.count_iff`). Existence, uniqueness and the exact image follow
from the same laws. Optimization requires a separate equivalence of the two
cost comparisons for every pair of indices. This preserves ties and the
absence of an optimum. Universal claims check for violations across the
entire reduced interval.

**Automatic elimination.** For coefficients $a,b$ let $g=au+bv>0$ be their
greatest common divisor. Replace the pair of unknowns by
$(us-(b/g)t,vs+(a/g)t)$. The transformation has determinant one and
$a x+b y$ becomes $g s$. Repeating the operation isolates one variable per
independent equation. Integer division proposes its value. Substitution back
into the equations retains all divisibility and consistency conditions.
An equality $w\bmod m=r$ introduces a unique hidden quotient with
$w=m t+r$ and $0≤r<m$.

With at most one remaining free coordinate, all rows are affine in an index
$k$. The remaining inequalities give an integer interval. A fully determined
row requires $k=0$. The proposed maps and interval predicate must satisfy both
laws above against the public tuple predicate. The proof uses the existing
integer normalizer for the interval. No correctness assumption about the
Rust elimination code enters the theorem.

**Generation.** A design starts with a seed and composes affine definitions,
translations and reflections. Translation of a coordinate also substitutes
the inverse translation in every affected constraint, objective and claim.
The generated family theorem checks the combined maps against both readings
for all parameter values. It checks the question role and, where applicable,
equality of costs or equivalence of claims on mapped rows. This obligation is
separate from solving the generated family.

### Typed completeness and composition

The [typed procedures](../standard/README.md#typed-proofs) separate the direct
reading of an input from its evaluation. Bands compile to endpoints, unions to disjoint intervals,
rational expressions to distinct defined values, proportions to finite sets or their complements,
weighted events to probabilities and independence indicators,
population moments to expectations and products of expectations,
weighted regression to the quantities shared by all minimizing lines,
sampling designs to grouped distributions of estimates,
nonconstant power equations and quadratics to at most two candidates,
finite syntax to a duplicate-free
enumeration, integer systems to the image of an integer interval and
Boolean predicates to a tree of binary decisions. The set solver decodes
a complete duplicate-free Boolean domain into a product of grids and
filters it by the input predicate. Coloring and arrangement solvers share a
duplicate-free domain of functions. Their tests check the table encoding
against the adjacency relation or the requested symbol counts.
Graph and network tests compile to predicates on the same finite grids as the set solver.
Each solver returns a decision for each question. Its type requires a
certificate on success and a refutation of coherence on failure. The
support decision independently settles existence. Equality of the reference
and compiled specifications gives fidelity for every question, including
the original objective or claim. Applying `family_checked` and `covered_iff`
yields the [complete contract](../Problema/Composition.lean), including the
criterion for a nonvacuous success.

**A total integer procedure.** The [typed solver](../Problema/Lattice.lean)
starts from equations instead of a proposed change of variables. Maintain an
affine map $P$ onto their integer solutions that fixes every solution.
Initially $P$ is the identity. To add $e=0$, let $f=e\circ P$ and
$\Delta(x)=f(x)-f(0)$. Combining unit vectors by Bézout's identity produces
a vector $w$ with $g=\Delta(w)$ dividing every $\Delta(x)$. The proof
proceeds by removing one coordinate at a time.

If $g$ does not divide $f(0)$ there is no solution. Otherwise $g$ divides
every $f(x)$ and the new map is

$$P'(x)=P\big(x-w(f(x)/g)\big).$$

Affinity and exact division give $e(P'(x))=0$. Every prior solution of the
new equation is fixed. For $g=0$ the divisibility test forces $f$ to vanish
everywhere and the correction is zero. Intermediate rows are stored as vectors.

For a nonempty affine solution set, a varying coordinate $j$ determines the
whole row exactly when no two distinct solutions share its value. Requiring
this for every varying coordinate defines `Thin` independently of the algorithm.
If all coordinates are constant, only the index zero is admitted. Otherwise
apply the same direction construction to $f(x)=P(x)_j$. The maps

$$k\mapsto P(kw),\qquad y\mapsto (y_j-P(0)_j)/g$$

recover the index by exact division. The solver tests the opposite composite
on the image of $P$. The difference from the original row is affine, so the
same unit-vector test detects any nonzero displacement. Failure provides
distinct solutions agreeing at $j$, a proof that the equations are outside
scope. Success gives a bijection. Any such line is thin because a varying
coordinate has nonzero slope. Inconsistent equations give an empty interval.

The [system compiler](../Problema/Systems.lean) introduces exactly one quotient
for each modular equality and checks the remainder range with inequalities.
Division proves the quotient unique. The dimension test applies to these
expanded equations before inequalities. Restricting the index by every
remaining bound and hiding the quotients preserves the bijection. Slope
sign determines the optimal endpoint, including constant objectives. The
universal question checks each comparison for a violating index.

**Closure.** A design step has maps $u:X\to Y$, $v:Y\to X$ satisfying
$v(u(x))=x$. Its new feasible predicate is $P(v(y))\land u(v(y))=y$.
The image equation prevents a derived field from introducing extra
solutions. Pull back the cost and claim along $v$. Substitution proves the
reduction laws and preserves both observations pointwise. Thus all costs,
ties, counterexamples and exact counts are transported. The new shape
uses the transported count. Induction on the second sequence proves that
appending programs agrees with applying them successively for both the
specification and the solver. These results cover finite sequences of
arbitrary length and intermediate types.

The typed theorems do not establish termination within a client budget or
formalize the external JSON and text decoders. The [operational register](coverage.md)
continues to measure those paths separately.

### Dependencies and remaining problems

[Method](../Problema/Dependency.lean) accepts an arbitrary domain, proposition
per instance and natural-number rank. A rule for an instance may assume
the proposition on strictly lower-ranked instances in that domain.
Strong induction proves that solving the complement of the rule domains
is equivalent to solving the full question. If a counterexample exists,
one exists in the complement. Methods sharing a rank can be combined
even when their categories overlap. Any set covering the question with
these methods must include every instance in that complement.

[Links](../Problema/Links.lean) applies this principle to positive integers
and a parity-dependent affine recurrence. Given a line $b+w k$, a path
of length $i$ requires $2^i$ to divide $w$. Thus each step has the same
parity for all $k$. Rust searches backward from the endpoint by doubling
or inverting an odd step when the coefficients permit. It prunes a branch
when even the largest possible contraction cannot reduce the stride
enough. Lean computes both paths forward, checks the entire affine
identity, and checks strict inequality at the base and weak inequality
of the strides. A link transfers every invariant of the recurrence.
For Collatz, reaching one is invariant because one returns to itself.
This use of shared trajectories is related to
[Barina's verification sieves](https://www.vut.cz/www_base/vav_priloha.php?prilohaID=298514&vavID=197809#page=6).

The contract compares a congruence with the progression and proves
coverage, coherence and validity for its partition. Each split divides
the free parameter by two or three with all remainders represented.
The surviving progressions have distinct bases and a common period.
`Report.minimal` characterizes all possible covers using the certified
catalogue. It does not assert absolute independence of mathematical
statements. [Pages](../Problema/Pages.lean) composes verified pieces and
intersects two full reductions. For coprime periods the pair of residues
determines at most one start in any product-length block.

[Filters](../Problema/Filters.lean) treats the complement of the weighted
mask as another method. An instance outside the mask has a proven drop
to a smaller positive instance. The indexed union theorem applies to any
collection of these methods, including all positive precisions. For an
odd-period page the product bound multiplies the mask fraction by the
remaining fraction of that page on the joint period.

[Exclusion](../Problema/Exclusion.lean) optionally proves that even an
unlisted link cannot discharge any *whole* surviving progression.
If the stride has exactly $d$ factors of two, any common endpoint can
be extended to step $d$ on the source side. Odd multipliers ensure the
two gains at a meeting have the same remaining factors of two. A
positive smaller stride is bounded by the source stride, bounding the
number of inverse steps. Lean checks the absence of all candidates by
an independent backward recursion. The result concerns affine premises
with a shared parameter and fixed uniform parity paths. It leaves
nonuniform strategies and further subdivisions available.

The separate `blocked` theorem excludes every fixed deadline above
every cutoff for joining a smaller start using no more steps on the
smaller side. Starts one below multiples of sufficiently large powers
of two take only maximal increasing steps throughout the window.
The smaller trajectory cannot catch up within that budget.

### History design

`History.Splits` states that adding $2^r$ to the input changes the
output by $2^r$ times an odd integer. This holds for odd affine maps
and $(9^{m+qx}-1)/8$ with odd $q$. The latter agrees with an accelerated
Collatz run by `History.exit`. A read consumes a low bit. Given any
accepted input, agreement through $d$ further output bits together with
acceptance is equivalent to agreement through $d+\text{width}$ input
bits. Existence, exact inversion, concatenation and arbitrary finite
repetition follow. `History.route_exact` relates chronological words
to the reverse traces in `Collatz`. The Rust inverse proposes one
residue. The proof checks it forward with small moduli and proves the
entire preimage by `History.release`.

`Completion.Class` fixes a lower representative $a>0$, depth $d$ and
ternary precision $m$. Its members are $a+2^d3^m t$ for natural $t$.
After $d$ steps the values are $y+3^r t$, where $y$ is the endpoint of
$a$ and $r$ is $m$ plus the number of odd steps. `Class.specification` relates a
canonical representative to the requested word and residue. For $r>0$
and $y,z$ prime to 3, `cover` proves that some exponent $e$ satisfies
$2^e z\equiv y\pmod{3^r}$. Adding any multiple of $2\cdot3^{r-1}$
preserves the congruence. `Tail.check` checks the exponent, period and
a small lower bound. `Tail.release` identifies the unique start for
each prescribed endpoint, `Tail.support` supplies the witness and
`Tail.strict` separates indices. Convergence is ordinary orbit
reachability, transported along accelerated steps.

`Class.extend` places a larger start above any positive target by joining
its trajectory at a nonmultiple of 3. `close` and `Chain.transfer` iterate
this construction over any finite list of admissible classes and preserve
every invariant of the map. Successive joins can occur at different
times on the intermediate orbits. `universal` refines even a class without
an observed odd step. Above any cutoff it contains convergent starts,
and convergence of every member above the cutoff is equivalent to the
full conjecture. This does not decide convergence of a particular member
or justify passing from a finite list to an infinite one.

### Two-sided history design

[Window](../Problema/Window.lean) defines a meeting for two histories with
arbitrary starting types, a common observation type and an admissible
premise relation. Invariant transfer requires strict rank decrease.
Residual domains compose by intersecting the complements. Recursive
coverage requires either a terminal certificate or a smaller design
state with a proof transporting its result back.

For a parity map $f$, line $p$ and limits $A,B$, `exact_at` proves
simultaneously for all $a≤A$, $b≤B$ and natural $t$ that

$$
∃ w,\;0<w<p(t)\;∧\;∃ i≤a,\;∃ j≤b,\; f^i(p(t))=f^j(w)
$$

holds exactly on the union of the returned progressions affordable at
$(a,b)$. Forward replay checks every affine witness. For necessity the
checker reasons about an arbitrary individual $w$. An even predecessor
doubles the endpoint. An odd predecessor requires a congruence, so the
checker partitions the parameter when the endpoint stride changes that
congruence. If the preceding source step was odd, injectivity on odd
inputs lets the previous junction handle that branch. The inequality
$2^d(f^j(w)+1)≤m^d(w+1)$ for $j≤d$ prunes impossible branches.
`frontier` proves equality of the minimal affordable pairs.

`close` composes meetings through strictly smaller starts, ending at
a residual $z≤n$ with costs bounded by $a(n-z)$ and $b(n-z)$. The proof
shifts both equalities along the middle orbit, so no ordering of its
two meeting points is assumed. The residual includes all starts outside
the rule domains.

[PowerWindow](../Problema/PowerWindow.lean) pulls the entire classification
back through $N(t)=2^{2h+2·3^dt}-1$. The power cycle shows that increasing
$t$ by $3^s$ advances the next ternary digit of $N(t)+1$ by one. Induction
recovers $t$ modulo $3^s$ from equality modulo $3^{d+1+s}$. A modular
calculation for each proposed offset proves both directions. The count
certificate checks mutual containment between those addresses and a
disjoint list of progressions. A progression of period $s$ contributes
$M/s$ distinct indices per common period $M$. The proof constructs a
bijection symbolically, with no iteration up to $M$.

For any smaller-side budget $b≤B$ with $b≤A+1$ and exponent $k≥b$,
`widen` extends the source limit to any $i$ with $2^{i-b}≤3^{k-b}$,
using truncated natural subtraction. The initial $k$ odd steps, even
followed exclusively by halvings, put each source point from $b$ through
$i$ above the reach of every smaller start with at most $b$ steps.
The conclusion concerns that window alone.

### Generalizing histories

[Generalize](../Problema/Generalize.lean) embeds the original source and
smaller line into a wider pair by the same positive affine reindexing.
Both histories replay at their original costs. After removing the two
required powers of two, the new strides are coprime. A preceding pair
would violate positivity or strict order. These are minimality guarantees
for the fixed pair of parity histories. Alternative witnesses can exist.

For source and premise strides $ga,gb$ with base difference $gc$, the
next parameter $t$ satisfies $bs=c+at$ at current parameter $s$.
An inverse of $a$ modulo $b$ lets the construction prepend another link
to a whole progression. For every $d≥0$ the proof gives a progression of
stride $a^d$ in the widened parameter supporting $d+1$ strict reductions.
The two costs add separately. This proves arbitrarily long finite chains.
The residual theorem uses strict descent on actual starts.

[Precision](../Problema/Precision.lean) verifies a disjoint residue cover.
The proof of sibling merging uses containment and equal cardinality on a
common period. Reindexing through any function preserves the exact answer
and the release contract. At positive minimal depth $d$, the engine
produces a successful input $x$ and a failed input $x+r^{d-1}$, and proves
this distinction survives translation by any multiple of $r^d$. Thus
observation modulo $r^e$ suffices exactly when $e≥d$. Constant predicates
use zero digits. For line maps the radix is the prime dividing the odd
multiplier. Power families use three.

[Transport](../Problema/Transport.lean) proves that a residue shared with a
canonical source line preserves an entire cost table when the modulus
aligns with all the rule strides. For two-step Collatz power windows,
combining the odd modulus with the two binary digits gives an exact
transfer on starts congruent to 3 modulo 4. Direct descent covers the
remaining starts above one. The more general per-link projection checks
all four lifts of an odd address and gives sufficiency alone.

### Matched designs

[Relation](../Problema/Relation.lean) gives each observation a predicate on
optional naturals and proves that its valid answers are exactly one value.
For counts, two finite enumerations bound each other by inclusion and
injectivity. An injection from the naturals contradicts any finite bound.
For coverage and coherence, the predicate states the original proposition
or its negation according to the answer bit.

The reference question asks for all pairs of grid rows with matching held
coordinates, increasing positions on the chosen axis, and valid observed
answers satisfying the requested comparison. An optional condition requires
successive positions. Lean constructs the Cartesian coordinates from axis
lengths, checks the observation list length and values, and proves exact
membership of the emitted pair, change and transfer lists. Transfer is
bidirectional equivalence of the two observation predicates. Each observation
uses the corresponding reference case. As with ordinary families, parsing,
instantiation and association of declarations with input slots depend on
the Rust front end.

[Fork](../Problema/Fork.lean) gives an infinite construction. Shared parity
traces correspond exactly to congruent starts modulo a power of two.
A segment with $k$ odd updates and $e$ halvings from $y$ to $z$ satisfies
$2^k(2^e z+1)=3^k(y+1)$. Checking this identity on both coefficients of
affine lines certifies the whole segment. Bounds on the endpoints and
the last halving establish the exact first descent. A second identity,
$2z=3w+1$ with $0<w<n$, transports any property invariant under one
accelerated step from $w$ to $n$ and back. The two branches share this
transfer before either descends. Each pair carries a release theorem.

### Inductive orbit certificates

[Ranking](../Problema/Ranking.lean) works over any relation. A forward
invariant and a strictly decreasing natural-valued rank bound every
finite prefix and exclude infinite paths. Conversely, an invariant
with a successor at every member yields a single infinite path.
[The problem contracts](../Problema/Orbit.lean) compare the reference
rules to the compiled judgments before releasing an answer.

For a counter system the source semantics test available reserve,
subtract cost and add replenishment. The compiled relation factors out
the common unspent reserve. A checked tree proves the smallest closed
control set containing the start. Let $W$ be its size. An edge $i\to j$
taking $t$ and giving $g$ forces

$v_i \ge \max(0, Wg+v_j+1-Wt).$

Repeatedly repair violated inequalities from zero. The final repairs
give a lower-bound derivation for any solution. Checking every original
edge supplies the other direction. The result is a least nonnegative
offset vector on the active controls at fixed scale $W$. Every simple
circuit consuming at least one net unit has total constraint weight
at most zero since its length is at most $W$. Otherwise a reachable
non-consuming circuit can be repeated from a sufficient initial reserve.
The checker replays the concrete path, verifies its gain, and proves
that extra reserve preserves the path. A path into a disjoint circuit
or an infeasible first lap fails this check.

[Block](../Problema/Block.lean) takes words in chronological order.
For a word of length $L>0$, let $D=2^L$ and
$F(x)=(Ax+B)/D$ on inputs following the word. Odd coefficients make
$A$ odd. Divisibility of $Ax+B$ by $D$ recovers every branch guard
by induction on the word. Put $r(x)=|Ax+B-Dx|$. Then

$D^k r(F^k(x))=A^k r(x)$

for any $k$ successful copies. If $r(x)>0$ the number of powers of two
dividing the residual drops by exactly $L$ per copy. The converse follows
from the divisibility test. The maximum number of copies is
$\lfloor v_2(r(x))/L\rfloor$. Zero residual gives a fixed point of the
whole block. The all-starts question restricts the answer to positive
integers. A finite return certificate separately checks every possible
future visit against the initial path and one lap. Unrestricted
nonperiodic paths are outside the repetition theorem.

[Delayed](../Problema/Delayed.lean) constructs starts with a prescribed
binary prefix and a simultaneous congruence of odd modulus $s$.
After $d$ accelerated steps, increasing the input by $s2^d$ changes
the endpoint by the odd number $s3^h$. Thus either next parity can
be chosen while preserving both congruences. To force a run of $k$
odd steps from $y$, arrange $y+1=2^k u$. The endpoint satisfies
$T^k(y)+1=3^k u$. A further $e$ even steps follow if this endpoint
equals $2^e v$. The checker compares the constants and slopes of the
two identities over the whole parameterized line. The final
inequalities $v<n\le 2v$ force the exact first drop once prefix
safety has been proved. A separate theorem recovers the first ordinary
step, including intermediate odd updates.

For any $D=d+k$, $D+1$ final halvings suffice since each accelerated step
at most doubles a positive input. The lift works above any starting
cutoff. Without the prefix safety test a drop could already have occurred.
The additional odd run preserves the prefix-count filter whenever the
initial height meets its threshold. These theorems supply families of
descending starts at every finite depth. No common bound or infinite
trajectory follows from varying the start with depth.

### Certified compression

The [machine semantics](../Problema/Compression.lean) unfolds all outgoing
edge occurrences, in input order, to the requested depth. Each accepting
leaf contributes its total price once. A word names the original local
edge indices. A checker compares the projected live edges with a proposed
shared row up to permutation and a uniform price offset. Block zero must
be empty. The terminal layer separates acceptance and rejection.

Induction proves a permutation of the entire price list, preserving
multiplicity. A second induction bounds every entry and counts them
without expanding the list. The endpoint witnesses attain the bounds.
A ranked witness counts accepting suffixes through every earlier edge
at the first differing position. The checker verifies the rank and the
price at that index in the original list. The partition depends on the
horizon. This is a sufficient equivalence test with no global minimality
claim.

For the Collatz specialization, let $d$ count accelerated steps and $h$
odd updates. While the orbit stays at least its starting value
$n ≥ 100000$, an odd update followed by a halving multiplies it by at
most $300001/200000$. Thus $2^d 100000^h ≤ 300001^h$. Since
$300001^{306} < 2^{485} 100000^{306}$, a positive depth requires
$485h > 306d$. This rational cutoff holds at arbitrary depth.
The [profile](../Problema/Profile.lean) records multiplicities above the
cutoff and, for a composed census, the explicit small representatives.

Each binary class has one child of height $h$ and one of height $h+1$.
[Prefix.exact_count](../Problema/Prefix.lean) proves that grouping by
depth and height gives the same number of leaves for **any** Boolean
test of those two quantities. A separate theorem supplies the Collatz
interpretation. It requires the predicate at every additional prefix.
The identities of the remaining classes are defined by the original
splits. Equal heights do not imply equal convergence outcomes.

[Packed.correct](../Problema/Packed.lean) encodes the multiplicities as
digits of an integer $v$ in radix $r$, starting at the cutoff. When
the cutoff stays fixed the new value is $v+rv$. When it rises by
one the new value is $v+⌊v/r⌋$. The bound on all possible leaves
must be strictly below $r-1$. This prevents carries and makes the
final remainder modulo $r-1$ equal to the full retained population.
Combining with a coprime page gives an upper bound per product block.
Neither the bound nor its improvement measures a probability of convergence.

### Collatz descent

The [ordinary map](../Problema/Collatz.lean) halves even naturals and
sends odd ones to $3n+1$. The search starts at 2. `descent_iff`
proves the equivalence between eventual descent for all starts above 1
and reaching 1 from all positive starts. `open_horizon` constructs
arbitrarily delayed starts. No fixed time horizon suffices.

**Exact partition.** Accelerate by absorbing the forced halving after
an odd update. The Rust [generator](../src/collatz.rs) simulates each chosen
representative. Lean splits arithmetic progressions algebraically.
For a path of $d$ accelerated steps with $o$ odd updates, `lift`
proves that increasing the start by $2^d k$ preserves the path and
increases the endpoint by $3^o k$. By `trace_iff`, equality of paths
is equivalent to congruence modulo $2^d$. Odd intermediate steps increase
the current value. The checked time includes those steps.

`Cell.Report` connects the congruence question to the progression
enumeration via `Released`, with the base as an inhabitation witness.
The leaves partition that class disjointly. A first descent needs a
strict drop at the base and gain no greater than stride. Continued
survival needs the reverse weak inequalities. The proof tracks every
earlier ordinary step. The search declines a mixed comparison.
`Partition.representatives` characterizes the distinct survivors
in a canonical block. `Partition.reduce` proves that solving the remaining
classes suffices for eventual descent of the parent class and conversely.

**Uniform bound.** Assign weight 4 to each accelerated even step
and 7 to each accelerated odd step. Multiply along a path. Splitting
each residue at the next bit adds exactly one child of each parity,
so the total weight over residues modulo $2^d$ is $11^d$.
For a current value $x≥16$ and accelerated successor $y$, we have
$32y≤4^2 x$ for even $x$ and $32y≤7^2 x$ for odd $x$.
If a start of at least 16 has not descended by $2m$ accelerated steps,
multiplying these inequalities forces path weight at least $32^m$.
Starts 2 through 15 are checked separately within 24 ordinary steps.

Consequently at most a fraction $(121/128)^m$ of residues can be
heavy enough. Take $m=41p$ and use $10·121^{41}≤128^{41}$.
Reduction modulo $2^{82p}$ is injective on any block of that length.
The [bound request](guide.md#bound-the-exceptions-without-listing-them)
therefore certifies at most $10^{-p}$ exceptions per full block within
$164p$ ordinary steps. `initial` bounds exceptions below $N$ by
$(N+2^{82p})/10^p$, including the last partial block.
`density_one` gives the natural-density conclusion, and `residual`
reduces the conjecture to eventual descent on the heavy classes.
Heavy paths may already have descended.

The density-one result is classical. See [Tao's account of the Terras
and Everett results](https://arxiv.org/pdf/1909.03562#page=2).
The CLI uses the same Lean and Nanoda release boundary as the catalog.
These specialized certificates are separate from the 66-family register.

## 5. Why the verifier may return unknown

Fix any indexed step relation $D(e,x,t)$ and write $K(e,x)=\exists t,D(e,x,t)$.
Construct

$$S_e=\{0\}\cup\{t+1\mid D(e,e,t)\}.$$

The unique-element promise for $S_e$ holds exactly when $K(e,e)$ is false.
For the always coherent all-elements question, the answer $\{0\}$ is valid
under exactly the same condition. Both equivalences follow by testing the positive
index of any hypothetical halting time.

If program $d$ recognized either property then $K(d,e)\leftrightarrow\neg K(e,e)$
for every $e$. Substituting $d$ gives a contradiction. An effective sound and complete
finite certificate scheme would also recognize the property by enumerating all
certificates until a check succeeded.

[Limits](../Problema/Limits.lean) proves the reductions and diagonal step. It states the
indexing assumption explicitly. Applying it to ordinary computation uses an enumeration
of programs containing the proposed recognizer, as in the
[diagonal halting argument](https://plato.stanford.edu/entries/computability/).
The library does not implement a universal machine. No claim follows that any particular
unsolved instance is undecidable.

## 6. Representing Lean’s mathematical axioms

[`Foundation`](../Problema/Foundation.lean) reads the types of the three
[standard axioms](https://lean-lang.org/doc/reference/latest/Axioms/) from the
pinned Lean environment with `type_of%`. Each type is a parameter to the
translation. Only the three `lean_*` instances supply the actual constants.

| Lean declaration | Problema representation | Proof of preservation |
|---|---|---|
| `propext` | Mutually entailing propositions pass the same tests | `propext_iff` |
| `Quot.sound` | Related representatives pass the same tests on their quotient | `quotient_iff` |
| `Classical.choice` | Select a certified element of each nonempty sort | `decode_encode`, `encode_decode` |

**Equality laws.** In both cases equality transports a proof through any
predicate. Conversely take the test $z \mapsto x = z$ and start from reflexivity
at the left endpoint $x$. The transferred proof is precisely the required
equality. For quotients the endpoints are the two quotient images. The relation
is arbitrary. Both equivalences concern the full `Certified` contract.

**Choice.** At every universe, the problem over $A$ promises `Nonempty A` and
accepts any value of type $A$. A selector returns the value together with its
certificate. Encoding attaches the nonemptiness witness and the trivial
validity proof. Decoding projects the value. Both composites are definitionally
the identity, so each particular selection survives the round trip.

All four translation theorems have empty axiom dependencies. Each instantiated
certificate uses exactly its named axiom. These theorems establish agreement
on the three laws within Lean’s type theory. They leave the kernel rules and
the consistency of the foundation as assumptions.

## 7. Proof provenance and trust

The generator proposes data. The verifier derives the precise target from an
independently supplied problem. It elaborates fixed proof rules to Lean, exports the
resulting declarations and checks them again with Nanoda. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted as axioms. The export must include
every requested theorem. A negative judgment requires a proof of negation. A bad
certificate, timeout or missing checker leaves the requested judgment unverified.

The same Lean invocation elaborates the submission and runs `collectAxioms`
on each declaration, following dependencies of both types and proof terms.
The exporter independently reads the resulting module. The report
records the Lean version and commit and sorted lists of names, including
explicit empty lists. These are dependencies of the particular derivations.
They give no lower bound for other proofs of the same claim.

The verifier groups theorems with identical lists for export. Each group must
contain every requested theorem, use the same Lean build and export exactly
that set of axioms. Nanoda rechecks each group and rejects any unapproved
axiom. Proofs of coverage, fidelity, coherence, answer validity, joint release and either kind of
refutation each get their own entry. A submission may omit provenance, in which
case the verifier derives it from scratch. Supplied provenance must match the
recomputed report. A partial check verifies the selected entries and Lean
build. Coverage also verifies fidelity. Partial checks never certify a joint release.

The shared assumptions include the formal definitions, public grammar, binding of
the source to the reference, installed toolchain, export path and local execution
environment. Both readers could share a mistake. Fidelity proves agreement of
the formal meanings. It cannot establish the author's unstated intention.
See [Lean's proof validation guidance](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).
The parser, printer and Rust translations have no general correctness theorem.
Each successful submission carries a checked proof for its own formal translation.
