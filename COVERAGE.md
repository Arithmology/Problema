# Mathematical coverage · Edition 16

**19 of 66 target families meet the measured standard.** 20 have been assessed across the roadmap of 22 areas. 46 remain unassessed.

**19 complete · 19 composable.** Lean and Nanoda check all eight question types for every input of the [typed families](Problema/Standard.lean) and every finite sequence of [reversible designs](Problema/Composition.lean). These theorems concern the mathematical inputs. The JSON tools retain their resource limits.

**Operational results** · 1213/1213 checks matched expectations, including 266 certified refutations. Each check is one question at one parameter value.

**Certified reformulations** · 17/1213 checks used a verified counting plan, including 1 that translated between families. [Compare routes and replay solutions](examples/reformulation/README.md).

These counts describe the [project roadmap](standard/catalog.json) and the [fixed workload](standard/benchmarks.json). A large input earns the same credit as a small one. See the [grading rules](standard/README.md) and [machine-readable results](standard/results.json).

## Assessed families

Each stage shows successes over all planned checks, including probes beyond the qualification suite. A proposal can be an answer or a refutation. Only results replayed by Lean and Nanoda count as certified.

| Family | Level | Forms¹ | Generated | Proposed | Certified | Matched | Universal² | Composition probes |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| integer-bands | 5 · Composable | 3/3 | 50/50 | 50/50 | 50/50 | 50/50 | 1/1 | 1/1 |
| integer-unions | 5 · Composable | 5/5 | 79/79 | 79/79 | 79/79 | 79/79 | 1/1 | 15/15 |
| integer-squares | 5 · Composable | 1/1 | 28/28 | 28/28 | 28/28 | 28/28 | 1/1 | — |
| integer-quadratics | 5 · Composable | 3/3 | 88/88 | 88/88 | 88/88 | 88/88 | 1/1 | 3/3 |
| integer-powers | 5 · Composable | 1/1 | 101/101 | 101/101 | 101/101 | 101/101 | 1/1 | 12/12 |
| finite-products | 5 · Composable | 4/4 | 30/30 | 30/30 | 30/30 | 30/30 | 1/1 | 2/2 |
| finite-sets | 5 · Composable | 6/6 | 41/41 | 41/41 | 41/41 | 41/41 | 2/2 | 9/9 |
| finite-permutations | 5 · Composable | 10/10 | 61/61 | 61/61 | 61/61 | 61/61 | 2/2 | 9/9 |
| integer-lines | 5 · Composable | 4/4 | 44/44 | 44/44 | 44/44 | 44/44 | 2/2 | 3/3 |
| integer-regions | 1 · Demonstrated | 1/1 | 1/1 | 1/1 | 1/1 | 1/1 | — | — |
| rational-values | 5 · Composable | 5/5 | 77/77 | 77/77 | 77/77 | 77/77 | 1/1 | 18/18 |
| rational-ratios | 5 · Composable | 6/6 | 91/91 | 91/91 | 91/91 | 91/91 | 1/1 | 23/23 |
| probability-events | 5 · Composable | 6/6 | 78/78 | 78/78 | 78/78 | 78/78 | 1/1 | 26/26 |
| probability-moments | 5 · Composable | 6/6 | 85/85 | 85/85 | 85/85 | 85/85 | 1/1 | 20/20 |
| statistics-estimation | 5 · Composable | 6/6 | 69/69 | 69/69 | 69/69 | 69/69 | 1/1 | 22/22 |
| statistics-regression | 5 · Composable | 7/7 | 90/90 | 90/90 | 90/90 | 90/90 | 1/1 | 22/22 |
| graph-colorings | 5 · Composable | 9/9 | 52/52 | 52/52 | 52/52 | 52/52 | 2/2 | 14/14 |
| graph-paths | 5 · Composable | 11/11 | 58/58 | 58/58 | 58/58 | 58/58 | 2/2 | 10/10 |
| graph-flows | 5 · Composable | 10/10 | 54/54 | 54/54 | 54/54 | 54/54 | 2/2 | 10/10 |
| logic-entailment | 5 · Composable | 5/5 | 36/36 | 36/36 | 36/36 | 36/36 | 3/3 | 5/5 |

¹ Distinct input forms generated over those specified. Changing integer values or the question does not add a form.

² Each universal check covers all integer parameters of one template. A dash means no check was specified. The two single-variable families test upper bounds in the Prove column.

Levels 4 and 5 require separate [proof replays](src/standard/grade.rs). The last two columns count individual template proofs and concrete composition checks only.

### Matched by question

| Family | One | Unique | All | Count | Min | Max | Classify | Prove |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| integer-bands | 6/6 | 6/6 | 6/6 | 8/8 | 6/6 | 6/6 | 6/6 | 6/6 |
| integer-unions | 6/6 | 6/6 | 12/12 | 13/13 | 12/12 | 12/12 | 9/9 | 9/9 |
| integer-squares | 3/3 | 3/3 | 3/3 | 7/7 | 3/3 | 3/3 | 3/3 | 3/3 |
| integer-quadratics | 6/6 | 10/10 | 15/15 | 19/19 | 11/11 | 11/11 | 6/6 | 10/10 |
| integer-powers | 11/11 | 10/10 | 19/19 | 23/23 | 9/9 | 9/9 | 9/9 | 11/11 |
| finite-products | 3/3 | 3/3 | 5/5 | 7/7 | 3/3 | 3/3 | 3/3 | 3/3 |
| finite-sets | 3/3 | 3/3 | 5/5 | 13/13 | 3/3 | 3/3 | 3/3 | 8/8 |
| finite-permutations | 5/5 | 8/8 | 9/9 | 19/19 | 3/3 | 3/3 | 3/3 | 11/11 |
| integer-lines | 5/5 | 5/5 | 5/5 | 8/8 | 5/5 | 6/6 | 5/5 | 5/5 |
| integer-regions | — | — | — | 1/1 | — | — | — | — |
| rational-values | 7/7 | 9/9 | 10/10 | 14/14 | 10/10 | 10/10 | 6/6 | 11/11 |
| rational-ratios | 7/7 | 11/11 | 16/16 | 16/16 | 7/7 | 10/10 | 10/10 | 14/14 |
| probability-events | 5/5 | 12/12 | 11/11 | 14/14 | 9/9 | 9/9 | 6/6 | 12/12 |
| probability-moments | 7/7 | 8/8 | 12/12 | 15/15 | 12/12 | 12/12 | 7/7 | 12/12 |
| statistics-estimation | 5/5 | 11/11 | 12/12 | 12/12 | 7/7 | 7/7 | 6/6 | 9/9 |
| statistics-regression | 8/8 | 7/7 | 16/16 | 16/16 | 11/11 | 11/11 | 8/8 | 13/13 |
| graph-colorings | 5/5 | 4/4 | 5/5 | 18/18 | 3/3 | 3/3 | 3/3 | 11/11 |
| graph-paths | 5/5 | 4/4 | 6/6 | 22/22 | 3/3 | 3/3 | 3/3 | 12/12 |
| graph-flows | 3/3 | 9/9 | 3/3 | 22/22 | 4/4 | 4/4 | 3/3 | 6/6 |
| logic-entailment | 3/3 | 3/3 | 5/5 | 11/11 | 3/3 | 3/3 | 3/3 | 5/5 |

## Canonical targets

The number beside each family is its cumulative level. **—** means unassessed. **0** means an attempted family has no demonstrated positive result here. Only levels **3–5** count toward the measured column.

| Area | Measured | Target families and levels |
|---|---:|---|
| Linear integer arithmetic | 2/2 | **5** Intersections of affine bounds on one integer, including translations and reflections (`integer-bands`)<br>**5** Finite unions and exclusions of integer intervals (`integer-unions`) |
| Nonlinear integer arithmetic | 3/3 | **5** All integer roots of x² = n (`integer-squares`)<br>**5** General quadratic equations in one integer (`integer-quadratics`)<br>**5** Higher integer powers and exact roots (`integer-powers`) |
| Finite discrete mathematics | 3/3 | **5** Constraints on products of integer ranges, Booleans and labels, including tables (`finite-products`)<br>**5** Sets, subsets and set operations as first-class values (`finite-sets`)<br>**5** Permutations and arrangements with repeated elements (`finite-permutations`) |
| Multivariable linear integer arithmetic | 1/3 | **5** Affine systems with at most one free integer after equalities, including fixed remainders (`integer-lines`)<br>**1** Coupled inequalities with two or more free integers (`integer-regions`)<br>**—** Quantified linear formulas and projections (`integer-quantifiers`) |
| General integer arithmetic | 0/2 | **—** Divisor sets, common divisors and common multiples (`integer-divisibility`)<br>**—** Coupled nonlinear equations in several integers (`integer-nonlinear-systems`) |
| Rational arithmetic | 2/3 | **5** Exact fraction arithmetic, normalization and ordering (`rational-values`)<br>**5** Ratios, proportions and rates (`rational-ratios`)<br>**—** Rational equations with denominator restrictions (`rational-equations`) |
| Real arithmetic | 0/3 | **—** Exact radicals, algebraic numbers and comparisons (`real-algebraic`)<br>**—** Real polynomial and rational inequalities (`real-inequalities`)<br>**—** Piecewise and absolute-value equations (`real-absolute`) |
| Polynomial algebra | 0/4 | **—** Expansion and identities over specified coefficient domains (`polynomial-identities`)<br>**—** Division, factorization and multiplicities (`polynomial-factors`)<br>**—** Cubic, quartic and higher degree roots with a specified answer domain (`polynomial-roots`)<br>**—** Multivariate and parameterized polynomial systems (`polynomial-systems`) |
| Linear algebra | 0/4 | **—** Spans, independence, bases and dimensions (`linear-spaces`)<br>**—** Linear systems over fields, rank and null spaces (`linear-systems`)<br>**—** Matrix operations, determinants and inverses (`linear-matrices`)<br>**—** Eigenvalues, eigenvectors and diagonalization (`linear-spectra`) |
| Geometry | 0/3 | **—** Euclidean plane constructions, congruence and similarity (`geometry-plane`)<br>**—** Coordinate loci, distances and intersections (`geometry-coordinate`)<br>**—** Volumes, surfaces and spatial intersections (`geometry-solid`) |
| Trigonometry | 0/3 | **—** Triangle lengths and angles (`trigonometry-triangles`)<br>**—** Trigonometric identities on declared domains (`trigonometry-identities`)<br>**—** Periodic equations and restricted intervals (`trigonometry-equations`) |
| Calculus | 0/3 | **—** Limits and one-sided behavior (`calculus-limits`)<br>**—** Differentiation and extrema (`calculus-derivatives`)<br>**—** Antiderivatives and definite integrals (`calculus-integrals`) |
| Sequences and series | 0/3 | **—** Recurrences and closed forms (`sequence-recurrences`)<br>**—** Finite summation identities (`sequence-sums`)<br>**—** Infinite sums and convergence (`sequence-convergence`) |
| Probability | 2/3 | **5** Event spaces, conditioning and independence (`probability-events`)<br>**—** Discrete and continuous distributions (`probability-distributions`)<br>**5** Expectation, variance and covariance (`probability-moments`) |
| Statistics | 2/3 | **5** Estimators and sampling distributions (`statistics-estimation`)<br>**—** Hypothesis tests and intervals with explicit assumptions (`statistics-inference`)<br>**5** Regression and residuals (`statistics-regression`) |
| Advanced combinatorics | 0/3 | **—** Symbolic counting identities and inclusion-exclusion (`combinatorics-counting`)<br>**—** Generating functions and coefficient extraction (`combinatorics-generating`)<br>**—** Counting up to symmetry (`combinatorics-symmetry`) |
| Graph theory | 3/3 | **5** Coloring arbitrary finite graphs (`graph-colorings`)<br>**5** Paths, connectivity and trees (`graph-paths`)<br>**5** Flows, cuts and matchings (`graph-flows`) |
| Differential equations | 0/2 | **—** Ordinary differential equations with initial or boundary data (`ode`)<br>**—** Partial differential equations with domains and boundary data (`pde`) |
| Abstract algebra | 0/3 | **—** Group operations, subgroups and homomorphisms (`groups`)<br>**—** Rings, ideals and quotient structures (`rings`)<br>**—** Field operations and extensions (`fields`) |
| Mathematical analysis | 0/3 | **—** Continuity and uniform convergence (`analysis-continuity`)<br>**—** Compactness in metric spaces (`analysis-compactness`)<br>**—** Measurability and integration (`analysis-measure`) |
| Topology | 0/3 | **—** Open sets, bases and continuous maps (`topology-spaces`)<br>**—** Components and connectedness (`topology-connectedness`)<br>**—** Homeomorphisms and topological invariants (`topology-equivalence`) |
| Mathematical logic | 1/4 | **5** Propositional validity, equivalence and countermodels (`logic-entailment`)<br>**—** First-order reasoning with explicit theories (`logic-quantifiers`)<br>**—** Inductive definitions and induction proofs (`logic-induction`)<br>**—** Theorem generation and proof search in declared theories (`logic-conjectures`) |

## Workload

Probes count toward operational results. Declined probes expose limits outside the measured scope. Input declined means the question could not be generated. Search declined means the solver could not propose an answer. A checked refutation counts as a match only when the benchmark expects one.

| Family | Tier | Benchmark | Matched | Other outcomes |
|---|---|---|---:|---|
| integer-bands | core | 0 ≤ x ≤ n, including an empty interval | 24/24 | — |
| integer-bands | boundary | nx ≤ −1 with zero and both signs | 24/24 | — |
| integer-bands | scale | Interval of width 10³⁰ | 1/1 | — |
| integer-bands | composition | Reflected lower bound, intersection and shift | 1/1 | — |
| integer-unions | probe | Two disjoint half-lines | 1/1 | — |
| integer-squares | core | x² = n over all integers | 24/24 | — |
| integer-squares | boundary | Immediately around a perfect square | 3/3 | — |
| integer-squares | scale | x² = 10³⁰ | 1/1 | — |
| integer-quadratics | probe | x² + x = 6 over all integers | 1/1 | — |
| finite-products | core | Ordered nonnegative splits with both coordinates in 0…n | 24/24 | — |
| finite-products | boundary | Explicitly list 256 rows | 1/1 | — |
| finite-products | scale | 64 × 64 assignments, diagonal solutions | 1/1 | — |
| finite-products | composition | Labels, Booleans, a table and an integer threshold | 2/2 | — |
| finite-products | probe | Explicitly list 257 rows | 1/1 | — |
| finite-products | probe | Count 4,097 candidate assignments | 1/1 | — |
| integer-lines | core | 2x + 3y = n with nonnegative pack counts | 24/24 | — |
| integer-lines | boundary | 4x + 6y = n with no sign restrictions | 16/16 | — |
| integer-lines | scale | One million items in packs of two or three | 1/1 | — |
| integer-lines | composition | Two equations, both lower bounds and a fixed remainder | 1/1 | — |
| integer-lines | composition | Define y = x + 1 and transport a maximum | 2/2 | — |
| integer-regions | probe | x + y ≤ 10 with two free nonnegative integers | 1/1 | — |
| graph-colorings | probe | Color a triangle using three integer labels | 1/1 | — |
| logic-entailment | core | Implication, equivalence and weighted bit costs | 24/24 | — |
| logic-entailment | boundary | Free bits, negation, tautology and a vacuous entailment | 6/6 | — |
| logic-entailment | scale | 100 bits with no consecutive true values | 1/1 | — |
| logic-entailment | composition | Two dependent definitions preserve the model count | 3/3 | — |
| logic-entailment | composition | A two-choice label and a two-choice integer become independent bits | 2/2 | — |
| finite-sets | core | Subsets of at most n labels with signed weights and an inclusion claim | 24/24 | — |
| finite-sets | boundary | Projection across an empty universe and an empty set | 6/6 | — |
| finite-sets | scale | Partition 40 consecutive vertices among three colors with disjoint neighboring rows | 1/1 | — |
| finite-sets | scale | Choose exactly eight members of a sixteen-element set | 1/1 | — |
| finite-sets | composition | Count relations by domain size after inverse, composition and projection | 6/6 | — |
| finite-sets | composition | Extend each set with its complement and their Cartesian product | 3/3 | — |
| graph-colorings | core | Two-color a path with at most n red vertices, signed costs and a claim about the middle vertex | 24/24 | — |
| graph-colorings | boundary | The empty coloring with no vertices and no colors | 4/4 | — |
| graph-colorings | boundary | One isolated vertex without any colors | 3/3 | — |
| graph-colorings | boundary | A loop rules out every coloring even with a nonempty palette | 2/2 | — |
| graph-colorings | boundary | An isolated vertex and both orientations of one edge with exactly n colors in use | 3/3 | — |
| graph-colorings | scale | Proper colorings of the 30-cycle using all three labeled colors | 1/1 | — |
| graph-colorings | composition | Choose n directed edges on two vertices and color the symmetric closure | 8/8 | — |
| graph-colorings | composition | Recover color classes and the used palette without changing counts or claims | 6/6 | — |
| finite-permutations | core | Arrange AAB with at most n copies of B in the first two positions, signed costs and a claim about the last position | 24/24 | — |
| finite-permutations | boundary | Permutations of three symbols with exactly n fixed points and an inverse claim | 16/16 | — |
| finite-permutations | boundary | The empty permutation on an empty alphabet | 3/3 | — |
| finite-permutations | boundary | No positions and one symbol requested n times | 4/4 | — |
| finite-permutations | boundary | Request n copies of A and four of B in three positions, including a balanced negative count | 2/2 | — |
| finite-permutations | scale | Arrange 32 indistinguishable copies of each of two symbols in 64 positions | 1/1 | — |
| finite-permutations | scale | Arrange 7 distinct symbols once each | 1/1 | — |
| finite-permutations | probe | Arrange 8 distinct symbols once each | 1/1 | — |
| finite-permutations | composition | Balanced arrangements constrained by proper coloring of a path | 3/3 | — |
| finite-permutations | composition | Derive inverse positions and the set of A positions while preserving counts and claims | 6/6 | — |
| graph-paths | core | Choose forward edges from 0 to 2 with budget n, signed costs and a claim that the direct edge is necessary | 24/24 | — |
| graph-paths | boundary | Vacuous connectivity, no cycle and no tree on zero vertices | 3/3 | — |
| graph-paths | boundary | Allow a loop on a singleton and test whether the graph is a tree | 4/4 | — |
| graph-paths | boundary | Strongly connected directed graphs on three vertices with exactly n loops | 2/2 | — |
| graph-paths | boundary | List three-vertex simple paths in a directed graph with a two-cycle, allowing vertex 2 at most n times | 9/9 | — |
| graph-paths | scale | Labeled undirected trees on four vertices by degree of vertex zero | 3/3 | — |
| graph-paths | scale | Acyclic directed graphs on four vertices with outdegree of vertex zero at most three | 1/1 | — |
| graph-paths | scale | Subgraphs of the 28 forward edges on eight vertices that connect vertex 0 to vertex 7 | 1/1 | — |
| graph-paths | probe | Acyclic directed graphs on five vertices with outdegree of vertex zero at most four | 1/1 | — |
| graph-paths | composition | Combine simple paths and permutations with a prescribed starting vertex | 4/4 | — |
| graph-paths | composition | Derive the reachability relation and the destinations of vertex zero while preserving counts and the acyclicity claim | 6/6 | — |
| graph-flows | core | Send n units over a direct link and a two-hop alternative with signed costs and a bypass claim | 24/24 | — |
| graph-flows | boundary | Two units per arc, with one encoding per quantity | 12/12 | — |
| graph-flows | boundary | No arcs between two terminals | 2/2 | — |
| graph-flows | boundary | An opposing arc and a self-loop preserve zero-net circulations | 3/3 | — |
| graph-flows | scale | Choose 32 of 64 individually labeled parallel links | 1/1 | — |
| graph-flows | scale | Partial bipartite matchings on 6 by 6 vertices with at most one assignment for the first worker | 1/1 | — |
| graph-flows | probe | Partial bipartite matchings on 7 by 7 vertices with at most one assignment for the first worker | 1/1 | — |
| graph-flows | composition | Maximize source throughput on a capacitated network with a bottleneck | 2/2 | — |
| graph-flows | composition | Minimize capacity across a directed cut in the same network | 2/2 | — |
| graph-flows | composition | Add the outgoing arcs of a cut without duplicating assignments | 6/6 | — |
| integer-quadratics | core | 2x² − 4x + n = 0 for negative, zero, square and nonsquare discriminants | 32/32 | — |
| integer-quadratics | boundary | nx² + 2x − 4 = 0 through a change in degree | 12/12 | — |
| integer-quadratics | boundary | All integers or none when both variable coefficients vanish | 16/16 | — |
| integer-quadratics | boundary | One integral root or none for −6x² + nx + 2 = 0 | 16/16 | — |
| integer-quadratics | scale | Two roots separated by 10³⁰ with either sign | 8/8 | — |
| integer-quadratics | composition | Multiply two translated factors, merging coincident roots | 3/3 | — |
| integer-powers | core | x⁴ = n over the integers, including exact and inexact fourth powers | 32/32 | — |
| integer-powers | boundary | Negative, inexact and positive cube roots | 9/9 | — |
| integer-powers | boundary | xⁿ = 1 for signed exponents, including the identity at zero | 25/25 | — |
| integer-powers | boundary | Exact reciprocal cubes must be integer units | 9/9 | — |
| integer-powers | scale | Large exponents in both directions, up to 10³⁰ | 8/8 | — |
| integer-powers | scale | Integer roots immediately below, at and above 2⁹⁹ | 6/6 | — |
| integer-powers | composition | One parameter fixes exponent, target and bound in xⁿ = n | 12/12 | — |
| integer-unions | core | Remove 1 from [0,n], including empty, singleton and disconnected results | 24/24 | — |
| integer-unions | boundary | Overlapping, touching and separated rays with neither extremum | 24/24 | — |
| integer-unions | boundary | Union of [0,4] and [n,n+3] with shared endpoints and adjacency | 10/10 | — |
| integer-unions | scale | Exclude zero from [−10³⁰,10³⁰] without expanding the remaining integers | 5/5 | — |
| integer-unions | composition | Reflect and translate the nonnegative integers excluding 2 through 4 | 15/15 | — |
| rational-values | core | Distinct defined values of 1/n, 2/(2n) and n/n, including a zero divisor | 24/24 | — |
| rational-values | boundary | Negative denominators, absolute values, cancellation to zero and undefined alternatives | 18/18 | — |
| rational-values | boundary | An undefined upper bound on a live set, a strict guard and exact equality | 12/12 | — |
| rational-values | scale | Separate (n+1)/n and n/(n−1) at n = 10³⁰ and normalize a 61-digit numerator | 5/5 | — |
| rational-values | composition | Clamp n/3 between 1/2 and 3/2 and compare with its complement in 2 | 18/18 | — |
| rational-ratios | core | A quantity x has rate x/n equal to 2 or n, including undefined rates and coincident answers | 24/24 | — |
| rational-ratios | boundary | The ratio 0/x equals zero off the pole and never equals one | 16/16 | — |
| rational-ratios | composition | Intersect two identities, retaining both excluded denominators when their zeros differ | 15/15 | — |
| rational-ratios | boundary | Recover the denominator in 180/x = n/2 with zero, negative and fractional rates | 16/16 | — |
| rational-ratios | scale | Solve (nx+2)/(x+n) = 1/n for both signs of 10³⁰ | 12/12 | — |
| rational-ratios | composition | The second alternative can restore the missing point of x/x = 1 | 8/8 | — |
| probability-events | core | Two conditional shares with a null condition, equal weights and a strict imbalance | 24/24 | — |
| probability-events | boundary | One negative or undefined weight invalidates even a query on another outcome | 12/12 | — |
| probability-events | boundary | Zero total mass, zero-probability events and independence conditioned on a null event | 10/10 | — |
| probability-events | composition | Two bits can be independent before conditioning and dependent after excluding the final outcome | 18/18 | — |
| probability-events | composition | Two equivalent Boolean expressions on weighted outcomes with repeated indices | 8/8 | — |
| probability-events | scale | Resolve a difference of one in the weights of two outcomes at 10³⁰ | 6/6 | — |
| probability-moments | core | Mean, variance and covariance of a two-outcome payoff with partial and signed scaling | 32/32 | — |
| probability-moments | boundary | Missing values on null outcomes are irrelevant, while positive weight invalidates only the affected queries | 15/15 | — |
| probability-moments | boundary | Undefined weight, zero mass and a deterministic negative value on the only positive outcome | 12/12 | — |
| probability-moments | composition | Symmetry under variable exchange, translation invariance and a nonlinear pair with zero covariance | 10/10 | — |
| probability-moments | composition | Distinct denominators in the two variables and the weight vector | 10/10 | — |
| probability-moments | scale | Recover variance 1/4 and covariance -1/4 from values of magnitude 10³⁰ differing by one | 6/6 | — |
| statistics-regression | core | Distinct identifiable slope and intercept as two predictor locations coincide or separate | 24/24 | — |
| statistics-regression | boundary | With one predictor location, the intercept and residual at zero are identifiable only when that location is zero | 10/10 | — |
| statistics-regression | composition | Every minimizing line agrees on its prediction at the center, residual and loss despite the free slope | 10/10 | — |
| statistics-regression | composition | Scaling weights changes the weighted sum of squared residuals but preserves the line, mean loss and R² | 12/12 | — |
| statistics-regression | boundary | An undefined observation matters at positive weight, negative weights are invalid and a constant response has undefined R² | 12/12 | — |
| statistics-regression | boundary | Partial rational weights, fractional observations and an undefined prediction beside defined queries | 10/10 | — |
| statistics-regression | scale | Recover slope two from adjacent predictor values near both signs of 10³⁰ and extrapolate one step | 12/12 | — |
| statistics-estimation | core | Reachable means of two independent binary draws as a weight goes from invalid to zero to positive | 24/24 | — |
| statistics-estimation | boundary | Ties accumulate mass and a missing estimate matters only at positive weight | 10/10 | — |
| statistics-estimation | boundary | Undefined weight, zero mass and a proper rational distribution with one undefined query | 12/12 | — |
| statistics-estimation | composition | Compare bias, variance, squared and absolute error of a sample mean at two targets | 10/10 | — |
| statistics-estimation | composition | Compare point mass with the inclusive cumulative probability for a shifted maximum | 12/12 | — |
| statistics-estimation | scale | Exact probability of a mean of one half across 4,294,967,296 equally weighted ordered binary samples | 1/1 | — |

Generated by `cargo run --locked -- measure --write`. CI replays the workload and checks this table on every push and pull request.
