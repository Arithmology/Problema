# Mathematical coverage standard · Edition 21

[Current register](../docs/coverage.md) · [Catalog](catalog.json) · [Workload](benchmarks.json) · [Results](results.json)

**Can the engine generate, solve and certify a class of problems?** This is a
different question from [instance coverage](../docs/specification.md), which asks
whether a particular problem has a feasible assignment.

The catalog is Problema's target list. Edition 1 takes the four initial
classes and the eighteen proposed extensions and divides them into 66 families.
Each family has one permanent identifier and one primary area. The partition
is a project decision. It makes no claim to count all of mathematics or to
weight families by difficulty or use.

Edition 2 preserves the catalog and all 156 original checks. It adds 36
checks for propositional logic covering the eight roles, skipped variables,
a 100-bit count, chained definitions and a two-choice finite encoding.
The [edition tests](../src/standard/tests.rs) pin both workloads.

Edition 3 retains those 192 checks and adds 41 for finite sets and
relations. They cover all eight roles, empty axes, cardinality, an
assignment of 40 vertices to three colors, shared witnesses in relational
composition and two chained definitions. Graph coloring keeps its own
qualification requirements.

Edition 4 preserves all 233 earlier checks, including the original
triangle probe. It adds 51 checks for proper graph coloring. The core
varies a color quota across empty, unique and multiple solutions.
Other cases cover empty axes, loops, an isolated vertex, a 30-cycle
using every color, variable edges and two derived tables.

Edition 5 retains the 284 earlier checks and adds 61 for permutations
and multiset arrangements. Cases include repeated symbols, fixed points,
inconsistent counts, an empty permutation, 64 positions, a coloring
constraint and chained definitions. The eight-symbol probe measures
the diagram limit separately from the required seven-symbol count.

Edition 6 retains all 345 earlier checks and adds 58 for graph paths,
connectivity and trees. Cases include indirect reachability, loops, an
empty graph, simple paths, labeled trees by degree, acyclic graphs,
an ordered network with 28 possible edges and two derived relations.
The five-vertex acyclicity probe measures a diagram limit.

Edition 7 preserves all 403 earlier checks and adds 54 for flows,
cuts and matchings. The workload covers integer capacities, reverse
arcs, loops, parallel links, a bottleneck with matching primal and dual
values, partial assignments and derived cut boundaries. The seven-by-seven
matching probe tests the search limit.

The eight-symbol, five-vertex and seven-by-seven probes all exceed the
original diagram budget. They now require certified answers in the
[regression tests](../src/standard/tests.rs). The workloads are unchanged.

Edition 8 preserves all 457 earlier checks and adds 87 for general
integer quadratics. They include changes of degree, constant equations,
partial divisibility, translated factors and roots separated by $10^{30}$.

Edition 9 keeps all 544 earlier checks and adds 101 for exact powers.
The cases cover negative, zero and positive exponents, neighboring targets,
exponents of magnitude $10^{30}$ and a shared parameter for the exponent,
target and bound.

Edition 10 retains all 645 earlier checks and adds 78 for integer unions.
The five suites cover removal of a singleton, overlapping and touching
intervals, two infinite tails, a gap in a translated reflection and exact
counting across $2\times10^{30}$ remaining integers.

Edition 11 preserves all 723 earlier checks and adds 77 for exact rational
values. The five suites cover signed denominators, equivalent expressions,
zero divisors, partial bounds, guarded values, nested extrema and two
fractions separated by $1/(n(n-1))$ at $n=10^{30}$.

Edition 12 retains all 800 previous checks and adds 91 for ratios,
proportions and rates. The six suites cover alternative rates, recovery
of an unknown denominator, zero divisors, intersecting identities,
restoring an excluded value and a solution with a 60-digit denominator.

Edition 13 preserves the previous 891 results and adds 78 checks for
finite probability spaces. Six suites cover conditional probabilities,
null events, partial weights, Boolean event operations, independence
before and after conditioning, and weights of $10^{30}$ and $10^{30}+1$.

Edition 14 preserves all 969 earlier results and adds 85 checks for
population moments. The six suites cover expectation, variance, covariance,
partial observations, zero and invalid weights, rational scaling,
a dependent pair with zero covariance and unit differences at $10^{30}$.

Edition 15 preserves all 1,054 earlier results and adds 90 checks for
weighted affine regression. Seven suites cover unique and nonunique fits,
identifiable predictions, signed residuals, partial observations, scaled
losses, constant responses and adjacent predictors near both signs of $10^{30}$.

Edition 16 preserves all 1,144 previous results and adds 69 checks for
estimators and sampling distributions. Six suites cover reachable means,
ties, undefined observations, normalization, risk, shifted maxima and an
exact point probability over $2^{32}$ ordered binary samples.

Edition 17 preserves all 1,213 earlier checks and adds 620 across ten
families. Each new family has six suites, a symbolic template with all
eight questions and separate completeness and composition theorems.
The table below gives the precise mathematical scope of each result.

Edition 18 preserves all 1,833 earlier checks and adds 585 across ten
families. Each has a symbolic template covering all eight questions,
separate completeness and composition proofs, and concrete tests of
boundaries, composition and scale.

Edition 19 preserves all 2,418 earlier checks and adds 623 across ten
families. Each has a symbolic template covering all eight questions,
separate completeness and composition proofs, and concrete tests of
boundaries, composition and scale.

Edition 20 preserves all 3,041 earlier checks and adds 607 across ten
families. Each has a symbolic template covering all eight questions,
separate completeness and composition proofs, and concrete tests of
boundaries, composition and scale.

Edition 21 preserves all 3,648 earlier checks and adds 421 across seven
families. Each has a symbolic template covering all eight questions,
separate completeness and composition proofs, and concrete tests of
boundaries, composition and scale.

## Units and denominators

- **Breadth.** For the catalog $F$, count each family at most once.
  Report $|\{f\in F : L(f)\ge 3\}|/|F|$ across the catalog and per area.
  Unassessed families stay in the denominator.
- **Expressiveness and generation.** A form is the public domain declaration
  and constraint tree with integer literals erased. Names, labels and
  operator structure remain. Count a form as generated when the output
  matches the independently instantiated public problem. All requests for
  roots of $x^2=n$ exercise one form. This is a structural measure. Equivalent
  rewrites can have different forms.
- **Operational results.** One cell is a benchmark, one parameter value and
  one question. Every planned cell stays in the denominator at every stage,
  including limits and failures. The numerator counts cells that reached
  the stage. Results are reported by family and question. There is no
  extrapolation to unsampled inputs.
- **Scale and composition.** Report explicit size, boundary and composition
  cases beside ordinary cases. A large number earns one check. A successful
  composition demonstrates that combination only.

## Cumulative levels

| Level | Minimum evidence |
|---|---|
| — Unassessed | No benchmark assigned. This is separate from zero. |
| 0 Unsupported | Assessed with no matched answer on an inhabited instance. |
| 1 Demonstrated | At least one such answer has passed both checkers. |
| 2 Systematic | A core template with at least two distinct parameter values passes every concrete cell and has a checked all-parameter proof for every required question. |
| 3 Measured | The core includes empty, singleton and multiple-solution cases, a positive inhabited answer per role, and both a true and a false universal claim on inhabited cases. All required boundary, scale and composition checks pass. Only declared probes may be declined. |
| 4 Complete | A checked theorem covers every input and required question of the independently defined fragment, including the path from input to a resolved result. |
| 5 Composable | Checked closure and preservation theorems extend level 4 to every permitted composition of the declared transformations. |

The project counts level 3 or higher as **supported within the stated scope**.
A level 3 result is benchmark evidence. Even passing every concrete test
and proving every tested template leaves a gap between those templates
and the entire input language.

## Typed proofs

For a declared input set $I$, question set $Q(i)$ and reference meaning $R(i,q)$, level 4
requires a total procedure and a proof for every $i\in I$ and $q\in Q(i)$
that it produces a faithful reading, checked feasibility and a
[resolved outcome](../docs/specification.md#universal-families). Unknown cannot
satisfy that obligation. Level 5 additionally requires closure of $I$ and
transport of those judgments for every allowed transformation sequence,
including multiplicity, objectives and claims where applicable. These
obligations need precise, potentially restricted fragments. Some broad
targets may have [inherent limits](../docs/specification.md#5-why-the-verifier-may-return-unknown).

The [assessor](../src/standard/grade.rs) checks two propositions against the named
[reference and executable solver](../Problema.lean) for each family.
It requires the expected signatures, including arbitrary types or dimensions,
before replaying the proofs with Lean and Nanoda. The [results](results.json)
record the toolchain, theorem names and exact axiom sets. Failed replay stops
publication. A successful replay can only promote an existing level 3 result.

| Family | Input to the completeness theorem | Objective and universal claim |
|---|---|---|
| `integer-bands` | Every tree of affine bounds, intersection, translation, reflection and the unrestricted line | Identity and an integer upper bound |
| `integer-unions` | Every finite Boolean combination of affine bounds on one integer, with translations and reflections | Identity and an integer upper bound |
| `integer-squares` | Every integer radicand in $x^2=n$ | Identity and an integer upper bound |
| `integer-powers` | Every integer exponent and target in $x^m=n$, with $x^0=1$ and exact reciprocals | Identity and an integer upper bound |
| `integer-quadratics` | Every integer triple $a,b,c$ in $ax^2+bx+c=0$, including zero coefficients | Identity and an integer upper bound |
| `rational-values` | Every finite list of exact rational expressions with arithmetic, order tests, guards, extrema and partial division | Order of the rational values and an upper bound given by another expression |
| `rational-ratios` | Every finite conjunction and disjunction of $(ax+b)/(cx+d)=r$ over one rational unknown, with exact or undefined coefficients and rates | Rational order and an exact or undefined upper bound |
| `probability-events` | Every finite list of optional rational weights and queries for probabilities and pairwise independence of events, optionally conditioned on another event | Rational order on defined probabilities and indicators, with an exact or undefined upper bound |
| `probability-moments` | All finite lists of optional rational weights and queries for expectation, population variance and covariance on aligned columns | Rational order on defined moments and an exact or undefined upper bound |
| `statistics-estimation` | Finite weighted rational samples, arbitrary total maps, independent combinations and repeated draws, with support, probabilities, moments, bias and losses | Rational order on distinct defined results, with an exact or undefined upper bound |
| `statistics-regression` | All finite weighted rational data for one affine predictor, including singular fits, predictions, residuals, losses and $R^2$ | Rational order on distinct results identified by all minimizers, with an exact or undefined upper bound |
| [`statistics-inference`](../Problema/Inference.lean) | Finite weighted models with rational labels and a fixed score and level, including exact tests, power, inverted confidence sets and interval bounds | Rational order on distinct defined results and an optional upper bound |
| [`sequence-sums`](../Problema/Summation.lean) | Finite sums of geometrically weighted polynomials along affine grids, sums and differences of series, and forward differences of total rational sequences | Rational order on distinct defined results and an optional upper bound |
| [`geometry-coordinate`](../Problema/Coordinate.lean) | Rational plane points and affine loci, unique intersections, perpendicular projections, incidence and squared distances | Rational order on distinct defined results and an optional upper bound |
| [`linear-matrices`](../Problema/Matrix.lean) | Rectangular rational matrices with compatible shapes, natural powers and transposes, with determinants and two-sided inverses for orders through three | Rational order on distinct defined results and an optional upper bound |
| [`polynomial-identities`](../Problema/Polynomial.lean) | Rational multivariate polynomial expressions in any finite dimension, exact identities, coefficients and values | Rational order on distinct defined results and an optional upper bound |
| [`sequence-recurrences`](../Problema/Recurrence.lean) | Any finite system of simultaneous rational affine updates, observed through affine forms at natural indices | Rational order on distinct defined results and an optional upper bound |
| [`combinatorics-counting`](../Problema/CountingSieve.lean) | Words and injections on a finite alphabet hitting exactly a requested number of possibly overlapping groups | Rational order on distinct defined results and an optional upper bound |
| [`combinatorics-generating`](../Problema/Generating.lean) | Ordinary rational generating series built from finite lists, pointwise combinations, products, natural powers and formal division with a nonzero constant divisor term | Rational order on distinct defined results and an optional upper bound |
| [`probability-distributions`](../Problema/Distribution.lean) | Finite mixtures of atoms and bounded uniform laws, cumulative cuts, interval probabilities and lower quantiles at rational levels | Rational order on distinct defined results and an optional upper bound |
| [`topology-spaces`](../Problema/Topology.lean) | Arbitrary finite topologies generated by subbases, point neighborhoods, interiors, closures, bases and continuous maps | Rational order on distinct defined results and an optional upper bound |
| [`linear-systems`](../Problema/LinearSystem.lean) | Arbitrary rectangular rational systems, consistency, uniqueness, rank, nullity and coordinates of solutions and null vectors with prescribed free entries | Rational order on distinct defined results and an optional upper bound |
| [`linear-spaces`](../Problema/Subspace.lean) | Spans of finite lists of rational vectors, independence, dimension, orthogonal bases, projections and squared distances | Rational order on distinct defined results and an optional upper bound |
| [`linear-spectra`](../Problema/Spectrum.lean) | Rational eigenvalues, eigenvectors, diagonalizations and spectral projections of rational 2 × 2 matrices | Rational order on distinct defined results and an optional upper bound |
| [`polynomial-factors`](../Problema/Factors.lean) | Univariate rational polynomials, Euclidean division, divisibility, linear factor multiplicities and verification of supplied factorizations | Rational order on distinct defined results and an optional upper bound |
| [`polynomial-roots`](../Problema/PolynomialRoot.lean) | All rational or integer roots of nonzero univariate rational polynomials and detection of the identically zero case | Rational order on distinct defined results and an optional upper bound |
| [`combinatorics-symmetry`](../Problema/Symmetry.lean) | Rotation and dihedral orbits of words on finite alphabets, with sums and products of orbit counts | Rational order on distinct defined results and an optional upper bound |
| [`topology-connectedness`](../Problema/Connected.lean) | Connected components of subspaces of arbitrary finite topologies, clopen counts and connectedness | Rational order on distinct defined results and an optional upper bound |
| [`topology-equivalence`](../Problema/Homeomorphism.lean) | Homeomorphisms of finite spaces via comparison of specialization orders, possible images and separation and neighborhood invariants | Rational order on distinct defined results and an optional upper bound |
| [`logic-quantifiers`](../Problema/Quantified.lean) | Finite relational structures with partially specified tables, equality, nested quantifiers, model counting, witnesses and consequence | Rational order on distinct defined results and an optional upper bound |
| [`geometry-solid`](../Problema/Solid.lean) | Unions, intersections and differences of half-open rational boxes in three dimensions, with exact volume and surface area | Rational order on distinct defined results and an optional upper bound |
| [`integer-regions`](../Problema/IntegerRegion.lean) | Integer boxes with lower and upper bounds on the sum, exact population, lexicographic ranks and inverse ranks, and extrema of subset sums | Rational order on distinct defined results and an optional upper bound |
| [`integer-quantifiers`](../Problema/IntProjection.lean) | Nested quantification over integer difference constraints with affine dependence on a projected integer coordinate | Rational order on distinct defined results and an optional upper bound |
| [`integer-divisibility`](../Problema/Divisors.lean) | Signed divisibility expressions, gcd, lcm, exact division and simultaneous divisor and multiple sets in finite windows | Rational order on distinct defined results and an optional upper bound |
| [`integer-nonlinear-systems`](../Problema/Nonlinear.lean) | Conics in two integer coordinates restricted by a linear or monic quadratic equation on one integral linear form, with membership, infinitude and finite projections | Rational order on distinct defined results and an optional upper bound |
| [`rational-equations`](../Problema/Equation.lean) | Rational or integer solutions of equalities between two polynomial quotients, retaining every pole exclusion and detecting infinite solution sets | Rational order on distinct defined results and an optional upper bound |
| [`polynomial-systems`](../Problema/PolySystem.lean) | Rational solutions of monic triangular systems with coefficients polynomial in earlier coordinates, extra polynomial equalities and polynomial projections | Rational order on distinct defined results and an optional upper bound |
| [`geometry-plane`](../Problema/Plane.lean) | Ordered triples in the rational plane, congruence and similarity, reflection, oriented copies and unique circumcenters | Rational order on distinct defined results and an optional upper bound |
| [`real-algebraic`](../Problema/Radical.lean) | Arithmetic and exact comparisons in one quadratic extension with a nonnegative rational radicand, including square radicands in the formal algebra | Rational order on distinct defined results and an optional upper bound |
| [`real-inequalities`](../Problema/SignChart.lean) | Boolean combinations of signs of factored univariate rational functions over ordered fields, with open and closed endpoints, poles and extrema | Rational order on distinct defined results and an optional upper bound |
| [`real-absolute`](../Problema/Piecewise.lean) | Continuous piecewise affine functions with rational knots and coefficients, absolute values, isolated roots and flat intervals | Rational order on distinct defined results and an optional upper bound |
| [`trigonometry-triangles`](../Problema/Triangle.lean) | Ordered rational plane triangles with exact rational lengths, ratios, angles represented by sine and cosine, areas and radii where defined | Rational order on distinct defined results and an optional upper bound |
| [`trigonometry-identities`](../Problema/TrigIdentity.lean) | Polynomial expressions in sines and cosines of signed integer combinations of independent rational unit-circle points, identities and constant offsets | Rational order on distinct defined results and an optional upper bound |
| [`trigonometry-equations`](../Problema/Rotation.lean) | Simultaneous sine and cosine equations on bounded intervals of rational turns, with affine phases and unequal absolute rates in the first equation | Rational order on distinct defined results and an optional upper bound |
| [`calculus-limits`](../Problema/FunctionLimit.lean) | Finite left, right and two-sided limits of rational polynomial quotients at rational points, with separate left and right branches | Rational order on distinct defined results and an optional upper bound |
| [`calculus-derivatives`](../Problema/Derivative.lean) | Iterated derivatives of univariate rational polynomials at rational points, rational stationary points and strict local extrema | Rational order on distinct defined results and an optional upper bound |
| [`calculus-integrals`](../Problema/Integral.lean) | Oriented tagged Riemann integrals and anchored antiderivatives of polynomials over rational intervals with rational partitions | Rational order on distinct defined results and an optional upper bound |
| [`sequence-convergence`](../Problema/Convergence.lean) | Rational limits and sums of signed geometric modes with a certified vanishing tail or a telescoping difference | Rational order on distinct defined results and an optional upper bound |
| [`groups`](../Problema/Group.lean) | Finite multiplication tables, generated subgroups and homomorphisms with their kernels and images | Rational order on distinct defined results and an optional upper bound |
| [`rings`](../Problema/Ring.lean) | Finite associative unital rings with two-sided ideals, quotient classes, order, units and univariate equations | Rational order on distinct defined results and an optional upper bound |
| [`fields`](../Problema/Field.lean) | Finite field tables, nested arithmetic, subfields, embeddings and evaluation across field extensions | Rational order on distinct defined results and an optional upper bound |
| [`ode`](../Problema/ODE.lean) | Polynomial solutions of $y^{(n)}=P(t)$ over the rationals with derivative values or paired endpoint conditions, including definite integrals | Rational order on distinct defined results and an optional upper bound |
| [`pde`](../Problema/PDE.lean) | Polynomial solutions of $u_t+v(t)u_x=q(t)$ with a polynomial trace at a rational time, including both first partials | Rational order on distinct defined results and an optional upper bound |
| [`analysis-continuity`](../Problema/Continuous.lean) | Polynomial quotient branches at rational junctions and pointwise or uniform convergence of $Q(x)+P(x)x^k$ on closed rational intervals | Rational order on distinct defined results and an optional upper bound |
| [`analysis-compactness`](../Problema/Compact.lean) | Finite unions of rational tails $a+b/k$ for positive integers $k$, including isolated points, open ball covers and first uncovered terms | Rational order on distinct defined results and an optional upper bound |
| [`analysis-measure`](../Problema/Measure.lean) | Finite generated sigma algebras with nonnegative rational point weights, inner and outer measures and signed integrals of measurable functions | Rational order on distinct defined results and an optional upper bound |
| [`logic-induction`](../Problema/Induction.lean) | Finite guarded rules, least inductive closures, invariants, fixed points and derivation traces | Rational order on distinct defined results and an optional upper bound |
| [`logic-conjectures`](../Problema/Conjecture.lean) | Finite guarded Horn theories with minimal sufficient premise sets, least proof depths and countermodels | Rational order on distinct defined results and an optional upper bound |
| `finite-products` | Every typed tree of distinct lists, inclusive intervals, products and filters with a final Boolean constraint | Any integer cost and Boolean test |
| `integer-lines` | Every finite affine system with at most one free integer after equalities, including canonical remainder equalities | Any affine cost and conjunction of affine comparisons |
| `finite-sets` | Every finite list of sets and binary relations with arbitrary finite dimensions | Any integer cost and Boolean test on the assignment |
| `finite-permutations` | Any finite position and symbol universes, integer multiplicities and a Boolean condition on the arrangement | Any integer cost and Boolean claim on the position-to-symbol function |
| `graph-colorings` | Every finite adjacency relation and finite palette, with any Boolean condition on the coloring function | Any integer cost and Boolean claim on that function |
| `graph-paths` | Any finite grid schema with graph tests on fixed or variable relations, Boolean combinations and side conditions | Any integer cost on assignments and any graph test as a claim |
| `graph-flows` | Finite grid schemas with directed integer flows, cuts, bipartite matchings, Boolean combinations and side conditions | Any integer objective and any network test on the assignment |
| `logic-entailment` | Every finite number of bits and Boolean predicate on them | Additive integer weights and any Boolean claim |

[Level 5](../Problema/Composition.lean) covers each input followed by any finite
sequence of changes admitting a left inverse. Examples include reflection,
coordinate swaps, adding a function of other coordinates and defining a new
coordinate. The image condition excludes extra rows. Appending another
sequence preserves the generated specification and the executable solver.
This permits changing the row type. Arbitrary intersections that remove
solutions, lossy projections and combinations of unrelated problems are
outside this preservation claim. Product and filter trees themselves are
covered by the finite input theorem.

The proof boundary is the typed mathematical input. The Rust JSON parser,
text interpretation, search heuristics, available memory and runtime remain
separate concerns. The finite theorem allows any finite size. The CLI
checks the 257-row listing in blocks and certifies the 4,097-element range
by its length. Explicit search remains bounded. The [Boolean](../docs/guide.md#propositional-logic) and [set](../docs/guide.md#finite-sets-and-relations) interfaces have separate diagram budgets. See the [proof argument](../docs/specification.md#typed-completeness-and-composition)
and [runnable examples](../examples/Compositions.lean).

### Adding a family

1. Specify the input grammar, membership test, independent meaning and question
   profile. Include boundary cases and intended transformations up front.
2. Build the benchmark evidence. Implement a total solver whose decisions
   carry proofs for the original predicates, including negative outcomes.
3. Prove agreement with the reference. For this question profile,
   `Standard.certify` supplies the common composition argument. Any additional
   transformations need their own closure and preservation laws.
4. For a finite rational family, add the matching translation in
   [registered.rs](../src/manifest/rational/registered.rs). The
   [family registry](../src/fragments.rs) binds it by module name at build
   time. Each expression must vanish exactly on its branch of the image.
   Return no branches for an empty image. Use only the family input, never
   a proposed answer. The registry test checks the example, and the
   [manifest test](../tests/manifest.rs) checks every published question.
   Run it with `NIETSLOV=/path/to/nietslov cargo test --test manifest` to
   compile the declarations in the receiving engine.
5. Register the actual theorem signatures, test the executable behavior and
   regenerate the table. Preserve the earlier benchmarks and review changes
   to the denominator separately.

## Evidence and failure rules

[Benchmarks](benchmarks.json) declare the mathematical input, parameter values,
questions, expected cardinality and which promises should be refuted. These
expectations are specified separately from the solver. A design recipe also
has an independently written target. The runner compares expanded questions
against direct substitution into that target or the plain template.

Each edition uses one integer parameter per template. Core templates exercise
`one`, `unique`, `all`, `count`, `min`, `max`, `classify` and `prove`.
For single integers the last role is restricted to upper bounds. New kinds
of mathematics can introduce their own question profiles in a new edition.
Define the profile before measuring the implementation.

1. **Generated** requires an exact match to the public input, including types.
2. **Proposed** requires an answer or a proposed refutation.
3. **Certified** requires full [verification](../src/verify.rs) in Lean and
   Nanoda. Positive results require fidelity, coverage, coherence, validity
   and joint release. Refutations require fidelity, coverage and a checked
   negation of the promise.
4. **Matched** additionally requires the expected feasibility and polarity.
   The runner compares exact counts, classifications and finite listing
   lengths where applicable. Witnesses and tied optima are checked against
   the original contract, so an arbitrary preferred answer cannot disqualify them.

Core and reverse-generation templates also run the [symbolic verifier](../src/family.rs).
All questions require the fidelity, coverage, resolution, verification and
joint coverage theorems. Reverse generation additionally requires the
`designed` theorem. These universal checks have their own denominator.

The `reformulation` totals count matched cells whose actual certificate uses
the `reformulate` or `arithmetic` rule and replays the additional `counted`
theorem. Blocked listings use the usual equality proof and earn no reformulation credit. The
`cross_family` subset uses the positions map from arrangements to subsets.
A product contributes once per question, regardless of the number of factors.
These measurements do not affect maturity grades. Compare elapsed times
and proof sizes separately with [reformulate](../examples/reformulation/README.md).

The JSON rows follow the order of `n` and the columns follow `roles`.
`answer` and `refuted` are matches. `input` and `search` indicate a declined
input or proposal. All 3,648 cells of the first 366 suites (editions 1–20)
must remain matched, including probes. Only later `probe` cases can decline.
`wrong-input`, `mismatch`, `timeout` and `unverified` fail the run at any tier.
A stage prefix identifies earlier failures. A failed verification batch
credits no certificates. Failed runs cannot refresh the register.

The [public resource limits](../docs/guide.md#finite-domains) apply, including
4,096 explicit finite assignments per batch and 64 KiB per certificate.
The repository workload can span many inputs. Its decoder checks the whole
collection for duplicate keys and enforces 64 KiB per compact suite. Verification
prepares batches of at most 32 concrete rows. One replay can share the library
lemmas between three full batches. If it fails, each batch is replayed alone.
The existing 90-second limit applies to every replay subprocess. Two to four
workers, depending on the machine, share the queue of suites. The order of the
workload is kept for form assignment and reporting. The CI job has a 30-minute
budget for the full workload. Timings depend on the machine and are excluded
from the reproducible snapshots.

## Updating the register

Run from the root of a built checkout.

```sh
cargo run --locked -- measure --write
git diff -- docs/coverage.md standard/results.json
cargo run --locked -- measure --check
```

Every invocation reruns the workload. Use `--json` for live results or no
arguments for Markdown. CI appends the live table to the job summary and
checks both tracked files byte for byte. A newly solved probe makes the
previous snapshot stale. Include the refreshed files in the same PR.

Change the catalog, question requirements, probes or expected results by
reviewing a new edition. Preserve family identifiers, explain changes in
scope and update the [edition tests](../src/standard/tests.rs) explicitly.
A changed denominator starts a new baseline. Never edit earned levels by hand.
