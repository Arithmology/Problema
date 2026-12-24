# Mathematical coverage · Edition 23

**Of 66 target families, 14 are proved for the whole target, 52 for a part of it and 0 not at all.** [Targets and proofs](#targets-and-proofs) names each part and what is missing.

Lean and Nanoda check all eight question types for every input inside those parts. For 66 families the proofs also cover every finite sequence of [reversible designs](../Problema/Composition.lean). These theorems concern the mathematical inputs. The JSON tools retain their resource limits.

**Operational results** · 4596/4596 checks matched expectations, including 939 certified refutations. Each check is one question at one parameter value.

**Certified reformulations** · 17/4596 checks used a verified counting plan, including 1 that translated between families. [Compare routes and replay solutions](../examples/reformulation/README.md).

These two counts describe the [fixed workload](../standard/benchmarks.json). A large input earns the same credit as a small one. See the [grading rules](../standard/README.md) and [machine-readable results](../standard/results.json).

## Targets and proofs

**Proved** is the input to the completeness theorem in the linked file. Some targets have more than one. **Missing** lists the pieces of the target outside that theorem. A target counts as whole only when nothing is missing. *Italics* mark questions no procedure can settle, or for which none is known. They never count as proved.

| Area | Target | Proved | Missing |
|---|---|---|---|
| Linear integer arithmetic | Intersections of affine bounds on one integer, including translations and reflections (`integer-bands`) | [Every tree of affine bounds, intersection, translation, reflection and the unrestricted line](../Problema/Standard.lean) | — |
|  | Finite unions and exclusions of integer intervals (`integer-unions`) | [Every finite Boolean combination of affine bounds on one integer, with translations and reflections](../Problema/Standard.lean) | — |
| Nonlinear integer arithmetic | All integer roots of x² = n (`integer-squares`) | [Every integer radicand in $x^2=n$](../Problema/Standard.lean) | — |
|  | General quadratic equations in one integer (`integer-quadratics`) | [Every integer triple $a,b,c$ in $ax^2+bx+c=0$, including zero coefficients](../Problema/Standard.lean) | — |
|  | Higher integer powers and exact roots (`integer-powers`) | [Every integer exponent and target in $x^m=n$, with $x^0=1$ and exact reciprocals](../Problema/Standard.lean) | — |
| Finite discrete mathematics | Constraints on products of integer ranges, Booleans and labels, including tables (`finite-products`) | [Every typed tree of distinct lists, inclusive intervals, products and filters with a final Boolean constraint](../Problema/Standard.lean) | — |
|  | Sets, subsets and set operations as first-class values (`finite-sets`) | [Every finite list of sets and binary relations with arbitrary finite dimensions](../Problema/Standard.lean) | — |
|  | Permutations and arrangements with repeated elements (`finite-permutations`) | [Any finite position and symbol universes, integer multiplicities and a Boolean condition on the arrangement](../Problema/Standard.lean) | — |
| Multivariable linear integer arithmetic | Affine systems with at most one free integer after equalities, including fixed remainders (`integer-lines`) | [Every finite affine system with at most one free integer after equalities, including canonical remainder equalities](../Problema/Standard.lean) | — |
|  | Coupled inequalities with two or more free integers (`integer-regions`) | [Integer boxes with lower and upper bounds on the sum, exact population, lexicographic ranks and inverse ranks, and extrema of subset sums](../Problema/IntegerRegion.lean) | Inequalities with arbitrary integer coefficients<br>Regions without finite bounds |
|  | Quantified linear formulas and projections (`integer-quantifiers`) | [Nested quantification over integer difference constraints with affine dependence on a projected integer coordinate](../Problema/IntProjection.lean) | Sums of several variables, arbitrary integer coefficients and divisibility, which complete Presburger arithmetic<br>Projections onto several coordinates |
| General integer arithmetic | Divisor sets, common divisors and common multiples (`integer-divisibility`) | [Signed divisibility expressions, gcd, lcm, exact division and simultaneous divisor and multiple sets in finite windows](../Problema/Divisors.lean) | Common multiples without a finite window<br>Primality tests and prime factorizations, such as whether a twelve-digit number is prime |
|  | Coupled nonlinear equations in several integers (`integer-nonlinear-systems`) | [Conics in two integer coordinates restricted by a linear or monic quadratic equation on one integral linear form, with membership, infinitude and finite projections](../Problema/Nonlinear.lean) | Quadratic equations in two integers without the extra restriction, such as Pell's equation<br>Higher degrees and more unknowns inside finite boxes<br>*No procedure decides whether an arbitrary polynomial system has an integer solution (Matiyasevich)* |
| Rational arithmetic | Exact fraction arithmetic, normalization and ordering (`rational-values`) | [Every finite list of exact rational expressions with arithmetic, order tests, guards, extrema and partial division](../Problema/Standard.lean) | — |
|  | Ratios, proportions and rates (`rational-ratios`) | [Every finite conjunction and disjunction of ratios of affine quantities equal to a rate, over one rational unknown or over several with an affine observed quantity, with exact or undefined coefficients and rates](../Problema/Proportions.lean) | Proportions with unknowns on both sides, such as $x/3 = 12/x$, which clear to polynomial equations |
|  | Rational equations with denominator restrictions (`rational-equations`) | [Rational or integer solutions of equalities between two polynomial quotients, retaining every pole exclusion and detecting infinite solution sets](../Problema/Equation.lean) | Several unknowns, such as $1/x+1/y=1/2$ |
| Real arithmetic | Exact radicals, algebraic numbers and comparisons (`real-algebraic`) | [Arithmetic and exact comparisons in one quadratic extension with a nonnegative rational radicand, including square radicands in the formal algebra](../Problema/Radical.lean) | Several radicals at once, nested radicals and higher roots<br>Real roots of arbitrary rational polynomials |
|  | Real polynomial and rational inequalities (`real-inequalities`) | [Boolean combinations of signs of factored univariate rational functions over ordered fields, with open and closed endpoints, poles and extrema](../Problema/SignChart.lean) | Polynomials that are not supplied as rational linear factors<br>Several variables |
|  | Piecewise and absolute-value equations (`real-absolute`) | [Continuous piecewise affine functions with rational knots and coefficients, absolute values, isolated roots and flat intervals](../Problema/Piecewise.lean) | Jumps between pieces<br>Pieces of higher degree |
| Polynomial algebra | Expansion and identities over specified coefficient domains (`polynomial-identities`) | [Rational multivariate polynomial expressions in any finite dimension, exact identities, coefficients and values](../Problema/Polynomial.lean)<br>[Multivariate polynomial expressions over the integers, the integers modulo $n$, the rationals, number fields, finite fields and towers of extensions of these by roots of monic polynomials, with exact identities, identities as functions on finite rings, coefficients and values](../Problema/RingPolynomial.lean) | Coefficient rings outside finite towers of monic extensions, such as rational functions, power series and $\mathbb{Z}[1/2]$ |
|  | Division, factorization and multiplicities (`polynomial-factors`) | [Univariate rational polynomials, Euclidean division, divisibility, linear factor multiplicities and verification of supplied factorizations](../Problema/Factors.lean) | Complete factorization into irreducible factors<br>Multiplicities of factors of higher degree<br>Several variables |
|  | Cubic, quartic and higher degree roots with a specified answer domain (`polynomial-roots`) | [All rational or integer roots of nonzero univariate rational polynomials and detection of the identically zero case](../Problema/PolynomialRoot.lean) | Irrational real roots<br>Complex roots |
|  | Multivariate and parameterized polynomial systems (`polynomial-systems`) | [Rational solutions of monic triangular systems with coefficients polynomial in earlier coordinates, extra polynomial equalities and polynomial projections](../Problema/PolySystem.lean) | Systems that are not supplied in triangular form<br>Real and complex solutions<br>Solutions as functions of a parameter<br>*No procedure is known that decides whether an arbitrary system has a rational solution* |
| Linear algebra | Spans, independence, bases and dimensions (`linear-spaces`) | [Spans of finite lists of rational vectors, independence, dimension, orthogonal bases, projections and squared distances](../Problema/Subspace.lean) | Fields other than the rationals |
|  | Linear systems over fields, rank and null spaces (`linear-systems`) | [Arbitrary rectangular rational systems, consistency, uniqueness, rank, nullity and coordinates of solutions and null vectors with prescribed free entries](../Problema/LinearSystem.lean)<br>[Rectangular systems over the integers modulo a prime, the rationals and their simple algebraic extensions, which include every number field and every finite field, with consistency, uniqueness, rank, nullity and coordinates of solutions and null vectors with prescribed free entries](../Problema/FieldSystem.lean) | Fields with transcendental elements, such as rational functions in a parameter |
|  | Matrix operations, determinants and inverses (`linear-matrices`) | [Rectangular rational matrices with compatible shapes, natural powers and transposes, with determinants and two-sided inverses of every order](../Problema/Matrix.lean) | Entries outside the rationals, such as finite fields and number fields |
|  | Eigenvalues, eigenvectors and diagonalization (`linear-spectra`) | [Rational eigenvalues, eigenvectors, diagonalizations and spectral projections of rational 2 × 2 matrices](../Problema/Spectrum.lean) | Matrices larger than 2 × 2<br>Irrational and complex eigenvalues |
| Geometry | Euclidean plane constructions, congruence and similarity (`geometry-plane`) | [Ordered triples in the rational plane, congruence and similarity, reflection, oriented copies and unique circumcenters](../Problema/Plane.lean) | Ruler and compass constructions with irrational coordinates |
|  | Coordinate loci, distances and intersections (`geometry-coordinate`) | [Rational plane points and affine loci, unique intersections, perpendicular projections, incidence and squared distances](../Problema/Coordinate.lean) | Intersections with circles and other conics<br>Irrational distances |
|  | Volumes, surfaces and spatial intersections (`geometry-solid`) | [Unions, intersections and differences of half-open rational boxes in three dimensions, with exact volume and surface area](../Problema/Solid.lean) | Solids with oblique faces, such as tetrahedra<br>Spheres, cylinders and cones |
| Trigonometry | Triangle lengths and angles (`trigonometry-triangles`) | [Ordered rational plane triangles with exact rational lengths, ratios, angles represented by sine and cosine, areas and radii where defined](../Problema/Triangle.lean) | Irrational lengths<br>Triangles given by sides and angles instead of coordinates |
|  | Trigonometric identities on declared domains (`trigonometry-identities`) | [Polynomial expressions in sines and cosines of signed integer combinations of independent rational unit-circle points, identities and constant offsets](../Problema/TrigIdentity.lean) | Quotients such as the tangent, with their excluded angles |
|  | Periodic equations and restricted intervals (`trigonometry-equations`) | [Simultaneous sine and cosine equations on bounded intervals of rational turns, with affine phases and unequal absolute rates in the first equation](../Problema/Rotation.lean) | Sums of different waves, such as $\sin x+\cos x=1$<br>Solutions that are not rational turns |
| Calculus | Limits and one-sided behavior (`calculus-limits`) | [Finite left, right and two-sided limits of rational polynomial quotients at rational points, with separate left and right branches](../Problema/FunctionLimit.lean) | Infinite limits and limits at infinity<br>Roots, exponentials, logarithms and trigonometric functions<br>*No procedure decides limits of arbitrary elementary expressions (Richardson)* |
|  | Differentiation and extrema (`calculus-derivatives`) | [Iterated derivatives of univariate rational polynomials at rational points, rational stationary points and strict local extrema](../Problema/Derivative.lean) | Quotients, roots, exponentials, logarithms and trigonometric functions<br>Irrational stationary points and extrema on closed intervals<br>Several variables<br>*No procedure decides extrema of arbitrary elementary expressions (Richardson)* |
|  | Antiderivatives and definite integrals (`calculus-integrals`) | [Oriented tagged Riemann integrals and anchored antiderivatives of polynomials over rational intervals with rational partitions](../Problema/Integral.lean) | Rational functions and elementary functions<br>Improper integrals<br>*No procedure decides which arbitrary elementary expressions have elementary integrals (Richardson)* |
| Sequences and series | Recurrences and closed forms (`sequence-recurrences`) | [Any finite system of simultaneous rational affine updates, observed through affine forms at natural indices](../Problema/Recurrence.lean) | Coefficients that depend on the index<br>Nonlinear recurrences<br>Closed forms as answers<br>*No procedure decides whether an arbitrary computable recurrence ever reaches a given value (Turing)* |
|  | Finite summation identities (`sequence-sums`) | [Finite sums of geometrically weighted polynomials along affine grids, sums and differences of series, and forward differences of total rational sequences](../Problema/Summation.lean) | Binomial, factorial and other hypergeometric terms<br>Closed forms as answers |
|  | Infinite sums and convergence (`sequence-convergence`) | [Rational limits and sums of signed geometric modes with a certified vanishing tail or a telescoping difference](../Problema/Convergence.lean) | Power laws, alternating series and power series<br>Irrational sums<br>*No procedure decides convergence of an arbitrary computable series (Turing)* |
| Probability | Event spaces, conditioning and independence (`probability-events`) | [Every finite list of optional rational weights and queries for probabilities and pairwise independence of events, optionally conditioned on another event](../Problema/Standard.lean) | Infinite probability spaces<br>Mutual independence of more than two events |
|  | Discrete and continuous distributions (`probability-distributions`) | [Finite mixtures of atoms and bounded uniform laws, cumulative cuts, interval probabilities and lower quantiles at rational levels](../Problema/Distribution.lean) | Infinitely many values, such as the geometric and Poisson distributions<br>Densities that vary within a piece, such as the exponential and normal |
|  | Expectation, variance and covariance (`probability-moments`) | [All finite lists of optional rational weights and queries for expectation, population variance and covariance on aligned columns](../Problema/Standard.lean) | Distributions with infinitely many values |
| Statistics | Estimators and sampling distributions (`statistics-estimation`) | [Finite weighted rational samples, arbitrary total maps, independent combinations and repeated draws, with support, probabilities, moments, bias and losses](../Problema/Standard.lean) | Samples from infinite or continuous distributions |
|  | Hypothesis tests and intervals with explicit assumptions (`statistics-inference`) | [Finite weighted models with rational labels and a fixed score and level, including exact tests, power, inverted confidence sets and interval bounds](../Problema/Inference.lean) | Tests and intervals for continuous models, such as the normal and Student's $t$ |
|  | Regression and residuals (`statistics-regression`) | [All finite weighted rational data for any number of affine predictors with an intercept, including rank-deficient designs, the coefficients, predictions and residuals shared by every minimizer, losses and $R^2$](../Problema/LeastSquares.lean) | Fits without an intercept, other criteria such as least absolute deviations, and nonlinear models |
| Advanced combinatorics | Symbolic counting identities and inclusion-exclusion (`combinatorics-counting`) | [Words and injections on a finite alphabet hitting exactly a requested number of possibly overlapping groups](../Problema/CountingSieve.lean) | Identities for every size at once, such as binomial sums<br>Partitions, surjections and other structures |
|  | Generating functions and coefficient extraction (`combinatorics-generating`) | [Ordinary rational generating series built from finite lists, pointwise combinations, products, natural powers and formal division with a nonzero constant divisor term](../Problema/Generating.lean) | Exponential generating functions<br>Algebraic series and composition |
|  | Counting up to symmetry (`combinatorics-symmetry`) | [Rotation and dihedral orbits of words on finite alphabets, with sums and products of orbit counts](../Problema/Symmetry.lean) | Arbitrary finite groups of permutations<br>Counts by the number of times each color is used |
| Graph theory | Coloring arbitrary finite graphs (`graph-colorings`) | [Every finite adjacency relation and finite palette, with any Boolean condition on the coloring function](../Problema/Standard.lean) | — |
|  | Paths, connectivity and trees (`graph-paths`) | [Any finite grid schema with graph tests on fixed or variable relations, Boolean combinations and side conditions](../Problema/Standard.lean) | — |
|  | Flows, cuts and matchings (`graph-flows`) | [Finite grid schemas with directed integer flows, cuts, matchings in any finite graph, Boolean combinations and side conditions](../Problema/Standard.lean) | — |
| Differential equations | Ordinary differential equations with initial or boundary data (`ode`) | [Every derivative at the initial time for systems $y_i^{(k_i)}=P_i(t,y,y',\ldots)$ of any size and order with polynomial right sides and rational initial values. At other times, the values of solutions that are polynomials in time](../Problema/Evolution.lean)<br>[Polynomial solutions of $y^{(n)}=P(t)$ over the rationals with derivative values or paired endpoint conditions, including definite integrals](../Problema/ODE.lean) | Values away from the initial time when the solution is not a polynomial in time<br>Endpoint conditions when the unknown is on the right-hand side<br>Equations not solved for the highest derivative, or whose right-hand side is not a polynomial<br>*No procedure decides how long the solution of an arbitrary polynomial system exists (Graça, Campagnolo and Buescu)* |
|  | Partial differential equations with domains and boundary data (`pde`) | [Every derivative at the initial time for systems $\partial_t^{k_i}u_i=P_i(t,x,u,\partial u,\ldots)$ of any size, order and number of space variables with polynomial right sides and initial data. At other times, the values of solutions that are polynomials in time](../Problema/Evolution.lean)<br>[Polynomial solutions of $u_t+v(t)u_x=q(t)$ with a polynomial trace at a rational time, including both first partials](../Problema/PDE.lean) | Values away from the initial time when the solution is not a polynomial in time<br>Boundary data on a domain<br>Equations not solved for the highest time derivative, or whose right-hand side is not a polynomial<br>*No procedure decides how long the solution of an arbitrary polynomial system exists (Graça, Campagnolo and Buescu)* |
| Abstract algebra | Group operations, subgroups and homomorphisms (`groups`) | [Finite multiplication tables, generated subgroups and homomorphisms with their kernels and images](../Problema/Group.lean) | Infinite groups, such as finitely generated abelian groups<br>Permutation and matrix groups given by generators<br>*No procedure decides equality of words in arbitrary finitely presented groups (Novikov and Boone)* |
|  | Rings, ideals and quotient structures (`rings`) | [Finite associative unital rings with two-sided ideals, quotient classes, order, units and univariate equations](../Problema/Ring.lean) | Infinite rings, such as the integers and polynomial rings with their ideals<br>*No procedure decides equality of words in arbitrary finitely presented rings (Markov and Post)* |
|  | Field operations and extensions (`fields`) | [Finite field tables, nested arithmetic, subfields, embeddings and evaluation across field extensions](../Problema/Field.lean) | Infinite fields, such as number fields and their extensions |
| Mathematical analysis | Continuity and uniform convergence (`analysis-continuity`) | [Polynomial quotient branches at rational junctions and pointwise or uniform convergence of $Q(x)+P(x)x^k$ on closed rational intervals](../Problema/Continuous.lean) | Functions beyond quotients of polynomials<br>Other sequences and series of functions<br>*No procedure decides continuity of arbitrary elementary expressions (Richardson)* |
|  | Compactness in metric spaces (`analysis-compactness`) | [Finite unions of rational tails $a+b/k$ for positive integers $k$, including isolated points, open ball covers and first uncovered terms](../Problema/Compact.lean) | Closed and bounded sets on the line and in space<br>Metrics other than the distance on the line |
|  | Measurability and integration (`analysis-measure`) | [Finite generated sigma algebras with nonnegative rational point weights, inner and outer measures and signed integrals of measurable functions](../Problema/Measure.lean) | Lebesgue measure and integrals on the line<br>Countable spaces |
| Topology | Open sets, bases and continuous maps (`topology-spaces`) | [Arbitrary finite topologies generated by subbases, point neighborhoods, interiors, closures, bases and continuous maps](../Problema/Topology.lean) | Infinite spaces, such as the line, products and quotients |
|  | Components and connectedness (`topology-connectedness`) | [Connected components of subspaces of arbitrary finite topologies, clopen counts and connectedness](../Problema/Connected.lean) | Infinite spaces, such as regions of the line and plane |
|  | Homeomorphisms and topological invariants (`topology-equivalence`) | [Homeomorphisms of finite spaces via comparison of specialization orders, possible images and separation and neighborhood invariants](../Problema/Homeomorphism.lean) | Infinite spaces, such as triangulated surfaces and their homology<br>*No procedure decides homeomorphism of triangulated spaces of dimension four and above (Markov)* |
| Mathematical logic | Propositional validity, equivalence and countermodels (`logic-entailment`) | [Every finite number of bits and Boolean predicate on them](../Problema/Standard.lean) | — |
|  | First-order reasoning with explicit theories (`logic-quantifiers`) | [Finite relational structures with partially specified tables, equality, nested quantifiers, model counting, witnesses and consequence](../Problema/Quantified.lean) | Theories with infinite models, such as dense orders and Presburger arithmetic<br>*No procedure decides validity in every structure (Church and Turing)* |
|  | Inductive definitions and induction proofs (`logic-induction`) | [Finite guarded rules, least inductive closures, invariants, fixed points and derivation traces](../Problema/Induction.lean) | Infinite inductive types, such as numbers, lists and trees<br>*No procedure decides every statement about the natural numbers (Church and Gödel)* |
|  | Theorem generation and proof search in declared theories (`logic-conjectures`) | [Finite guarded Horn theories with minimal sufficient premise sets, least proof depths and countermodels](../Problema/Conjecture.lean) | Clauses with variables and functions<br>Negation and equality<br>*No procedure decides provability in an arbitrary theory (Church and Turing)* |

### Objectives and claims

Every proof also fixes what `min` and `max` optimize and which universal claims `prove` can settle.

| Objective and universal claim | Families |
|---|---|
| Additive integer weights and any Boolean claim | logic-entailment |
| Any affine cost and conjunction of affine comparisons | integer-lines |
| Any integer cost and Boolean claim on that function | graph-colorings |
| Any integer cost and Boolean claim on the position-to-symbol function | finite-permutations |
| Any integer cost and Boolean test | finite-products |
| Any integer cost and Boolean test on the assignment | finite-sets |
| Any integer cost on assignments and any graph test as a claim | graph-paths |
| Any integer objective and any network test on the assignment | graph-flows |
| Identity and an integer upper bound | integer-bands, integer-unions, integer-squares, integer-quadratics, integer-powers |
| Order of the rational values and an upper bound given by another expression | rational-values |
| Rational order and an exact or undefined upper bound | rational-ratios |
| Rational order on defined moments and an exact or undefined upper bound | probability-moments |
| Rational order on defined probabilities and indicators, with an exact or undefined upper bound | probability-events |
| Rational order on distinct defined results and an optional upper bound | integer-regions, integer-quantifiers, integer-divisibility, integer-nonlinear-systems, rational-equations, real-algebraic, real-inequalities, real-absolute, polynomial-identities, polynomial-factors, polynomial-roots, polynomial-systems, linear-spaces, linear-systems, linear-matrices, linear-spectra, geometry-plane, geometry-coordinate, geometry-solid, trigonometry-triangles, trigonometry-identities, trigonometry-equations, calculus-limits, calculus-derivatives, calculus-integrals, sequence-recurrences, sequence-sums, sequence-convergence, probability-distributions, statistics-inference, combinatorics-counting, combinatorics-generating, combinatorics-symmetry, ode, pde, groups, rings, fields, analysis-continuity, analysis-compactness, analysis-measure, topology-spaces, topology-connectedness, topology-equivalence, logic-quantifiers, logic-induction, logic-conjectures |
| Rational order on distinct defined results, with an exact or undefined upper bound | statistics-estimation |
| Rational order on distinct results identified by all minimizers, with an exact or undefined upper bound | statistics-regression |

## Evidence

[Levels](../standard/README.md#cumulative-levels) grade the evidence for the proved part. They don't say how much of the target it covers. Each stage shows successes over all planned checks, including probes beyond the qualification suite. A proposal can be an answer or a refutation. Only results replayed by Lean and Nanoda count as certified.

| Family | Reach | Level | Forms¹ | Generated | Proposed | Certified | Matched | Universal² | Composition probes |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| integer-bands | whole | 5 · Composable | 3/3 | 50/50 | 50/50 | 50/50 | 50/50 | 1/1 | 1/1 |
| integer-unions | whole | 5 · Composable | 5/5 | 79/79 | 79/79 | 79/79 | 79/79 | 1/1 | 15/15 |
| integer-squares | whole | 5 · Composable | 1/1 | 28/28 | 28/28 | 28/28 | 28/28 | 1/1 | — |
| integer-quadratics | whole | 5 · Composable | 3/3 | 88/88 | 88/88 | 88/88 | 88/88 | 1/1 | 3/3 |
| integer-powers | whole | 5 · Composable | 1/1 | 101/101 | 101/101 | 101/101 | 101/101 | 1/1 | 12/12 |
| finite-products | whole | 5 · Composable | 4/4 | 30/30 | 30/30 | 30/30 | 30/30 | 1/1 | 2/2 |
| finite-sets | whole | 5 · Composable | 6/6 | 41/41 | 41/41 | 41/41 | 41/41 | 2/2 | 9/9 |
| finite-permutations | whole | 5 · Composable | 10/10 | 61/61 | 61/61 | 61/61 | 61/61 | 2/2 | 9/9 |
| integer-lines | whole | 5 · Composable | 4/4 | 44/44 | 44/44 | 44/44 | 44/44 | 2/2 | 3/3 |
| integer-regions | part | 5 · Composable | 7/7 | 65/65 | 65/65 | 65/65 | 65/65 | 1/1 | 18/18 |
| integer-quantifiers | part | 5 · Composable | 6/6 | 62/62 | 62/62 | 62/62 | 62/62 | 1/1 | 16/16 |
| integer-divisibility | part | 5 · Composable | 5/5 | 62/62 | 62/62 | 62/62 | 62/62 | 1/1 | 12/12 |
| integer-nonlinear-systems | part | 5 · Composable | 6/6 | 64/64 | 64/64 | 64/64 | 64/64 | 1/1 | 15/15 |
| rational-values | whole | 5 · Composable | 5/5 | 77/77 | 77/77 | 77/77 | 77/77 | 1/1 | 18/18 |
| rational-ratios | part | 5 · Composable | 12/12 | 201/201 | 201/201 | 201/201 | 201/201 | 1/1 | 79/79 |
| rational-equations | part | 5 · Composable | 6/6 | 67/67 | 67/67 | 67/67 | 67/67 | 1/1 | 21/21 |
| real-algebraic | part | 5 · Composable | 6/6 | 57/57 | 57/57 | 57/57 | 57/57 | 1/1 | 14/14 |
| real-inequalities | part | 5 · Composable | 6/6 | 57/57 | 57/57 | 57/57 | 57/57 | 1/1 | 16/16 |
| real-absolute | part | 5 · Composable | 6/6 | 64/64 | 64/64 | 64/64 | 64/64 | 1/1 | 21/21 |
| polynomial-identities | part | 5 · Composable | 11/11 | 160/160 | 160/160 | 160/160 | 160/160 | 1/1 | 66/66 |
| polynomial-factors | part | 5 · Composable | 6/6 | 54/54 | 54/54 | 54/54 | 54/54 | 1/1 | 14/14 |
| polynomial-roots | part | 5 · Composable | 6/6 | 63/63 | 63/63 | 63/63 | 63/63 | 1/1 | 17/17 |
| polynomial-systems | part | 5 · Composable | 6/6 | 61/61 | 61/61 | 61/61 | 61/61 | 1/1 | 15/15 |
| linear-spaces | part | 5 · Composable | 6/6 | 53/53 | 53/53 | 53/53 | 53/53 | 1/1 | 16/16 |
| linear-systems | part | 5 · Composable | 9/9 | 110/110 | 110/110 | 110/110 | 110/110 | 1/1 | 33/33 |
| linear-matrices | part | 5 · Composable | 12/12 | 148/148 | 148/148 | 148/148 | 148/148 | 1/1 | 20/20 |
| linear-spectra | part | 5 · Composable | 6/6 | 56/56 | 56/56 | 56/56 | 56/56 | 1/1 | 8/8 |
| geometry-plane | part | 5 · Composable | 6/6 | 65/65 | 65/65 | 65/65 | 65/65 | 1/1 | 18/18 |
| geometry-coordinate | part | 5 · Composable | 6/6 | 64/64 | 64/64 | 64/64 | 64/64 | 1/1 | 16/16 |
| geometry-solid | part | 5 · Composable | 6/6 | 63/63 | 63/63 | 63/63 | 63/63 | 1/1 | 17/17 |
| trigonometry-triangles | part | 5 · Composable | 6/6 | 61/61 | 61/61 | 61/61 | 61/61 | 1/1 | 18/18 |
| trigonometry-identities | part | 5 · Composable | 6/6 | 56/56 | 56/56 | 56/56 | 56/56 | 1/1 | 16/16 |
| trigonometry-equations | part | 5 · Composable | 6/6 | 61/61 | 61/61 | 61/61 | 61/61 | 1/1 | 18/18 |
| calculus-limits | part | 5 · Composable | 6/6 | 64/64 | 64/64 | 64/64 | 64/64 | 1/1 | 21/21 |
| calculus-derivatives | part | 5 · Composable | 6/6 | 64/64 | 64/64 | 64/64 | 64/64 | 1/1 | 21/21 |
| calculus-integrals | part | 5 · Composable | 6/6 | 65/65 | 65/65 | 65/65 | 65/65 | 1/1 | 16/16 |
| sequence-recurrences | part | 5 · Composable | 5/5 | 56/56 | 56/56 | 56/56 | 56/56 | 1/1 | 10/10 |
| sequence-sums | part | 5 · Composable | 6/6 | 63/63 | 63/63 | 63/63 | 63/63 | 1/1 | 16/16 |
| sequence-convergence | part | 5 · Composable | 6/6 | 65/65 | 65/65 | 65/65 | 65/65 | 1/1 | 16/16 |
| probability-events | part | 5 · Composable | 6/6 | 78/78 | 78/78 | 78/78 | 78/78 | 1/1 | 26/26 |
| probability-distributions | part | 5 · Composable | 6/6 | 63/63 | 63/63 | 63/63 | 63/63 | 1/1 | 18/18 |
| probability-moments | part | 5 · Composable | 6/6 | 85/85 | 85/85 | 85/85 | 85/85 | 1/1 | 20/20 |
| statistics-estimation | part | 5 · Composable | 6/6 | 69/69 | 69/69 | 69/69 | 69/69 | 1/1 | 22/22 |
| statistics-inference | part | 5 · Composable | 6/6 | 65/65 | 65/65 | 65/65 | 65/65 | 1/1 | 20/20 |
| statistics-regression | part | 5 · Composable | 13/13 | 176/176 | 176/176 | 176/176 | 176/176 | 1/1 | 44/44 |
| combinatorics-counting | part | 5 · Composable | 6/6 | 66/66 | 66/66 | 66/66 | 66/66 | 1/1 | 18/18 |
| combinatorics-generating | part | 5 · Composable | 6/6 | 61/61 | 61/61 | 61/61 | 61/61 | 1/1 | 18/18 |
| combinatorics-symmetry | part | 5 · Composable | 6/6 | 61/61 | 61/61 | 61/61 | 61/61 | 1/1 | 16/16 |
| graph-colorings | whole | 5 · Composable | 9/9 | 52/52 | 52/52 | 52/52 | 52/52 | 2/2 | 14/14 |
| graph-paths | whole | 5 · Composable | 11/11 | 58/58 | 58/58 | 58/58 | 58/58 | 2/2 | 10/10 |
| graph-flows | whole | 5 · Composable | 10/10 | 54/54 | 54/54 | 54/54 | 54/54 | 2/2 | 10/10 |
| ode | part | 5 · Composable | 13/13 | 106/106 | 106/106 | 106/106 | 106/106 | 1/1 | 40/40 |
| pde | part | 5 · Composable | 13/13 | 108/108 | 108/108 | 108/108 | 108/108 | 1/1 | 57/57 |
| groups | part | 5 · Composable | 6/6 | 53/53 | 53/53 | 53/53 | 53/53 | 1/1 | 16/16 |
| rings | part | 5 · Composable | 6/6 | 60/60 | 60/60 | 60/60 | 60/60 | 1/1 | 21/21 |
| fields | part | 5 · Composable | 6/6 | 58/58 | 58/58 | 58/58 | 58/58 | 1/1 | 17/17 |
| analysis-continuity | part | 5 · Composable | 6/6 | 65/65 | 65/65 | 65/65 | 65/65 | 1/1 | 18/18 |
| analysis-compactness | part | 5 · Composable | 6/6 | 62/62 | 62/62 | 62/62 | 62/62 | 1/1 | 16/16 |
| analysis-measure | part | 5 · Composable | 6/6 | 57/57 | 57/57 | 57/57 | 57/57 | 1/1 | 20/20 |
| topology-spaces | part | 5 · Composable | 6/6 | 55/55 | 55/55 | 55/55 | 55/55 | 1/1 | 14/14 |
| topology-connectedness | part | 5 · Composable | 6/6 | 63/63 | 63/63 | 63/63 | 63/63 | 1/1 | 14/14 |
| topology-equivalence | part | 5 · Composable | 6/6 | 57/57 | 57/57 | 57/57 | 57/57 | 1/1 | 14/14 |
| logic-entailment | whole | 5 · Composable | 5/5 | 36/36 | 36/36 | 36/36 | 36/36 | 3/3 | 5/5 |
| logic-quantifiers | part | 5 · Composable | 6/6 | 57/57 | 57/57 | 57/57 | 57/57 | 1/1 | 16/16 |
| logic-induction | part | 5 · Composable | 6/6 | 63/63 | 63/63 | 63/63 | 63/63 | 1/1 | 24/24 |
| logic-conjectures | part | 5 · Composable | 6/6 | 58/58 | 58/58 | 58/58 | 58/58 | 1/1 | 16/16 |

¹ Distinct input forms generated over those specified. Changing integer values or the question does not add a form.

² Each universal check covers all integer parameters of one template. A dash means no check was specified. The two single-variable families test upper bounds in the Prove column.

Levels 4 and 5 require separate [proof replays](../src/standard/grade.rs). The last two columns count individual template proofs and concrete composition checks only.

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
| integer-regions | 3/3 | 13/13 | 15/15 | 10/10 | 3/3 | 9/9 | 3/3 | 9/9 |
| integer-quantifiers | 3/3 | 7/7 | 13/13 | 13/13 | 5/5 | 5/5 | 6/6 | 10/10 |
| integer-divisibility | 3/3 | 11/11 | 13/13 | 14/14 | 5/5 | 5/5 | 3/3 | 8/8 |
| integer-nonlinear-systems | 3/3 | 10/10 | 8/8 | 16/16 | 8/8 | 6/6 | 3/3 | 10/10 |
| rational-values | 7/7 | 9/9 | 10/10 | 14/14 | 10/10 | 10/10 | 6/6 | 11/11 |
| rational-ratios | 21/21 | 25/25 | 32/32 | 32/32 | 18/18 | 24/24 | 24/24 | 25/25 |
| rational-equations | 3/3 | 13/13 | 10/10 | 16/16 | 6/6 | 6/6 | 3/3 | 10/10 |
| real-algebraic | 5/5 | 6/6 | 12/12 | 8/8 | 5/5 | 5/5 | 3/3 | 13/13 |
| real-inequalities | 5/5 | 6/6 | 11/11 | 11/11 | 5/5 | 7/7 | 3/3 | 9/9 |
| real-absolute | 6/6 | 12/12 | 16/16 | 9/9 | 3/3 | 3/3 | 3/3 | 12/12 |
| polynomial-identities | 17/17 | 23/23 | 21/21 | 21/21 | 19/19 | 19/19 | 17/17 | 23/23 |
| polynomial-factors | 3/3 | 11/11 | 10/10 | 12/12 | 5/5 | 3/3 | 3/3 | 7/7 |
| polynomial-roots | 3/3 | 9/9 | 11/11 | 15/15 | 5/5 | 5/5 | 3/3 | 12/12 |
| polynomial-systems | 3/3 | 10/10 | 15/15 | 9/9 | 3/3 | 3/3 | 3/3 | 15/15 |
| linear-spaces | 5/5 | 4/4 | 10/10 | 10/10 | 5/5 | 7/7 | 6/6 | 6/6 |
| linear-systems | 9/9 | 16/16 | 20/20 | 18/18 | 12/12 | 11/11 | 9/9 | 15/15 |
| linear-matrices | 14/14 | 19/19 | 24/24 | 26/26 | 15/15 | 17/17 | 6/6 | 27/27 |
| linear-spectra | 3/3 | 8/8 | 12/12 | 12/12 | 6/6 | 5/5 | 3/3 | 7/7 |
| geometry-plane | 6/6 | 11/11 | 12/12 | 9/9 | 6/6 | 8/8 | 3/3 | 10/10 |
| geometry-coordinate | 3/3 | 7/7 | 11/11 | 11/11 | 7/7 | 7/7 | 7/7 | 11/11 |
| geometry-solid | 3/3 | 10/10 | 14/14 | 9/9 | 5/5 | 5/5 | 3/3 | 14/14 |
| trigonometry-triangles | 6/6 | 7/7 | 12/12 | 9/9 | 6/6 | 6/6 | 3/3 | 12/12 |
| trigonometry-identities | 3/3 | 9/9 | 12/12 | 9/9 | 5/5 | 5/5 | 3/3 | 10/10 |
| trigonometry-equations | 6/6 | 9/9 | 16/16 | 9/9 | 6/6 | 6/6 | 3/3 | 6/6 |
| calculus-limits | 6/6 | 13/13 | 12/12 | 6/6 | 6/6 | 6/6 | 3/3 | 12/12 |
| calculus-derivatives | 3/3 | 11/11 | 16/16 | 9/9 | 6/6 | 7/7 | 3/3 | 9/9 |
| calculus-integrals | 3/3 | 14/14 | 13/13 | 13/13 | 3/3 | 3/3 | 3/3 | 13/13 |
| sequence-recurrences | 3/3 | 10/10 | 10/10 | 10/10 | 5/5 | 5/5 | 6/6 | 7/7 |
| sequence-sums | 3/3 | 13/13 | 10/10 | 13/13 | 5/5 | 3/3 | 3/3 | 13/13 |
| sequence-convergence | 3/3 | 14/14 | 8/8 | 13/13 | 6/6 | 5/5 | 3/3 | 13/13 |
| probability-events | 5/5 | 12/12 | 11/11 | 14/14 | 9/9 | 9/9 | 6/6 | 12/12 |
| probability-distributions | 8/8 | 5/5 | 12/12 | 12/12 | 5/5 | 7/7 | 5/5 | 9/9 |
| probability-moments | 7/7 | 8/8 | 12/12 | 15/15 | 12/12 | 12/12 | 7/7 | 12/12 |
| statistics-estimation | 5/5 | 11/11 | 12/12 | 12/12 | 7/7 | 7/7 | 6/6 | 9/9 |
| statistics-inference | 8/8 | 7/7 | 9/9 | 12/12 | 7/7 | 9/9 | 6/6 | 7/7 |
| statistics-regression | 16/16 | 16/16 | 30/30 | 30/30 | 22/22 | 22/22 | 16/16 | 24/24 |
| combinatorics-counting | 6/6 | 5/5 | 13/13 | 13/13 | 5/5 | 6/6 | 8/8 | 10/10 |
| combinatorics-generating | 5/5 | 6/6 | 11/11 | 11/11 | 9/9 | 9/9 | 3/3 | 7/7 |
| combinatorics-symmetry | 6/6 | 6/6 | 12/12 | 12/12 | 5/5 | 5/5 | 8/8 | 7/7 |
| graph-colorings | 5/5 | 4/4 | 5/5 | 18/18 | 3/3 | 3/3 | 3/3 | 11/11 |
| graph-paths | 5/5 | 4/4 | 6/6 | 22/22 | 3/3 | 3/3 | 3/3 | 12/12 |
| graph-flows | 3/3 | 9/9 | 3/3 | 22/22 | 4/4 | 4/4 | 3/3 | 6/6 |
| ode | 3/3 | 20/20 | 24/24 | 15/15 | 10/10 | 14/14 | 6/6 | 14/14 |
| pde | 5/5 | 15/15 | 25/25 | 13/13 | 18/18 | 11/11 | 6/6 | 15/15 |
| groups | 3/3 | 6/6 | 10/10 | 11/11 | 3/3 | 7/7 | 3/3 | 10/10 |
| rings | 4/4 | 10/10 | 14/14 | 10/10 | 6/6 | 6/6 | 3/3 | 7/7 |
| fields | 7/7 | 8/8 | 13/13 | 13/13 | 3/3 | 5/5 | 3/3 | 6/6 |
| analysis-continuity | 6/6 | 14/14 | 13/13 | 10/10 | 3/3 | 3/3 | 3/3 | 13/13 |
| analysis-compactness | 3/3 | 14/14 | 8/8 | 13/13 | 6/6 | 5/5 | 3/3 | 10/10 |
| analysis-measure | 3/3 | 11/11 | 11/11 | 11/11 | 3/3 | 3/3 | 3/3 | 12/12 |
| topology-spaces | 3/3 | 5/5 | 11/11 | 11/11 | 5/5 | 7/7 | 5/5 | 8/8 |
| topology-connectedness | 4/4 | 6/6 | 12/12 | 12/12 | 6/6 | 6/6 | 6/6 | 11/11 |
| topology-equivalence | 3/3 | 7/7 | 11/11 | 11/11 | 5/5 | 5/5 | 3/3 | 12/12 |
| logic-entailment | 3/3 | 3/3 | 5/5 | 11/11 | 3/3 | 3/3 | 3/3 | 5/5 |
| logic-quantifiers | 5/5 | 6/6 | 11/11 | 11/11 | 5/5 | 7/7 | 3/3 | 9/9 |
| logic-induction | 5/5 | 9/9 | 13/13 | 13/13 | 6/6 | 6/6 | 3/3 | 8/8 |
| logic-conjectures | 3/3 | 9/9 | 9/9 | 12/12 | 5/5 | 5/5 | 3/3 | 12/12 |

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
| statistics-inference | core | Invert lower-tail tests after zero, one or two successes in two independent Bernoulli draws | 24/24 | — |
| statistics-inference | boundary | Both extremes enter the same tail, with rejection exactly at the level | 10/10 | — |
| statistics-inference | boundary | Invalid weights, an undefined observation and a level-zero rejection outside the null support | 9/9 | — |
| statistics-inference | composition | Compare realized size, power and type II error as the alternative success probability changes | 8/8 | — |
| statistics-inference | composition | Take interval endpoints of a disconnected confidence set and a singleton | 12/12 | — |
| statistics-inference | scale | Exact two-sided tails for a sample proportion over 4,294,967,296 equally likely ordered samples | 2/2 | — |
| sequence-sums | core | The first eight positive multiples of 1/n and their cubes have the same sum at n=6 | 24/24 | — |
| sequence-sums | boundary | Zero length gives zero on defined input and a zero step repeats a constant | 8/8 | — |
| sequence-sums | boundary | Ratios zero, one and a negative fraction in a geometrically weighted arithmetic progression | 12/12 | — |
| sequence-sums | composition | A first difference of squares and the odd progression coincide on every translated interval | 8/8 | — |
| sequence-sums | composition | Combine a reversed grid and a geometric progression before summing | 8/8 | — |
| sequence-sums | scale | Sum the first 10³⁰ odd integers and verify their exact square | 3/3 | — |
| geometry-coordinate | core | Read both coordinates where x = 1 meets x + ny = 3, including parallel lines and equal coordinates | 24/24 | — |
| geometry-coordinate | boundary | Incidence and projection when 0x + 0y = n describes the whole plane or the empty locus | 8/8 | — |
| geometry-coordinate | boundary | Coincident equations have no unique intersection, a zero divisor omits one incidence test and a circle test remains defined | 8/8 | — |
| geometry-coordinate | composition | Intersect two bisectors to recover a squared circumradius and test the hypotenuse midpoint against a fixed circle | 8/8 | — |
| geometry-coordinate | composition | Project the origin onto an equal-power locus, compute the squared distance and test incidence on x = 2 | 8/8 | — |
| geometry-coordinate | scale | Recover (n,−n−1) where the two determinant products near 10⁶⁰ differ by one | 8/8 | — |
| linear-matrices | core | Distinct components of a two-variable solution as the system passes through singular, equal and unequal cases | 24/24 | — |
| linear-matrices | boundary | A zero leading pivot, a singular specialization and a fractional entry of the inverse | 12/12 | — |
| linear-matrices | boundary | A missing coefficient makes the inverse and the zeroth power undefined | 8/8 | — |
| linear-matrices | composition | A rectangular product, scaling and two diagonal shifts | 10/10 | — |
| linear-matrices | scale | Unit determinant and signed inverse entry for adjacent coefficients near both signs of 10³⁰ | 8/8 | — |
| linear-matrices | scale | Recover the 64th Fibonacci number by repeated squaring | 2/2 | — |
| polynomial-identities | core | Pure square coefficients and equality to (X + Y)² after reciprocal scaling of the two variables | 24/24 | — |
| polynomial-identities | boundary | Cancellation removes zero coefficients from the set of nonzero coefficient values | 10/10 | — |
| polynomial-identities | boundary | The zeroth power of zero in dimension zero has constant coefficient one, even when the comparison is undefined | 10/10 | — |
| polynomial-identities | composition | Compare the factored and expanded difference of squares, extract a missing mixed term and evaluate at rational points | 10/10 | — |
| polynomial-identities | composition | A perturbation breaks cancellation in X(Y − Z) + Y(Z − X) + Z(X − Y) | 8/8 | — |
| polynomial-identities | scale | Recover the X¹²Y¹² coefficient 2,704,156 in (X + Y)²⁴ from a sparse expansion of 16,777,216 raw products | 1/1 | — |
| sequence-recurrences | core | Consecutive Fibonacci coordinates at index eight, with an undefined, zero or positive seed | 24/24 | — |
| sequence-recurrences | boundary | A partial update invalidates the entire system, including the seed. A valid update can fix the seed. | 12/12 | — |
| sequence-recurrences | boundary | An undefined observation leaves a second observation of a period-two sequence intact | 8/8 | — |
| sequence-recurrences | composition | A geometric progression, its running sum and their sum at index three for ratios of opposite signs | 10/10 | — |
| sequence-recurrences | scale | The 209-digit thousandth Fibonacci number from a pair of coupled updates | 1/1 | — |
| sequence-recurrences | scale | The triangular number at index 10^30 from a counter and a running sum | 1/1 | — |
| combinatorics-counting | core | Count ordered pairs meeting two overlapping groups, with and without repeated letters | 24/24 | — |
| combinatorics-counting | boundary | The empty word exists on every alphabet and no word can hit the empty group | 8/8 | — |
| combinatorics-counting | boundary | An invalid label affects every query while a fractional hit count affects only its own query | 12/12 | — |
| combinatorics-counting | composition | A repeated group counts twice, repeated labels count once and labels outside the alphabet never occur | 10/10 | — |
| combinatorics-counting | composition | Use two or all three letters in four positions and compare with injections of two lengths | 8/8 | — |
| combinatorics-counting | scale | Count length-sixteen words and injections required to contain both endpoints of an alphabet of size 10³⁰ | 4/4 | — |
| combinatorics-generating | core | The first three coefficients of 1/(n−z) as its constant denominator vanishes, yields ties or separates the values | 24/24 | — |
| combinatorics-generating | boundary | A zeroth power requires every input coefficient to exist, including one above every requested degree | 10/10 | — |
| combinatorics-generating | boundary | Implicit zeroes beyond a polynomial, repeated requests and signed rational coefficients | 8/8 | — |
| combinatorics-generating | composition | Multiply two infinite series for partitions into twos and threes, weighting every three by n | 10/10 | — |
| combinatorics-generating | composition | Divide a shifted binomial cube by a sum containing an infinite geometric series | 8/8 | — |
| combinatorics-generating | scale | Extract the coefficient of degree 128 in 1/(1−z−z²), counting tilings by unit squares and dominoes | 1/1 | — |
| probability-distributions | core | A point mass with invalid, zero or positive uniform weight and three queries including the lower median | 24/24 | — |
| probability-distributions | boundary | Reversed, zero and positive widths with an undefined cutoff and a quantile level of zero | 9/9 | — |
| probability-distributions | boundary | Repeated atoms, a singleton, an empty interval and an undefined endpoint at zero or positive weight | 8/8 | — |
| probability-distributions | composition | Compare all four endpoint conventions with atoms at both ends of a continuous interval | 10/10 | — |
| probability-distributions | composition | Invert the cumulative probability at a breakpoint and inside the overlap of two uniforms | 8/8 | — |
| probability-distributions | scale | The lower third quantile in a continuous interval of width 10⁻³⁰ near both signs of 10³⁰ | 4/4 | — |
| topology-spaces | core | The subbasis isolates one point by intersection while two points share a neighborhood | 24/24 | — |
| topology-spaces | boundary | On the empty space the empty family is a basis and the empty map is continuous, even beside an undefined threshold | 8/8 | — |
| topology-spaces | boundary | A proper nonempty sublevel has full boundary in the indiscrete topology and the full set has empty boundary | 8/8 | — |
| topology-spaces | composition | Complete a basis by adding the missing intersection and take the interior of a sublevel closure | 6/6 | — |
| topology-spaces | composition | Compare continuous and discontinuous maps to a two-point space alongside a minimal open neighborhood and sublevel | 8/8 | — |
| topology-spaces | scale | Certify the size bound for the closure of two points in a discrete space with 4,294,967,296 opens | 1/1 | — |
| linear-systems | core | A parameter moves two lines from parallel to a common point with equal or distinct coordinates | 24/24 | — |
| linear-systems | boundary | With no unknowns, consistency distinguishes the empty tuple from no solution | 8/8 | — |
| linear-systems | boundary | A dependent row can destroy consistency while preserving the kernel | 8/8 | — |
| linear-systems | boundary | An undefined right-hand side removes every observation, including the free-column test | 8/8 | — |
| linear-systems | composition | Combine a rational assignment of two free coordinates with a particular solution and a null vector | 9/9 | — |
| linear-systems | scale | Twelve equations determine the first coordinate as 2048 times a 31-digit endpoint | 1/1 | — |
| linear-spaces | core | A line, plane and full three-space give zero, one and two defined entries of an ordered orthogonal basis | 24/24 | — |
| linear-spaces | boundary | The empty list is independent and spans the only vector in dimension zero | 4/4 | — |
| linear-spaces | boundary | An undefined generator invalidates the span while an undefined test vector affects only its own query | 8/8 | — |
| linear-spaces | composition | Combine membership, projection, residual and squared distance for a plane with a redundant generator | 8/8 | — |
| linear-spaces | composition | Retain the sign and scale of a fractional generator, skip zero and test perpendicularity after adjoining a direction | 8/8 | — |
| linear-spaces | scale | Compute squared distance 1/(1+2n²) from a unit vector to the plane of two nearly parallel directions at n = 10³⁰ | 1/1 | — |
| linear-spectra | core | Rational eigenvalues of the companion matrix for t² − n, with irrational, repeated and distinct roots | 24/24 | — |
| linear-spectra | boundary | A missing entry suppresses the diagonalizability test while a negative discriminant returns zero | 6/6 | — |
| linear-spectra | boundary | A scalar matrix has the identity projection while a nontrivial Jordan block has only one eigenline | 8/8 | — |
| linear-spectra | boundary | A singular family with a nonzero kernel vector, the zero vector and an ordered eigenbasis when the roots differ | 9/9 | — |
| linear-spectra | composition | Recover an oblique projector and compare its entry with the larger eigenvalue, its eigenvector and an eigenpair test | 8/8 | — |
| linear-spectra | scale | Separate roots ±10³⁰ and recover the positive root’s projection entry 1/(2 × 10³⁰) | 1/1 | — |
| polynomial-factors | core | The polynomial n(X−1)² has no finite multiplicity at n=0. At n=1 both queries find the double root. | 24/24 | — |
| polynomial-factors | boundary | Divide 1+X+X² by nX. A zero divisor contributes no coefficient or test result. | 9/9 | — |
| polynomial-factors | boundary | A higher degree divisor leaves the constant unchanged. Compare with the empty product and omit an undefined evaluation. | 6/6 | — |
| polynomial-factors | composition | Reconstruct X³−3X+2 with two rescaled copies of X−1. Check divisibility and read the cofactor. | 6/6 | — |
| polynomial-factors | composition | Evaluate X²−1/4 at n/2 and compare with its remainder modulo 2X−n. | 8/8 | — |
| polynomial-factors | scale | Extract the exact multiplicity of the repeated root in the expanded form of (X−1)^32. | 1/1 | — |
| polynomial-roots | core | All rational roots of 2x³ − 3nx² + n, including a triple root and a repeated root beside a negative fraction | 24/24 | — |
| polynomial-roots | boundary | Separate an absent coefficient, the zero polynomial and a nonzero constant | 9/9 | — |
| polynomial-roots | boundary | Keep integer roots of (4x² − 1)(x² − n) while excluding the two half-integers | 12/12 | — |
| polynomial-roots | composition | Combine roots of x(x − 1)² and (4x² − 1)(x² − n), counting a common root once | 8/8 | — |
| polynomial-roots | composition | Combine integer roots of x² − 1 with a padded cubic with a double zero and a partial rational coefficient | 9/9 | — |
| polynomial-roots | scale | Find both rational roots of x³² + n(x¹⁷ − x¹⁵) − 1 at n = 10³⁰ | 1/1 | — |
| combinatorics-symmetry | core | Compare six-bead necklaces and bracelets as the palette becomes valid and reflection starts identifying distinct necklaces | 24/24 | — |
| combinatorics-symmetry | boundary | Include the empty ring, zero colors and lengths one and two where some symmetries act identically | 8/8 | — |
| combinatorics-symmetry | boundary | A fractional or undefined number of colors invalidates its own query even at length zero | 12/12 | — |
| combinatorics-symmetry | composition | Count pairs of independent three-bead necklaces and five-bead bracelets, then compare with choosing one ring of either type | 8/8 | — |
| combinatorics-symmetry | composition | Multiplying by a zero count still requires a valid second palette | 8/8 | — |
| combinatorics-symmetry | scale | Count bracelets with 64 beads and 10³⁰ colors among 10¹⁹²⁰ labeled colorings | 1/1 | — |
| topology-connectedness | core | Least indices of components before either endpoint appears, with one or both endpoints, and after the middle point joins them | 32/32 | — |
| topology-connectedness | boundary | An undefined threshold omits the subspace while a defined empty subspace has zero components and one clopen | 8/8 | — |
| topology-connectedness | boundary | A pair of indistinguishable points ceases to be clopen when a third enters the subspace | 8/8 | — |
| topology-connectedness | composition | Joining two singletons leaves a separate pair and halves the number of clopens from eight to four | 6/6 | — |
| topology-connectedness | composition | A rational threshold includes the middle point at equality and connects opposite ends through four alternating comparisons | 8/8 | — |
| topology-connectedness | scale | Count all 4,294,967,296 clopens of a discrete 32-point space from singleton components | 1/1 | — |
| topology-equivalence | core | Track a point through every relabeling as its sublevel changes from a pair to either singleton | 24/24 | — |
| topology-equivalence | boundary | The empty map is a homeomorphism while the frequency query can have an undefined argument | 8/8 | — |
| topology-equivalence | boundary | An undefined height suppresses every source query and two points in the defined space are indistinguishable | 10/10 | — |
| topology-equivalence | composition | Two T0 spaces have the same neighborhood size multiset but only one has disjoint two-point minimal neighborhoods | 6/6 | — |
| topology-equivalence | composition | Compare a continuous bijection with discontinuous inverse to a relabeling and collect all possible images | 8/8 | — |
| topology-equivalence | scale | Verify a specified reversal on a discrete space with 32 points and over four billion opens | 1/1 | — |
| logic-quantifiers | core | A unary predicate may select only eligible individuals. Find every individual selected in some model | 24/24 | — |
| logic-quantifiers | boundary | Universal and existential sentences on the empty domain with a partial nullary relation | 8/8 | — |
| logic-quantifiers | boundary | Compare vacuous entailment and forced witnesses with a theory requiring a nonempty unary predicate | 8/8 | — |
| logic-quantifiers | composition | Compare a separate successor for every point with one common successor for the whole domain | 8/8 | — |
| logic-quantifiers | composition | Constrain a symmetric relation by its diagonal, count models and recover codes witnessing an off-diagonal edge | 8/8 | — |
| logic-quantifiers | scale | Count the 196 serial relations among 256 completions of a three-point relation with one prescribed loop | 1/1 | — |
| geometry-solid | core | The volume and surface area of a box of dimensions 12/n by 6 by 6 agree at n = 2 | 24/24 | — |
| geometry-solid | boundary | Reversed and zero widths give the empty solid. Positive width includes the lower face and excludes the upper face | 12/12 | — |
| geometry-solid | boundary | Two cubes overlap in a slab, meet at a cut or have a gap | 9/9 | — |
| geometry-solid | composition | The shared face disappears from the union at contact and two walls appear across a gap | 9/9 | — |
| geometry-solid | composition | Removing an interior unit cube adds six units of surface area. Cutting out a corner preserves the area | 8/8 | — |
| geometry-solid | scale | Unit-thick walls enclose a cubic cavity in a cube of side 10³⁰ | 1/1 | — |
| integer-regions | core | Vary the sum ceiling from infeasible to a singleton to a triangle and compare coordinate extrema, an origin rank and the second tuple | 24/24 | — |
| integer-regions | boundary | A signed first axis is reversed, fixed or variable under a two-sided sum constraint | 12/12 | — |
| integer-regions | boundary | Reject negative, fractional and past-the-end ranks on the three tuples of sum two | 9/9 | — |
| integer-regions | composition | Clip complementary objectives x+z and y against a moving two-level sum band | 9/9 | — |
| integer-regions | composition | Count ordered triples of sum n with caps n−1, locate (1,n−2,1) and extract the final coordinate at rank n | 9/9 | — |
| integer-regions | scale | Count tuples in [0,n]⁴ with sum from n through 2n at n = 10³⁰ | 1/1 | — |
| integer-quantifiers | core | Project 0 ≤ t and 2t + 1 ≤ y ≤ n onto t and return its attained endpoints | 24/24 | — |
| integer-quantifiers | boundary | Least integer t bounding every integer y below n/2 and feasible neighbors of zero on the resulting ray | 12/12 | — |
| integer-quantifiers | boundary | Test whether t + 1/n is integral as the offset is undefined, integral or strictly fractional | 9/9 | — |
| integer-quantifiers | composition | For every z require some y in [z+t,z+n], exclude zero and impose t ≥ −2 before counting and extracting witnesses | 10/10 | — |
| integer-quantifiers | composition | Project a disjunction of opposite rays and detect whether the integer gap around zero has closed | 6/6 | — |
| integer-quantifiers | scale | Count the 2 × 10³⁰ + 1 distinct values t with −n ≤ t ≤ y ≤ n for some integer y | 1/1 | — |
| integer-divisibility | core | Common divisors of −12 and n from 2 through 6 give the empty set, {2} or {2,3,6} | 24/24 | — |
| integer-divisibility | boundary | Every integer from −2 through 2 divides zero. Requiring divisibility of 2 removes zero | 8/8 | — |
| integer-divisibility | boundary | Common multiples of −2 and n between −6 and 6 include both endpoints for n = 3 and only zero for n = 0 | 8/8 | — |
| integer-divisibility | boundary | Test zero dividing n alongside the integer quotient −6/n and gcd(4/n,6). Omit undefined or nonintegral operands | 9/9 | — |
| integer-divisibility | composition | Combine lcm(n,12)/gcd(−12,n), the coprimality test and the multiples shared by gcd(12,n) and 10/2 from −5 through 5 | 12/12 | — |
| integer-divisibility | scale | Count the 13 divisors shared by 360, −240 and 120 across the full 32-position window starting at 1 | 1/1 | — |
| integer-nonlinear-systems | core | First coordinates of ordered pairs with sum 4 and product n, including tangency and a negative root | 24/24 | — |
| integer-nonlinear-systems | boundary | Distinguish no pairs, a whole line and two pairs for v² = n and uv = 0 by pair count, infinity and a distant witness | 12/12 | — |
| integer-nonlinear-systems | boundary | Reject the half-integer root of 2u² − u = 1 and require v = 2/n to be defined and integral before projecting u + v | 12/12 | — |
| integer-nonlinear-systems | composition | Intersect (u + v)² = 25 and u² + v² = 13 with u² = n, then project u − v/2 | 9/9 | — |
| integer-nonlinear-systems | composition | Filter differences v − u in {−3, 2} by (v − u)² = u² = n and combine the shared difference with pair count and membership of (3, 0) | 6/6 | — |
| integer-nonlinear-systems | scale | Count first coordinates for sum n − 1 and product −n, with roots −1 and 10³⁰ | 1/1 | — |
| rational-equations | core | Solve x/(x − 1) = n/(x − 1)² over the rationals, dropping the shared pole even when n vanishes | 24/24 | — |
| rational-equations | boundary | Test (x² − 1)/(x − 1) = (n² + nx)/n for infinitely many solutions with a guarded coefficient, an identically zero denominator and a removable singularity | 12/12 | — |
| rational-equations | boundary | Solve (x² − 1)/(x − 1) = n/2 over the integers, excluding a half-integer and the canceled point | 9/9 | — |
| rational-equations | composition | Combine rational solutions of (x² − 1)/(x − 1) = n/2 with integer solutions of 0 = (x² − 1)/(x − 1), counting −1 once | 12/12 | — |
| rational-equations | composition | Combine x = 0 with (x − 1/n)/(x − 1) = 0 and a punctured identity whose infinite solution set contributes no finite list | 9/9 | — |
| rational-equations | scale | Solve (x¹⁶ + n(x² − 1))/x = 1/x¹⁶ at n = 10³⁰, rejecting zero after clearing to degree 32 | 1/1 | — |
| polynomial-systems | core | Solve x² = n and y² = x over the rationals and project y | 24/24 | — |
| polynomial-systems | boundary | Solve x² = 1/n and y = 3x, distinguishing undefined coefficients and irrational roots from coincident images xy | 12/12 | — |
| polynomial-systems | boundary | The roots of y² − 2xy + n with x² = 1 split, coalesce or disappear | 9/9 | — |
| polynomial-systems | composition | Extend x³ = x by y² = xy and z = xy, impose z = n, then evaluate x + 2y | 9/9 | — |
| polynomial-systems | composition | Among sign pairs with xy = n, opposite signs give a single mean and equal signs give two means | 6/6 | — |
| polynomial-systems | scale | Twelve coordinates determined by a seed of 2 and eleven squarings yield 2²⁰⁴⁸ | 1/1 | — |
| geometry-plane | core | Copy a unit right triangle onto a segment of length n and compare the resulting height with the squared scale of a reflected copy | 24/24 | — |
| geometry-plane | boundary | Test ordered triples with a repeated first vertex, from two singletons to a unique squared scale of four | 16/16 | — |
| geometry-plane | boundary | A collinear triple has no circumcenter. A zero denominator also suppresses the coordinate of the reflected point | 6/6 | — |
| geometry-plane | composition | Compare a unit right triangle with an ordered target and measure the squared gap from its third vertex to the reflected direct copy | 9/9 | — |
| geometry-plane | composition | Construct the opposite copy on a variable base and read both coordinates of its circumcenter, including a zero base and a center on the diagonal | 9/9 | — |
| geometry-plane | scale | Recover the ordinate (1 − n² − n)/2 of a circumcenter from a triangle with determinant −1 at n = 10³⁰ | 1/1 | — |
| real-algebraic | core | The sign of the principal square root and its squared value for negative, zero and positive radicands | 24/24 | — |
| real-algebraic | boundary | A square denominator gives a rational root exactly when the numerator is a square. Compare the root with two thirds | 12/12 | — |
| real-algebraic | boundary | An undefined coefficient propagates through the norm and even the zeroth power | 6/6 | — |
| real-algebraic | composition | Cancel the irrational parts of conjugate sums and products and compute trace and norm after squaring | 8/8 | — |
| real-algebraic | composition | Compare conjugation before and after cubing and separate the constant and radical terms of the resulting sum and difference | 6/6 | — |
| real-algebraic | scale | Compare two positive quantities of order 10³⁰ whose squares differ by one | 1/1 | — |
| real-inequalities | core | Least and greatest solutions of z(z−n)/(z+1)² ≤ 0 on [1,∞) | 24/24 | — |
| real-inequalities | boundary | A common factor leaves a hole at 1. Restricting to [1,∞) gives a finite infimum with no least point | 8/8 | — |
| real-inequalities | boundary | An undefined coefficient removes all results. For a defined strict inequality, check an empty region, a double root and a pole | 8/8 | — |
| real-inequalities | composition | Restore a singular point by union and clip a positive quotient to obtain (−∞,−1] ∪ (n,3) | 8/8 | — |
| real-inequalities | composition | Restrict the isolated zeros of (z−n)²(z+2) using polynomial sign tests and a complement | 8/8 | — |
| real-inequalities | scale | Find the infimum of the positive region with an odd zero and an even denominator root of multiplicity 10³⁰ separated by 1/(n(n−1)) | 1/1 | — |
| real-absolute | core | The real roots of 2|x − 1| = n disappear below zero and coincide at zero | 24/24 | — |
| real-absolute | boundary | Two distances have minimum sum four on [−2,2]. Recover flat endpoints at that level and both roots above it | 9/9 | — |
| real-absolute | boundary | Check both tails of nx + |x| = 0 as n changes the solutions from a right ray to a point to a left ray | 9/9 | — |
| real-absolute | composition | Cancel opposite terms at the same knot, then solve x/n + max(x − 2, 0) at two partially defined levels | 12/12 | — |
| real-absolute | composition | A decreasing bend beyond two distance terms produces a flat plus an isolated root at level two, two roots at level four and one at five | 9/9 | — |
| real-absolute | scale | Separate both roots of x/n + |x − n| = 2 at n = 10³⁰ with exact denominators n − 1 and n + 1 | 1/1 | — |
| trigonometry-triangles | core | Compare squared sine and cosine at the origin as a ray collapses, bisects a right angle or lies closer to the horizontal | 24/24 | — |
| trigonometry-triangles | boundary | Distinguish a missing ray, a zero angle with a collapsed base and a straight angle. All three triples lack a unique circumcenter | 9/9 | — |
| trigonometry-triangles | boundary | Recover rational tangents and spreads when normalization is irrational, a right angle with no tangent, and the 3/5 and 4/5 components of two irrational rays | 9/9 | — |
| trigonometry-triangles | composition | Scale a 3–4–5 triangle by 1/n and compare its hypotenuse, altitude to that side and circumradius, including an undefined scale | 9/9 | — |
| trigonometry-triangles | composition | Translate a right triangle, guard its nonzero height and reverse its orientation. Compare both area conventions with squared side, altitude and radius | 9/9 | — |
| trigonometry-triangles | scale | Resolve the spread 1/((n²+1)((n+1)²+1)) between two nearly parallel rays at n = 10³⁰ | 1/1 | — |
| trigonometry-identities | core | Compare n + sin² x with 1 − cos² x for nonnegative n, recover the offset from −cos² x and evaluate at a quarter turn | 24/24 | — |
| trigonometry-identities | boundary | Evaluate cosine at (n,0), (0,n) and (1,n), omitting points off the circle and including (−1,0) | 9/9 | — |
| trigonometry-identities | boundary | Check the zeroth power of the sine of the empty sum against its cosine, omit undefined comparisons and collapse repeated results | 6/6 | — |
| trigonometry-identities | composition | Distinguish the sum and difference formulas for cos(x−y), test a half-unit shift and evaluate at a Pythagorean point and a signed quarter turn | 8/8 | — |
| trigonometry-identities | composition | Compare sin(3x) with n sin x − 4 sin³ x and recover the shift by n only when the linear coefficient is correct | 8/8 | — |
| trigonometry-identities | scale | Check 2 sin(A) cos(B) = sin(A+B) + sin(A−B) for two independent angles multiplied by 10³⁰ | 1/1 | — |
| trigonometry-equations | core | Find sine zeros in [1/4,n/4] turns as the right endpoint crosses two consecutive zeros | 24/24 | — |
| trigonometry-equations | boundary | Count cosine maxima at integer turns strictly between −1 and n once each despite coincident phase branches | 9/9 | — |
| trigonometry-equations | boundary | An undefined shift removes every point. A signed quarter turn moves sine maxima onto or off the ends of (−1,0] | 9/9 | — |
| trigonometry-equations | composition | Intersect equal first and second sine harmonics on [0,1) with the cosine level at n/6 turns | 9/9 | — |
| trigonometry-equations | composition | Restrict cos(−2x) = sin(x) on [−1,1] to zeros of the sine with frequency n/2 and offset 1/8 turn | 9/9 | — |
| trigonometry-equations | scale | Isolate both cosine zeros in a single period of length 10⁻³⁰ starting at 10³⁰ turns | 1/1 | — |
| calculus-limits | core | Cancel x − 1 in (x² − 1)/(n(x − 1)) at 1 and compare the result with a guarded right limit of 2 | 24/24 | — |
| calculus-limits | boundary | Test whether x from the left and −x from the right meet at n | 9/9 | — |
| calculus-limits | boundary | At 1/2 cancel (2x − 1)² against (2x − 1)²(2x − 1 + n), leaving a pole when n is zero. Also test zero divided by n | 9/9 | — |
| calculus-limits | composition | At 1/2 cancel a double factor on the left and compare with x + n − 1 on the right. Ignore an undefined coefficient on the unused side | 12/12 | — |
| calculus-limits | composition | Let a = 1/n. Match (x² − a²)/(x − a) with x + a at a and exclude an undefined point | 9/9 | — |
| calculus-limits | scale | Cancel twelve common factors at x = 1 in 5(x − 1)¹² / (3(x − 1)¹²) | 1/1 | — |
| calculus-derivatives | core | The stationary points of t³ − 3nt range from none to a stationary inflection at zero to two distinct points | 24/24 | — |
| calculus-derivatives | boundary | At t = 1/2 the first three derivatives of n(2t − 1)⁴ vanish. Recover the maximum value, no strict extremum or the minimum location | 9/9 | — |
| calculus-derivatives | boundary | For 1 + t²/n compare a missing coefficient with a missing tangent argument and evaluate a derivative above the degree | 9/9 | — |
| calculus-derivatives | composition | Combine rational minimum locations of (t² − n)² with strict local maximum values. One value coincides with a location at n = 1 and both minima lie outside the rationals at n = 2 | 12/12 | — |
| calculus-derivatives | composition | Exclude the stationary inflection at zero in t⁵ − 5nt³/3. Combine strict maximum locations with strict minimum values | 9/9 | — |
| calculus-derivatives | scale | Evaluate the eighth derivative of t¹⁶ at 10³⁰ exactly, producing a 249-digit integer | 1/1 | — |
| calculus-integrals | core | At 2/n the integral of 2x from zero and the zero-anchored primitive of 3x² agree at n = 2 | 24/24 | — |
| calculus-integrals | boundary | Reversing the interval negates the integral of 3x², including the point interval | 12/12 | — |
| calculus-integrals | boundary | A zero polynomial preserves the integration constant. A point interval still requires a defined coefficient | 12/12 | — |
| calculus-integrals | composition | Split the integral of x³ − x from −1 to 2 at n/2, once outside and once inside the interval | 8/8 | — |
| calculus-integrals | composition | Subtract two evaluations of the primitive of 1 + 2x with constant 4/3 and compare with the signed integral | 8/8 | — |
| calculus-integrals | scale | Integrate 32x³¹ from zero to 10³⁰ to obtain 10⁹⁶⁰ | 1/1 | — |
| sequence-convergence | core | The limit of 1+(n/2)^i and the sum of (n/2)^i both diverge at -2, coincide at zero and differ at one | 24/24 | — |
| sequence-convergence | boundary | A constant unit sequence converges but its series diverges. Alternation and positive growth fail both tests | 12/12 | — |
| sequence-convergence | boundary | Distinguish a false convergence test from an undefined coefficient or a nonpositive reciprocal shift | 12/12 | — |
| sequence-convergence | composition | Two growing modes with equal rational ratios cancel exactly at n=1, leaving the sum of a decaying geometric mode | 8/8 | — |
| sequence-convergence | composition | Add a telescoping difference of reciprocal squares to a signed geometric series and compare with a shifted reciprocal limit | 8/8 | — |
| sequence-convergence | scale | Sum the unit geometric series with ratio 1−10⁻³⁰ exactly | 1/1 | — |
| groups | core | The label −1 is undefined in the cyclic group of order four, while 0 and 2 generate subgroups of orders one and two | 24/24 | — |
| groups | boundary | A multiplication with an identity and self-inverse elements fails associativity, leaving only the group indicator | 4/4 | — |
| groups | boundary | The empty set generates the identity labeled 1 but is not a subgroup. A second generator 0/n is undefined at n = 0 | 8/8 | — |
| groups | composition | Changing one map entry gives parity from the order-four cyclic group to the order-two group. Its kernel is {0, 2} and its image is {0, 1} | 8/8 | — |
| groups | composition | Two identical reflections of a triangle generate a subgroup of order two. Distinct reflections generate all six symmetries with trivial center | 8/8 | — |
| groups | scale | Certify the eight symmetries generated by two reflections across adjacent symmetry axes of a square | 1/1 | — |
| rings | core | Solve x² = n in the three-element ring modulo the zero ideal | 24/24 | — |
| rings | boundary | Solve x(n/2) = x in the one-element ring. A nonintegral or absent label contributes no roots | 9/9 | — |
| rings | boundary | In the ring of residues modulo four the subset {0,1} fails additive closure. Check both indicators and suppress the coset | 5/5 | — |
| rings | composition | Combine the order and units of the quotient by {0,2} with every source label in the coset of n, skipping the absent label 4 | 12/12 | — |
| rings | composition | In the two-class quotient of the residues modulo four, take the union of solutions to x + n = x² and x = n | 9/9 | — |
| rings | scale | Find the four elements commuting with the first diagonal matrix unit among the eight upper triangular two-by-two matrices over the two-element field | 1/1 | — |
| fields | core | Collect 1/n and n/n in the field of three elements, including n = 0 | 24/24 | — |
| fields | boundary | The residue ring modulo four fails the field laws. Its tests return false and its value query contributes nothing | 4/4 | — |
| fields | boundary | Only in-range integer labels are defined. Evaluate rational n/2 before multiplying by 2 in the field of three elements | 12/12 | — |
| fields | composition | Test the two-element subfield and its inclusion, add a lifted element to label 2, and reject a lift sending 1 to 3 | 8/8 | — |
| fields | composition | Conjugation exchanges labels 2 and 3. Combine each element with its conjugate by subtraction and multiplication | 9/9 | — |
| fields | scale | Check both tables over eight elements and evaluate (n+1)/n with labels given by polynomial coefficients modulo t³+t+1 | 1/1 | — |
| ode | core | For y″ = −2 with both endpoints zero at 0 and n, compare y(2) with y′(1). The endpoints must be distinct | 24/24 | — |
| ode | boundary | Solve y′ = 0 with y(1/2) = 1/n. A unit interval integral repeats the constant and a derivative at 0/0 contributes nothing | 12/12 | — |
| ode | boundary | The initial values at 1 for y‴ = 6t select y = t⁴/4. Sample the value, slope and integral from zero at a negative argument and at zero | 8/8 | — |
| ode | composition | Combine endpoint values at −1 and 1 with a second derivative value at 1/2 for y‴ = 6. Observe t³, its second derivative and its integral back to zero | 6/6 | — |
| ode | composition | Use two pairs of endpoint values for y and y″ to recover t⁴ from y⁽⁴⁾ = 24. Compare the slope with the signed integral from zero | 4/4 | — |
| ode | scale | Recover t¹² from the constant 12! and twelve vanishing initial values at zero, then evaluate at 10³⁰ | 1/1 | — |
| pde | core | Transport n x² at speed 2t with source n. Exclude a negative trace coefficient and compare u, u_x and u_t at (3,1) | 24/24 | — |
| pde | boundary | An undefined initial time removes every result. An undefined observation time removes only that observation | 9/9 | — |
| pde | boundary | With zero speed, source 2t and trace 1 at time 1, the observations n², 0 and 2n coincide at n = 0 | 9/9 | — |
| pde | composition | At x = 1 + n² and t = n the characteristic meets the trace x² − x at x = 2 and t = 1. Combine its value with the integrated source and both partials | 9/9 | — |
| pde | composition | Sample the transported cubic 2x³ at four points on x = n + t/2. Deduplicate equal values and compare the spatial and temporal slopes | 9/9 | — |
| pde | scale | Speed 17t¹⁶ and trace x¹⁶ at time zero give u(0,n) = n²⁷². Recover the exact 1,633-digit integer at n = 10⁶ | 1/1 | — |
| analysis-continuity | core | Test uniform convergence of t^k on [0,1/n] and fill the hole of (n−1)t/(nt) at zero | 24/24 | — |
| analysis-continuity | boundary | Compare pointwise and uniform convergence of (1+t)t^k on [−1,n] as the interval reaches and passes one | 16/16 | — |
| analysis-continuity | boundary | At the single point 2, the uniform limit of 3+t+(t−n)t^k exists exactly when n is 2 | 6/6 | — |
| analysis-continuity | composition | Join (t²−1)/(t−1) to t+n at one, find the continuous assignment and test the value two | 9/9 | — |
| analysis-continuity | composition | Evaluate at n/2 the uniform limit of 1+2t²+(1−t²)t^k on [−1,1] and the pointwise limit of 1+2t²+t^k on [0,1] | 9/9 | — |
| analysis-continuity | scale | Certify uniform convergence of t^k on [0,1−10⁻³⁰] by its exact rational endpoint | 1/1 | — |
| analysis-compactness | core | Missing limits and first points outside (−3,3) for the union of n/k and n+1/k, with k positive | 24/24 | — |
| analysis-compactness | boundary | Compare compactness of n/k with coverage by (0,2) as n changes sign or the sequence collapses to zero | 12/12 | — |
| analysis-compactness | boundary | An undefined point suppresses the union, an undefined radius suppresses one query and a negative radius gives an empty ball | 9/9 | — |
| analysis-compactness | composition | Test whether the sequences 3/k and 1+n/(2k) supply each other’s missing limits inside a common open ball | 8/8 | — |
| analysis-compactness | composition | Cover zero and both tails ±6/k by five open balls, detecting the uncovered endpoints ±2 before the central radius increases | 8/8 | — |
| analysis-compactness | scale | Find the first uncovered value of 1/k when the open ball centered at one excludes its lower endpoint 10⁻³⁰ | 1/1 | — |
| analysis-measure | core | A negative weight invalidates the space, zero merges two integrals and a positive weight separates them | 24/24 | — |
| analysis-measure | boundary | On the empty space the empty function is measurable and its integral is zero | 4/4 | — |
| analysis-measure | boundary | Changing a value on a point of zero weight can split the only atom and invalidate the integral | 8/8 | — |
| analysis-measure | composition | Overlapping generators isolate a singleton while the tested set splits a two-point atom. Compare its inner and outer masses with both atom masses | 8/8 | — |
| analysis-measure | composition | Equal rational values on an atom give integral 2/n minus 1. At a zero divisor only the complementary event mass remains | 12/12 | — |
| analysis-measure | scale | Certify the integral of the point index under counting measure with 32 singleton generators and 4,294,967,296 measurable sets | 1/1 | — |
| logic-induction | core | Enable a base fact and then the first step of a chain with a two-premise final rule | 24/24 | — |
| logic-induction | boundary | Distinguish a fixed point supported by cycles from the least fixed point before and after seeding one cycle | 6/6 | — |
| logic-induction | boundary | Replay a proof with shared premises and reject a premature conclusion or an unjustified final step | 8/8 | — |
| logic-induction | composition | Vary a predicate across a missing reachable atom, the least fixed point and an invariant that fails closure | 9/9 | — |
| logic-induction | composition | Project partial rational labels through a conjunction and merge three equal labels at n = 4 | 15/15 | — |
| logic-induction | scale | Derive all 64 atoms along a reversed chain from the last listed fact | 1/1 | — |
| logic-conjectures | core | Generate all minimal implications to atom 4. A conjunction proves it via 3, and a later alternative needs only atom 2 | 24/24 | — |
| logic-conjectures | boundary | Only a positive reciprocal enables the unconditional fact. An undefined or negative guard leaves atom 0 necessary | 9/9 | — |
| logic-conjectures | boundary | Mutual implication alone has the empty countermodel. Adding fact 1 gives atom 2 a proof of height two | 8/8 | — |
| logic-conjectures | composition | Compose two branches of different lengths. A direct rule lowers the shortest proof height from three to one | 8/8 | — |
| logic-conjectures | composition | Combine two independent pairs of sufficient hypotheses. A shortcut through atom 1 replaces exactly two of four minimal conjunctions | 8/8 | — |
| logic-conjectures | scale | Recover the least countermodel on 64 atoms after a chain of sixteen rule applications. Bits 0 through 14 and bit 63 hold | 1/1 | — |
| ode | composition | For y′ = n + y² with y(0) = 0, the first, third and fifth derivatives at zero are n, 2n² and 16n³. The solution is a tangent, a constant or a hyperbolic tangent | 12/12 | — |
| ode | composition | Write θ″ = −sin θ as a polynomial system for θ, its sine and its cosine. From θ(0) = 0 and θ′(0) = n, compare θ‴ = −n and θ⁽⁵⁾ = n³ + n with the invariant sin² + cos² | 12/12 | — |
| ode | boundary | For y″ = −ny with y(0) = 2 and y′(0) = 3, only n = 0 gives a polynomial. Other values of n have y″(0) and no result at t = 1 | 6/6 | — |
| ode | boundary | The solution of y′ = tⁿ from y(0) = 0 has degree n + 1. Degree 16 is the last one reported at another time | 4/4 | — |
| ode | boundary | Start y′ = 2 from y = 1 at t = 1/n and read y(1) = 3 − 2/n. An undefined start has no results | 9/9 | — |
| ode | composition | Solve a′ = n, b′ = a² and c″ = ta from t = 1. All three unknowns are polynomials, sampled at t = 5/2 | 6/6 | — |
| ode | scale | Recover the exact ninth derivatives of all three Lorenz coordinates at (1,1,1) with the parameters 10, 28 and 8/3 | 2/2 | — |
| pde | composition | The plane heat equation carries x⁴ + nx²y² to t = 1/2. At (1,−1) compare u = 10 + 4n, u_t = 24 + 8n and u_xy = −4n | 12/12 | — |
| pde | composition | The plane wave equation starts from x²y² with velocity nxy. At (1,2) and t = 1 compare u = 28/3 + 2n, u_t = 34/3 + 2n and u_xx = 10 | 6/6 | — |
| pde | composition | Under u_t + uu_x = 0 the line nx evolves to nx/(1 + nt). At x = 3 and t = 0 compare u_t = −3n², u_tt = 6n³ and u_xt = −n² | 12/12 | — |
| pde | boundary | Add nu to the heat equation. From x² the solution is a polynomial in time only for n = 0, so n = 1 has no results at t = 1 | 6/6 | — |
| pde | composition | Two diffusing species react by u_t = u_xx − uv and v_t = v_xx + uv from x² and nx. Their sum obeys the heat equation, while u_tt = n² − 9n at x = 1 | 9/9 | — |
| pde | scale | Follow the Korteweg–de Vries equation u_t + 6uu_x + u_xxx = 0 from x³ − x and recover u_xttt at x = 1 | 1/1 | — |
| pde | scale | Spread (x + y + z)⁶ by the heat equation in three dimensions and recover u(1,2,3) at t = 1 | 1/1 | — |
| linear-systems | boundary | Over the field of four elements, a singular pair of equations is consistent exactly when n is odd | 24/24 | — |
| linear-systems | composition | Solve two equations over the eighth cyclotomic field and report the coordinate of r² in each unknown | 24/24 | — |
| linear-systems | scale | Interpolate x⁶ + n through the six nodes r, r + 1, …, r + 5 of the field of 2,401 elements by eliminating a 6 × 6 Vandermonde system | 4/4 | — |
| polynomial-identities | boundary | Over the integers modulo 6, (x + n)³ agrees with x³ + n³ at every point although their coefficients differ for odd n | 24/24 | — |
| polynomial-identities | boundary | Over the rationals with √2 adjoined, dividing by r² − n leaves the polynomial undefined exactly when n = 2 | 24/24 | — |
| polynomial-identities | composition | In the integers with i and then √2 adjoined, report the i√2-coordinate of (1 + i√2)ⁿ | 24/24 | — |
| polynomial-identities | composition | With ε² = 0, the ε-coordinate of xⁿ at 3 + ε is the derivative n·3ⁿ⁻¹ | 24/24 | — |
| polynomial-identities | scale | Over the field of 256 elements, 272 products of field elements reduce (x + r)¹⁶ to x¹⁶ + r¹⁶ | 1/1 | — |
| linear-matrices | boundary | A 4 × 4 determinant and inverse as the last row passes through the sum of the others | 24/24 | — |
| linear-matrices | boundary | Determinant and inverse trace of a scaled 5 × 5 Hilbert matrix, singular at scale zero | 18/18 | — |
| linear-matrices | composition | Inverse of a product with a square of order six and the determinant of the product | 10/10 | — |
| linear-matrices | boundary | Even the zeroth power of the inverse of a singular 7 × 7 matrix is undefined | 12/12 | — |
| linear-matrices | scale | Determinants of 8 × 8 tridiagonal matrices, singular for the unit diagonal | 12/12 | — |
| linear-matrices | scale | A corner entry of the inverse of an 8 × 8 tridiagonal matrix | 8/8 | — |
| statistics-regression | boundary | Two predictors fix every coefficient until the second doubles the first, which leaves the intercept and their joint effect | 24/24 | — |
| statistics-regression | composition | Every minimizing plane agrees on predictions and residuals in the span of the weighted rows and on the losses, though no slope is fixed | 10/10 | — |
| statistics-regression | boundary | A row of weight zero may leave its measurements undefined, a negative weight or an undefined measurement at positive weight leaves no fit and an undefined query point has no prediction | 12/12 | — |
| statistics-regression | boundary | A constant response leaves R² undefined beside a zero loss, while an exact fit through three rows has R² one | 16/16 | — |
| statistics-regression | scale | Recover three coefficients and the intercept exactly from a predictor near both signs of 10³⁰ and extrapolate one step | 12/12 | — |
| statistics-regression | composition | A design with a single listed predictor keeps every distinct result of the line under rescaled weights | 12/12 | — |
| rational-ratios | boundary | Observe a+b when a/b = n for two rational unknowns, with a vanishing sum and a vanishing numerator | 24/24 | — |
| rational-ratios | boundary | The excluded denominator a-b removes one observed value of 2a+nb unless the observation is constant | 18/18 | — |
| rational-ratios | composition | A sum a+b = n and a ratio a/b = 1 fix both unknowns unless the shared value is the excluded zero | 24/24 | — |
| rational-ratios | composition | A second alternative in another unknown restores the observed value a = 0 only when the first one does | 8/8 | — |
| rational-ratios | scale | Solve a+b = n and (a-b)/(a+b) = 0 for both signs of 10³⁰ | 12/12 | — |
| rational-ratios | composition | The alternative rates u/n = 2 or u/n = n stated with an observed unknown keep the results of the one-unknown form | 24/24 | — |

Generated by `cargo run --locked -- measure --write`. CI replays the workload and checks this table on every pull request and on main.
