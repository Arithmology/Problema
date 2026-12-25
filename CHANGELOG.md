# Problema changelog

What changed, newest first. Dates are those of the merge.

[README](README.md) · [Documentation](docs/README.md) · [Contributing](CONTRIBUTING.md)

## Unreleased

### 2026-12-25

- Lean now reads the wording itself. Every certificate that checks fidelity
  proves [`Stated`](docs/specification.md#reading-of-the-texts): Lean's
  readers find the same question in the JSON problem and in its English
  statement, and a Lean dictionary of all published question classes says that
  it means the reference specification. A forged number, operator, opening
  line or JSON object fails in Lean. This includes the families that edition
  23 adds or widens. Every opening line is ASCII, so the kernel compares
  letters with a fast writer; only a text with letters beyond ASCII, such as a
  name in another script, makes it run both readers, which is slower. Rust only
  prints the two texts. The symbolic family proof and the answer text are not
  read yet; `family --symbolic` says `UNPROVED wording`. Inputs with `-0` are
  refused, since Lean writes zero as `0`.

- Coverage weighs each check by its cost. A check over a ring with an adjoined
  root of degree $d$ counts as $d(d-1)$ ordinary checks, and one Lean run holds
  checks worth at most 96. The 24 cyclotomic checks now run as three runs of 8,
  each well inside the time limit of one process.

- Finite questions with ten, eleven or twelve variables now certify the
  assignments they name. The guide promised twelve, but Lean's limit on
  nested instances stopped every such proof above nine.

- Tried Problema on [questions that nobody here wrote](standard/outside/README.md),
  1,420 of them from DeepMind's Mathematics Dataset. It can state 1,208 and
  certifies an answer to 1,172, joining several certificates for 314 of them in
  a last step that is not proved. No answer differs from the published one, and
  one question is proved to have no single answer. The largest gaps are primes,
  questions inside questions, and roots and factors of polynomials.

- Edition 23 widens five families and adds 429 checks while preserving all
  4,167 earlier results. [Linear systems](docs/guide.md#linear-systems-over-finite-and-number-fields)
  now work over every finite field and number field, and
  [polynomial identities](docs/guide.md#polynomial-identities-over-rings) over
  the integers, the integers modulo $n$, those fields and towers of monic
  extensions, including identities as functions on finite rings. Lean proves
  matrix determinants and inverses of every order,
  [proportions in several unknowns](docs/guide.md#several-unknowns) and
  [least squares with several predictors](docs/guide.md#several-predictors).
  The register now lists four gaps it had missed: matrices over other
  fields, proportions with unknowns on both sides, fits without an intercept
  or by other criteria, and primality tests and prime factorizations. 14 of
  the 66 families remain proved for their whole target.

- Added [systems of differential equations](docs/guide.md#systems-of-differential-equations):
  polynomial right sides of any order, with any number of unknowns and space
  variables, nonlinear ones included. Lean proves that the solution exists as a
  power series, is unique and has the reported derivatives. Edition 22 adds 98
  checks, including the Lorenz, heat, wave and Korteweg–de Vries equations, and
  preserves all 4,069 earlier results.

- The coverage register now separates [how much of a target is proved](docs/coverage.md#targets-and-proofs)
  from how strong the evidence is. Of the 66 families, 14 are proved for the
  whole target and 52 for a part of it. Each part lists its missing pieces and,
  where one exists, the limit that no procedure can pass. The earlier headline
  counted all 66 as complete.

- CI now checks [compatibility with Nietslov](docs/guide.md#manifest). A pinned
  build reads all 4,069 published questions and solves 2,836. Each solution is
  verified, decoded and compared with the certified answer. The earlier check
  only compiled the questions, and was skipped unless a variable named a
  local build.

- Decoded listings now use the certified form. Neighbouring intervals are
  merged, and equations list their points.

- CI checks each pull request once, on its merge result. Coverage batches
  share proof replays, and each version of the Kani rules is verified once.

### 2026-12-24

- The project now lives at [github.com/Porismo/Problema](https://github.com/Porismo/Problema). GitHub redirects the old address.
- The README, the documentation and this changelog follow the structure shared by every Porismo project.

### 2026-12-22

- Added [history generalization](docs/guide.md#generalize-a-verified-history).
  Widen matched families, certify minimum observation precision, transport
  witnesses and design arbitrarily long finite chains of reductions.

- Added [proof progress](docs/guide.md#how-much-closer-is-a-solution) with
  certified remaining cost, sharp comparisons across undisclosed
  continuations and a worst-case ranking of proposed discoveries.

- Added [two-sided history design](docs/guide.md#design-two-histories-together).
  Generate inverse families with exact step budgets, certified exclusions,
  composable residuals and recursive reductions. Power families include
  direct parameter formulas and bounded counts.

- Added [history design](docs/guide.md#design-a-history) with exact inverse
  parameter classes, nested repetition, and infinite families of positive
  starts that join a prescribed Collatz trajectory.

- Added [matched problem designs](docs/guide.md#design-matched-problems)
  with controlled parameter changes, exact outcome comparisons, boundary
  and transfer certificates, and pairs of infinite Collatz families.

### 2026-12-21

- Added [inductive orbit certificates](docs/guide.md#inductive-proofs-for-repeated-processes)
  for counter systems, exact repetition limits, infinite paths and
  families of arbitrarily late first descents.

- Added [certified compression](docs/guide.md#compressing-a-search) for
  weighted paths and Collatz continuations. It preserves multiplicities,
  verifies price extrema and recovers original paths by rank.

- Added [ranked dependencies](docs/guide.md#discovering-dependencies) with
  automatic affine lemma discovery, certified follow-up problems,
  composition and optional exhaustive exclusion of alternatives.

- Added [Collatz descent](docs/guide.md#collatz-descent) with exact first
  descents on residue classes, follow-up problems and a uniform bound
  on the fraction of starts still unresolved at a given horizon.

- Added [manifest series](docs/guide.md#stream-a-series-of-problems) for a
  requested number of parameter values and a reproducible comparison of
  native Nietslov replay with independently certified Problema answers.

- Extended [manifest export](docs/guide.md#manifest) to every family in edition 21.
  Registering a finite rational family now requires its translation at build
  time. The compiler check follows the full benchmark register.

- Added seven [composable families](standard/README.md#typed-proofs) for
  ordinary and partial differential equations, continuity, compactness,
  measure, induction and conjecture discovery. Edition 21 adds 421 checks and preserves all 3,648 earlier results.

- Added ten [composable families](standard/README.md#typed-proofs) for
  triangle measurements, trigonometric identities and equations,
  limits, differentiation, integration, convergence, groups, rings
  and fields. Edition 20 adds 607 checks and preserves all 3,041 earlier results.

- Added ten [composable families](standard/README.md#typed-proofs) for
  integer regions, projections, divisibility, nonlinear systems, rational
  equations, triangular systems, plane geometry, radicals, inequalities
  and piecewise equations. Edition 19 adds 623 checks and preserves all 2,418 earlier results.

- Added ten [composable families](standard/README.md#typed-proofs) for
  linear systems, subspaces, spectra, polynomial factors and roots,
  symmetry, connectedness, homeomorphisms, first-order logic and
  solid geometry. Edition 18 adds 585 checks and preserves all
  1,833 earlier results.

### 2026-12-20

- Added [manifest export](docs/guide.md#manifest) for concrete questions, family
  grids and problems constructed from counting formulas. The exporter uses
  native Nietslov v1 goals and decodes verified answers with `--answer`.

- Added [estimators and sampling distributions](docs/guide.md#estimators-and-sampling-distributions)
  for all eight questions. Edition 16 retains all 1,144 earlier results and
  adds 69 checks, including a sample mean over 32 independent binary draws.

- Added ten [composable families](standard/README.md#typed-proofs) across
  statistical inference, sums, coordinate geometry, matrices, polynomial
  identities, recurrences, inclusion-exclusion, generating functions,
  distributions and finite topology. Edition 17 adds 620 checks and
  preserves all 1,213 earlier results.

- Added [weighted linear regression](docs/guide.md#weighted-linear-regression)
  for all eight questions. Only results shared by every minimizing line
  are eligible. Edition 15 adds 90 checks and retains all 1,054 prior results.

- Added [population moments](docs/guide.md#population-moments) on finite weighted
  spaces across all eight questions. Edition 14 adds 85 checks and retains
  all 969 previous results. Coverage replay now uses two parallel workers.

- Added [finite probability events](docs/guide.md#finite-probability-events),
  including conditioning and independence across all eight questions.
  Edition 13 adds 78 checks and retains all 891 previous results.

- Added [ratios, proportions and rates](docs/guide.md#ratios-proportions-and-rates)
  over one rational unknown, including identities with excluded points.
  Edition 12 adds 91 checks and retains all 800 previous results.

- Added [exact rational arithmetic](docs/guide.md#exact-rational-values) across all
  eight questions. Edition 11 adds 77 checks and retains all 723 earlier results.

- Added [integer unions and exclusions](docs/guide.md#integer-unions-and-exclusions)
  for all eight questions. Edition 10 adds 78 checks and retains all 645 prior results.

- Added [exact signed integer powers](docs/guide.md#exact-integer-powers), including
  reciprocal equations. Edition 9 adds 101 checks.

- Added [general integer quadratics](docs/guide.md#integer-quadratics) across all eight
  questions, including linear and constant cases. Edition 8 adds 87 checks.

- Extended [automatic reformulation](examples/reformulation/README.md) to all eight
  question types. Added arithmetic proofs and blocked listings for the five
  remaining edition-seven probes. All 457 checks now form a regression baseline.

### 2026-12-19

- Added [certified counting reformulations](examples/reformulation/README.md),
  inverse generation and comparison against decision diagrams.
- Added integer flows, cuts and bipartite matchings. [#16](https://github.com/Porismo/Problema/pull/16)
- Added reachability, connectivity, acyclicity, trees and simple paths to the
  graph language. [#14](https://github.com/Porismo/Problema/pull/14)
- Added permutations, repeated symbols, graph colorings and total functions.
  [#13](https://github.com/Porismo/Problema/pull/13) · [#12](https://github.com/Porismo/Problema/pull/12)
- Added finite sets, relations and propositional logic with decision diagrams.
  [#11](https://github.com/Porismo/Problema/pull/11) · [#10](https://github.com/Porismo/Problema/pull/10)
- Moved the engine and command line to Rust. [#9](https://github.com/Porismo/Problema/pull/9)
- Introduced the [coverage register](docs/coverage.md) and proofs of completeness
  and composition. [#8](https://github.com/Porismo/Problema/pull/8) · [#7](https://github.com/Porismo/Problema/pull/7)
- Added reversible integer reductions and proofs over parameterized families.
  [#6](https://github.com/Porismo/Problema/pull/6) · [#5](https://github.com/Porismo/Problema/pull/5)
- Added statement fidelity, finite domains and theorem-level axiom reports.
  [#4](https://github.com/Porismo/Problema/pull/4) · [#3](https://github.com/Porismo/Problema/pull/3) · [#2](https://github.com/Porismo/Problema/pull/2)
- Introduced mathematical problem generation and independent certificate checking.
  [#1](https://github.com/Porismo/Problema/pull/1)
