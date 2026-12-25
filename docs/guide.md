# Problema guide

Run the engine, choose what to ask, and find a worked example for your task.

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md)

Generate a mathematical question and its solutions from one specification.
Every published solution carries three judgments and a coverage report, all
checked by Lean and Nanoda.

| Obligation | What it establishes |
|---|---|
| Fidelity | The solver's formal question agrees with a separate reading of the controlled statement. |
| Coherence | The question keeps its promises, such as existence or uniqueness. |
| Validity | The submitted answer meets the question's response condition. |
| Coverage | A particular assignment satisfies the givens, or no assignment can. |

[**Mathematical coverage**](coverage.md) tracks which problem families the
engine can generate, solve and certify against a fixed [standard](../standard/README.md).
It names the proved part of each family and [what is missing](coverage.md#targets-and-proofs).
The coverage judgment above concerns feasibility of one problem.

For the same public predicate $x^2=9$ over the integers, changing one field changes
what a correct result means.

| Ask | Question | Checked result |
|---|---|---|
| `one` | Give one root | Either −3 or 3 works |
| `all` | Give every root | {−3, 3} |
| `unique` | Give the unique root | The promise is false. Two roots witness the failure. |
| `max` | Give the largest root | 3, with proof that no larger root exists |

The [mathematical specification](specification.md) gives the proofs behind these judgments. The [Lean core](../Problema/Core.lean) and the [examples beyond the CLI](../Problema/Examples.lean) show the same contracts in Lean.

## Find a task

Each row runs from the repository root. Follow the link for the method, its limits and the shape of the answer.

| Task | Command |
| --- | --- |
| Read the question before solving | `problema language examples/roots.json` |
| Export a [mathematical manifest](#manifest) | `problema manifest examples/sum.json` |
| Check whether the givens have a solution | `problema cover examples/roots.json` |
| Export a proof to a new file | `problema verify examples/roots.json roots-proof.json --emit Roots.lean` |
| Find where two questions differ | `problema compare examples/sum.json examples/diagonal.json` |
| [Invert tests for a confidence set](#finite-hypothesis-tests-and-confidence-intervals) | `problema family examples/inference.json` |
| [Sum a polynomial over an arithmetic grid](#finite-sums) | `problema family examples/summation.json` |
| [Intersect lines and certify nearest points](#coordinate-geometry) | `problema family examples/coordinate.json` |
| [Compute matrix powers and inverses](#rational-matrices) | `problema family examples/matrices.json` |
| [Test exact multivariate identities](#multivariate-polynomial-identities) | `problema family examples/polynomial.json` |
| [Design two histories and certify the exact cost limits](#design-two-histories-together) | `problema history examples/history/powers.json` |
| [Prescribe observations and construct infinite families](#design-a-history) | `problema history examples/history/tower.json` |
| [Vary one parameter, locate changes and certify transfers](#design-matched-problems) | `problema relate examples/relate/count.json` |
| [Synthesize ranks, analyze loops and construct delayed descents](#inductive-proofs-for-repeated-processes) | `problema orbits examples/orbits/late.json` |
| [Count paths, certify extrema and recover a ranked witness](#compressing-a-search) | `problema compress examples/compression/routing.json` |
| [Discover dependencies and certify remaining cases](#discovering-dependencies) | `problema dependencies examples/dependencies/binary.json` |
| [Certify Collatz descent and generate follow-up problems](#collatz-descent) | `problema collatz examples/collatz/start.json` |
| [Jump to a term of an affine recurrence](#affine-recurrences) | `problema family examples/recurrence.json` |
| [Count words that hit overlapping groups](#counting-by-inclusion-exclusion) | `problema family examples/counting.json` |
| [Extract generating function coefficients](#ordinary-generating-functions) | `problema family examples/generating.json` |
| [Find quantiles of mixed distributions](#discrete-and-continuous-distributions) | `problema family examples/distribution.json` |
| [Check continuity on a finite space](#finite-topological-spaces) | `problema family examples/topology.json` |
| [Solve a rational linear system](#rational-linear-systems) | `problema family examples/linsolve.json` |
| [Project onto a rational subspace](#rational-subspaces) | `problema family examples/subspaces.json` |
| [Diagonalize a rational 2 × 2 matrix](#rational-eigenvalues-and-diagonalization) | `problema family examples/spectrum.json` |
| [Divide polynomials and check multiplicities](#polynomial-factors) | `problema family examples/factors.json` |
| [Find all rational or integer roots](#rational-and-integer-polynomial-roots) | `problema family examples/polyroots.json` |
| [Count necklaces and bracelets](#counting-up-to-symmetry) | `problema family examples/symmetry.json` |
| [Find connected components](#connected-components-of-finite-spaces) | `problema family examples/components.json` |
| [Decide whether two finite spaces are homeomorphic](#homeomorphisms-of-finite-spaces) | `problema family examples/homeomorphism.json` |
| [Count models of a first-order theory](#first-order-logic-on-finite-domains) | `problema family examples/quantified.json` |
| [Measure unions and differences of solids](#axis-aligned-solids) | `problema family examples/solids.json` |
| [Count and index bounded integer tuples](#integer-tuples-with-a-bounded-sum) | `problema family examples/regions.json` |
| [Eliminate unbounded integer quantifiers](#quantified-integer-projections) | `problema family examples/projections.json` |
| [Find common divisors and multiples](#integer-divisibility) | `problema family examples/divisors.json` |
| [Solve coupled conics over integer pairs](#coupled-nonlinear-integer-equations) | `problema family examples/nonlinear.json` |
| [Solve rational equations while excluding poles](#rational-equations-with-denominator-restrictions) | `problema family examples/equations.json` |
| [Project solutions of triangular polynomial systems](#triangular-polynomial-systems) | `problema family examples/polysys.json` |
| [Test triangle similarity and construct circumcenters](#plane-constructions-and-triangle-similarity) | `problema family examples/plane.json` |
| [Compare quadratic radicals exactly](#exact-quadratic-radicals) | `problema family examples/radicals.json` |
| [Solve factored real inequalities](#real-polynomial-and-rational-inequalities) | `problema family examples/signs.json` |
| [Find roots of piecewise affine functions](#piecewise-and-absolute-value-equations) | `problema family examples/piecewise.json` |
| [Recover triangle lengths and angle ratios](#triangle-lengths-and-angles) | `problema family examples/triangles.json` |
| [Check a trigonometric identity](#trigonometric-identities-on-the-rational-unit-circle) | `problema family examples/trigpoly.json` |
| [Solve periodic sine and cosine equations](#periodic-sine-and-cosine-equations) | `problema family examples/rotations.json` |
| [Compare one-sided function limits](#function-limits) | `problema family examples/approach.json` |
| [Differentiate polynomials and find strict extrema](#polynomial-derivatives-and-strict-local-extrema) | `problema family examples/derivatives.json` |
| [Integrate polynomials exactly](#polynomial-integrals) | `problema family examples/integrals.json` |
| [Test convergence and sum series](#sequence-limits-and-infinite-sums) | `problema family examples/convergence.json` |
| [Find generated subgroups and test maps](#finite-groups) | `problema family examples/finitegroups.json` |
| [Compute in finite quotient rings](#finite-rings-and-quotients) | `problema family examples/rings.json` |
| [Check finite fields and embeddings](#finite-fields-and-extensions) | `problema family examples/extensions.json` |
| [Solve polynomial ODEs with mixed boundary data](#ordinary-differential-equations) | `problema family examples/ode.json` |
| [Recover a transport solution and its partial derivatives](#polynomial-transport) | `problema family examples/pde.json` |
| [Differentiate the solution of a nonlinear system exactly](#systems-of-differential-equations) | `problema family examples/evolution.json` |
| [Check continuity and uniform convergence](#continuity-and-uniform-convergence) | `problema family examples/continuity.json` |
| [Find a missing limit point or the first uncovered term](#compactness-on-the-rational-line) | `problema family examples/compactness.json` |
| [Compute measurable envelopes and exact integrals](#finite-measures-and-simple-integrals) | `problema family examples/measure.json` |
| [Verify inductive invariants and derivations](#inductive-definitions-and-induction-proofs) | `problema family examples/induction.json` |
| [Discover minimal sufficient premises and refute conjectures](#generating-and-proving-horn-implications) | `problema family examples/conjectures.json` |
| Compute [sampling probabilities and estimation error](#estimators-and-sampling-distributions) | `problema family examples/estimation.json` |
| Fit [weighted lines and certify residuals](#weighted-linear-regression) | `problema family examples/regression.json` |
| Compute [expectation, variance and covariance](#population-moments) | `problema family examples/moments.json` |
| Compute [conditional probabilities and independence](#finite-probability-events) | `problema family examples/events.json` |
| Recover an unknown quantity from [ratios and rates](#ratios-proportions-and-rates) | `problema family examples/ratios.json` |
| Compare and simplify [exact rational values](#exact-rational-values) | `problema family examples/fractions.json` |
| Count ranges with exclusions and prove every parameter case | [Integer unions](#integer-unions-and-exclusions) · `problema family examples/unions.json --symbolic` |
| Prove [exact powers](#exact-integer-powers) across a parameter family | `problema family examples/powers.json --symbolic` |
| Solve [integer quadratics](#integer-quadratics) across all eight questions | `problema family examples/quadratics.json` |
| Check every sample in a grid | `problema family examples/split.json` |
| Prove the same family for every integer parameter | `problema family examples/split.json --symbolic` |
| Compare [certified routes for all eight question types](../examples/reformulation/README.md) | `problema reformulate examples/balanced.json --baseline` |
| Generate a problem and proof from a formula | `problema synthesize examples/reformulation/product.json` |
| Replay the coverage register | `problema measure --check` |

## Run

Use rustup and the full [Lean 4.37.1 distribution](https://github.com/leanprover/lean4/releases/tag/v4.37.1)
on Linux or macOS. With elan installed, `lake build` selects the pinned version.
Cargo selects Rust 1.100.0 from [rust-toolchain.toml](../rust-toolchain.toml).
Build and run from a clean, trusted checkout. The binary and library use the
built Lean modules and Nanoda policy in that checkout. Rebuild after moving it.

```sh
lake build
cargo build --locked
export PATH="$PWD/target/debug:$PATH"
problema generate examples/roots.json > roots-proof.json
problema verify examples/roots.json roots-proof.json --emit Roots.lean
lake env lean Roots.lean
```

The roots certificate records the controlled wording, a normal form, proof rules and witnesses.
The verifier compiles them to theorems about the **original** problem. It checks
the terms with Lean, exports the theorems and their dependencies, then invokes
the independent [Nanoda](https://github.com/ammkrn/nanoda_lib) type checker.
The optional Lean file is written only on success and must be a new path.

The [Rust API](../src/lib.rs) uses the same JSON objects as the CLI. Use
`read` or `parse_json` at the input boundary to reject duplicate keys and
oversized data. `generate` and `verify` return checked results. Inspect
`refuted()` before using a result as an answer. For families, `expand`
returns only questions, `certify` checks a grid and `prove` checks the
universal statement.

```rust
use problema::{Check, generate, read, verify};

fn main() -> anyhow::Result<()> {
    let problem = read("examples/roots.json")?;
    let result = generate(&problem, true)?;
    let checked = verify(&problem, &result.certificate, Check::default())?;
    if !checked.refuted() {
        println!("{}", checked.certificate["answer"]);
    }
    Ok(())
}
```

### Manifest

Export the question before solving it. The CLI writes a single JSON
declaration to stdout. Export uses the same input validation as the Rust
API and needs no solver, Lean installation or proof.

```sh
problema manifest examples/sum.json | nietslov compile_manifest -
problema manifest examples/sum.json | nietslov manifest -
problema manifest --family examples/split.json > split.jsonl
problema manifest --formula examples/reformulation/product.json
```

The [sum](../examples/sum.json) asks for the number of ordered pairs.

```json
{"version":1,"unknowns":{"x":"0..10","y":"0..10"},"constraints":["(x+y)=10"],"goal":{"count":"all"}}
```

Use `problema::manifest(&problem)`, `family::manifests(&template)` or
`reformulation::manifest(&formula)` in Rust. Family export applies design
steps and binds parameters in [grid order](#generate-a-family). Each line
is a separate document for the compiler. An invalid question rejects the
whole grid before output. Formula export declares the constructed problem
and omits the counting plan.

**Compiler compatibility.** Export targets the [Nietslov v1 grammar](https://github.com/Porismo/Nietslov/blob/e32467b/docs/api.md).
A question can ask for more information than the source needs. Keep the
original problem to interpret the result. For instance, all eight questions
over a finite collection of fractions can use the same complete image.

| Source question | Native calculation | Reading the result |
|---|---|---|
| `one` | Minimize zero | Any optimizer is a witness |
| `unique` | Maximize squared distance between two feasible assignments | Zero gives a unique witness, positive distance refutes uniqueness |
| `count`, `classify` | Count assignments | Use the count or its size class |
| `prove`, `prove-le` | Count violations | Zero proves the claim |
| `min`, `max` | Minimize or maximize the cost | Return the attaining assignment |
| `all` | Sum one distinct power of two per assignment | Read the set bits in product order |

Boolean and set problems share repeated selectors and keep every free
input. Each gate has one value given its inputs. Cardinalities, membership
and flow balances can be declared directly. For counts, ranks among unused
labels represent permutations and matchings, and a single coordinate
represents each unordered vertex pair of a tree or acyclic digraph.
These changes of coordinates are bijections. Listings and optimizer
witnesses keep the source coordinates. Finite labels
share integer codes across axes. Solution masks use the last axis as the
fastest varying digit. The mask for the roots of $x^2=9$ over the enclosing
range $-3$ through $3$ is 65. Bits 0 and 6 select $-3$ and $3$.

Some questions use a complete set for every goal. Integer inequalities
partition the line at each change of truth. A bit then represents a whole
interval, including any infinite tail. A two-variable affine equation
can use one period of its primitive direction. For rational questions
the `image` goal returns distinct defined values. The equations retain
partial operations and exclude poles. Weighted data are normalized to
integer units before forming the statistical expressions. Large integer
coefficients are written in base $10^{30}$. A large square equation with
an integer right-hand side can use a rational image for counting because
every rational root is integral. An unrestricted ratio image can return
`cofinite` with exact `excluded` points. Its listing starts with
`"rationals-except"`.

Use `manifest_answer(&problem, &answer)` or `--answer` on a verified
Nietslov **answer field**. Decoding returns a source value, a listing or
a symbolic set. A refuted promise gives JSON `null`. This includes a verified
`{"kind":"empty"}` for `one`, `unique`, `min` or `max` over a finite
optimizer space with no feasible assignment. An unknown search
provides no answer to decode. Decoding is separate from verifying the
Nietslov certificate and from Problema's own certification.

```sh
problema manifest examples/roots.json > roots.json
nietslov manifest - < roots.json > result.json
jq -n --slurpfile m roots.json --slurpfile r result.json \
  '{operation:"verify",manifest:$m[0],certificate:$r[0].certificate,verifier:"native"}' |
  nietslov agent | jq -e '.result.valid and .result.binding == "against_input"' &&
jq -e '.answer' result.json > answer.json &&
problema manifest examples/roots.json --answer answer.json
# ["set",-3,3]
```

**Several declarations for one question**

Use `manifest_parts(&problem)` or `problema manifest FILE --parts` to
export a complete ordered plan before discovery. Each JSONL line is a
standalone v1 declaration. For a product in one rational coordinate,
take the union of the factor images, removing duplicates. For finite
products, fix a prefix and slice the next axis in source order. Add counts
over disjoint pages or concatenate masks using the exact page lengths,
including empty results. Pages target 64 mask bits or 16,384 primary
assignments. A plan with no applicable split returns a single declaration.
The original listing limit remains 4,096 positions. Finite splits are
bounded to 64 pages and all split documents together to 2 MiB.

For finite rational images the plan can expose guarded equations.
A radical keeps its sign, diagonal entries keep their ordering, triangle
measurements keep their sign and denominator tests, and each affine cell
keeps its endpoints. A flat solution interval suppresses finite roots.
Extremum parts require all lower derivatives to vanish and the first
nonzero derivative to have even order and the required strict sign.
A value query maps the surviving location through the polynomial.
An older receiver may reject these comparisons. The original single
declaration remains available without `--parts`.

Replay each certificate against its own declaration. Save the verified
`{"manifest": ..., "answer": ...}` records in order, then use
`manifest_parts_answer(&problem, &records)` or
`problema manifest FILE --parts --answer records.jsonl`. The CLI accepts
64 KiB per record and 4 MiB total. The decoder regenerates the plan and
checks the records. It performs no proof verification. A missing, unknown
or failed part leaves the question open. A complete run has a certificate
per part, with a separate discovery budget per request.

```sh
set -eu
echo '{"where":["values",["div",2,3],["div",4,6]],"ask":"unique"}' > q.json
problema manifest q.json --parts > plan.jsonl
while IFS= read -r m
do
  printf '%s\n' "$m" > part.json
  nietslov manifest - < part.json > result.json
  jq -n --slurpfile m part.json --slurpfile r result.json \
    '{operation:"verify",manifest:$m[0],certificate:$r[0].certificate,verifier:"native"}' |
    nietslov agent | jq -e '.result.valid and .result.binding == "against_input"' > /dev/null
  jq -c --slurpfile m part.json '{manifest:$m[0],answer:.answer}' result.json
done < plan.jsonl > records.jsonl
problema manifest q.json --parts --answer records.jsonl
# [2,3]
```

Every registered rational family provides a translation. For example,
`problema manifest --family examples/polyroots.json` keeps the polynomial
in the equation. The eight questions over each polynomial share its image.
Other families can introduce auxiliary coordinates, reduce closed inputs
such as operation tables or partition the domain into cells. The image
projects away the auxiliary coordinates. Keep the original question for
decoding and for checking the translation.

A [system of differential equations](#systems-of-differential-equations) has
no finite list of equations for its solution. Its declaration adds a
`definitions` object that names the coefficients of the power series. Each
definition is the recurrence that the equations give over earlier
coefficients. Nothing is solved in advance. Away from the initial time, one
more constraint requires the remaining coefficients to vanish. Nietslov
expands definitions as text and declines when they grow too large. High
derivatives of nonlinear systems reach that limit first.

CI builds Nietslov `e32467b` and gives it all 4,596 questions in edition 23.
It reads every question and solves 3,204. Each solution is verified against
the declaration, decoded and compared with the answer that the coverage run
certifies. The others return `unknown`. To repeat the check on the current
register with your own build, run

```sh
NIETSLOV=/path/to/nietslov cargo test --locked --lib -- --ignored --nocapture nietslov
```

A valid declaration can return `unknown`. Export rejects masks above
4,096 positions and documents above 2 MiB. The compiler also limits
expression expansion. No guessed search bound is imposed.

#### Stream a series of problems

For a family with one parameter, select one question by its `ask` field.
The series replaces the example parameter list with consecutive integers.
The starting value defaults to 1. For example, export 10,001 distinct
line-intersection problems, then continue at the next value.

```sh
problema manifest examples/coordinate.json --series all --count 10001 > first.jsonl
problema manifest examples/coordinate.json --series all --start 10002 --count 100 > next.jsonl
```

In Rust, `family::series(&template, "all", 1, n)?` yields ordinary grids
of at most 512 questions. Each supports `expand`, `manifests` and `certify`.
The original input and mathematical limits still apply per grid and problem.
A failed later grid can leave a prefix on stdout. Check the exit status
and line count. An absent or ambiguous question fails before streaming.

To compare both systems, run the [integration example](../examples/nietslov.rs)
from this checkout with the [proof tools](../README.md) and Nietslov on PATH.

```sh
lake build
cargo run --locked --example nietslov -- --count 18432 > run.jsonl
```

This divides the total across 16 existing families, in file order, giving
one extra problem to each of the first families for any remainder. Supply
one or more family paths after the count to replace the defaults. Use
`--start` to change the first integer in each family. Each question asks
for the complete solution set. Only the declaration goes to compilation
and discovery. Each found certificate must verify against that input.
The decoded result must agree with the independent Lean and Nanoda
certificate for the original problem. Rational image order is immaterial.

Each stdout row includes the source certificate, manifest, compilation and
discovery. Verified rows include native replay and the decoded answer.
An `unknown` retains its diagnostic and never receives a substitute answer.
The stderr summary counts questions, distinct declarations by JSON content,
verified matches and unknowns. Different declarations may be mathematically
equivalent. The example keeps one digest per distinct declaration.

### Check the meaning before solving

These commands print the question, recover its public JSON and check fidelity
without an answer. For an independent check, supply wording written or reviewed
separately with `--intent`. The same option works with a full submission.

```sh
problema language examples/sum.json > sum.txt
problema language --parse sum.txt
problema verify examples/sum.json --only fidelity --intent sum.txt
```

```text
Choose a named assignment.
Let $x range over 0..10.
Let $y range over 0..10.
Require (($x + $y) = 10).
Count the solutions.
```

Wording is canonical. Variables use `$`, ranges include both endpoints,
and parentheses fix the grouping. `allowed` denotes a table. For integer
constraints, `shift(k, p)` tests `p` at $x-k$ and `reflect(p)` tests it at $-x$.
The verifier parses the text back and requires the same typed public data.
It then checks a separate translation of that reading against the actual Lean
goal, including the rule **before** counting or optimization. Without an
external statement, this checks agreement internal to the specification.
Only a reader can confirm that the wording captures the intended task.

Lean reads both texts too. Every certificate has a theorem `stated` that quotes
the problem as compact JSON and the statement, letter by letter. It proves that
Lean's own readers find the same question in both, and that the
[Lean dictionary](../Problema/Meaning.lean) gives it the meaning that the proofs
are about. With `--intent`, the quoted statement is the supplied one. A family
that the dictionary does not list yet is reported as `UNPROVED wording`; see
[adding a family](../standard/README.md#adding-a-family).

For example, $x+y=10$ and $x=y$ each give **11** pairs in this square.
The following command proves that $(0,0)$ satisfies only the second rule.

```sh
problema compare examples/sum.json examples/diagonal.json --emit Difference.lean
```

Compare questions with the same request and variable names and types. The
tool searches for a difference in the domain, rule, objective or claim.
Both translations and the distinguishing assignment must pass both kernels.
An inconclusive search gives no evidence of equivalence.

### Can the assumptions hold?

Every full check includes a `coverage` field, even for a refutation. An
`inhabited` result includes a checked witness. An `empty` result requires
a proof of impossibility. For example, “every integer with $x^2=2$ satisfies
$x\le 2$” is true because no such integer exists. The verifier flags this as
vacuous. The answer to a counting question on the same set is simply zero.

```sh
problema verify examples/roots.json --only coverage
problema generate examples/roots.json --require-coverage
problema cover examples/dispatch.json --probes examples/probes.json --emit Reach.lean
```

`--only coverage` needs no answer and checks fidelity too. Use
`--require-coverage` on generation, full verification or grid expansion to
require an actual witness. If any row fails, the grid publishes no rows.

`problema cover` returns the full coverage evidence. For finite problems it also
checks both sides of each `if` and both truth values of each `implies`
antecedent, including outer branch conditions. Paths use zero-based JSON
array indices, including the operator at index zero. These are logical
conditions over feasible assignments, independent of evaluation order.
Additional named probes accept any well-typed finite Boolean expression.
The [dispatch probes](../examples/probes.json) show that a large van is possible
and a large van with rush service is impossible. Use `--require-all` to
require a witness for every condition. At most 64 extra checks are supported.
Each combined constraint must fit the normal expression limits.

### Which axioms does a solution use?

Every generated certificate includes `provenance.lean` (version and Git commit)
and `provenance.axioms` (the transitive dependencies of each checked theorem).
For the question asking for **all** integer roots of $x^2=9$, the latter is

```json
{
  "faithful": [],
  "stated": ["Classical.choice", "Quot.sound", "propext"],
  "coverage": [],
  "coherent": [],
  "correct": ["Classical.choice", "Quot.sound", "propext"],
  "released": ["Classical.choice", "Quot.sound", "propext"]
}
```

Asking for all roots makes sense even when there are none. The fidelity,
coverage and coherence proofs here need no axioms. The reading of the texts in
`stated` uses all three through the general reading theorems, so every
`released` entry lists them. The entries `correct` and `released` describe
this proof of the answer and the joint certificate. Another proof could use fewer axioms. A disproved
promise has a `refuted` entry. A disproved answer has an `incorrect` entry.

The verifier recomputes these lists and rejects any mismatch. The emitted Lean
file includes `#print axioms` for direct inspection. The [foundation proofs](../Problema/Foundation.lean)
translate each of [Lean’s three standard mathematical axioms](https://lean-lang.org/doc/reference/latest/Axioms/)
to a Problema contract and back. The translations themselves use zero axioms.

### Check another answer

To try a different correct answer, swap the order of the two roots in the bundle.
To check a proof that the answer {3} omits a root, run

```sh
problema verify examples/roots.json examples/missing.json
```

This reports inhabited coverage and `REFUTED validity` and exits with code 2.
For a single problem, exit 0 confirms the requested positive judgments, 2 reports
a proved refutation and 1 means unverified. A rejected proof does not establish
a false statement. Use `--only fidelity`, `--only coherence` or `--only validity`
to check one judgment. Only a joint positive check certifies a release.
The verifier reconstructs missing wording, coverage and provenance. Regenerate
older annotated certificates whose provenance omits a required theorem.

## Compose certified families

The [typed Lean API](../Problema/Standard.lean) covers integer bands, square
equations, finite products, affine integer systems with at most one free
coordinate, Boolean predicates, finite sets and relations, graph colorings,
arrangements, graph paths and networks. Each exposes a reference statement and a
solver for all eight questions. A [design](../Problema/Composition.lean) changes coordinates or adds
derived values. Applying it to both sides gives the new problem and its
certified answers.

```lean
import Problema.Standard
open Problema.Standard

def mirror : Steps Int Int := .thenDo .start (.reflect 10)
def exampleRoots := mirror.solve (Squares.run (9, 2))

#eval exampleRoots.answers.min.value  -- some 13
#eval exampleRoots.answers.max.value  -- some 7

example : Verified (mirror.design (Squares.reference (9, 2))) exampleRoots :=
  (Squares.composable.2 (9, 2) _ mirror).1
```

Here the original objective is to minimize or maximize $x$ subject to
$x^2=9$. The displayed coordinate is $y=10-x$. The minimum occurs at
$x=-3$, so the correct displayed answer is $13$. The second input, $2$,
is the bound for the separate universal question.

Run `lake env lean examples/Compositions.lean` for [all sixty-six families](../examples/Compositions.lean).
The [coverage rules](../standard/README.md#typed-proofs) distinguish proofs over
these inputs from the operational limits of the JSON tools below.

### How short can a solution or refutation be?

Fix the rules and the unit of cost. For a minimum of $k$, exhibit a legal
answer costing $k$ and prove empty coverage for every cheaper answer.
[Hardness.lean](../examples/Hardness.lean) connects these two obligations to
`Ask.optimize`, including when $k=0$.

- **Rotations.** One move applies associativity at any single subexpression.
  The shortest path from `a((bc)(de))` to `(((ab)(cd))e)` takes four moves.
  Four is maximal across the 14 bracketings. From the fully left-associated
  start, each of the 13 other bracketings takes at most three moves. Pair
  the four-move task with a one-move task and the cost is five moves or
  four parallel rounds.
- **Refutations.** Query one bit per node and name a violated input clause
  at every reachable leaf. Give two impossible alternatives a fresh selector
  bit. The minimum leaf count for the choice is the sum of the two minima.
  The minimum depth is one plus the larger minimum depth. Even two copies
  of the same task double the leaves. On $d$ bits the maxima are $2^d$
  leaves and $d$ queries. The example attaining both uses $2^d$ clauses.
  These bounds concern trees without sharing. They give no estimate of
  diagram size, Lean proof length or human effort.

[Impossibility.lean](../examples/Impossibility.lean) asks for 26 rows of five
bits with 13 ones per column and 16 disagreements per pair of columns.
The ten pairs demand 160 disagreements. Each row contributes at most six,
so the total cannot exceed 156. Any nine demands can hold together.
Keeping the column totals fixed, changing any one target to 12 minimizes
the sum of absolute changes. Deleting a demand has a separate minimum of one.

### How many examples identify the question?

Fix the alternative readings and what each test can observe. Minimize the
number of tests that distinguish the intended reading from every rival.
These costs describe the stated observations. They do not measure human effort.

In the balanced table example, allow any subset of the ten demands. Ask
whether a particular table is accepted. Each repair table is accepted exactly
when its designated demand is absent. Ten tables recover the entire subset.
Fewer cannot suffice because no table can expose two different single deletions.

In [the bit example](../examples/Hardness.lean), each label bans one word of
width $d$. Every word is banned, and removing any one ban admits its word.
Consider two tests with the width fixed.

| What can vary? | What can we ask? | Minimum |
|---|---|---|
| Symmetric bit comparison and request for one word or a count | Compare 00, 01, 11 or ask which output is required | 4 |
| Which bans remain | Ask whether a complete word is allowed | $2^d$ |

Complete words alone cannot distinguish equality from a comparison that always
returns true. Both reject every word. Equality itself needs four signed literal
occurrences in an AND/OR tree. Checking one named ban takes $d$ bit queries
in the worst case.

For widths 1 through 12, allow eight reads per named ban and four tests.
Maximizing the minimum refutation leaf count gives width 8 with the first
test model (256 leaves) and width 2 with the second (4 leaves).

### How hard is it to find a solution?

In the same example, lift at least one ban. Find any allowed word. One
question asks whether a named word is allowed. The solver sees the width
and the promise, and learns which bans were lifted only through its answers.

[Discovery](../examples/Hardness.lean) counts questions on the actual run
of a deterministic decision tree. A proposed word takes one question to
check, even without the promise. Finding a word can take $2^d-1$ questions
at width $d$. After that many distinct rejections the last word must be allowed.

How much does a hint help? Fix up to $k$ trees before the bans change.
A hint may select a tree for the resulting instance. A budget of $q$
questions suffices on every promised instance exactly when
$k(q+1) \ge 2^d$. Each tree can cover at most $q$ queried words and one
final guess along its rejection path. Below the bound a single instance
with just one allowed word defeats all the listed trees. When the bound holds,
one can divide the words into groups of at most $q+1$ and name the group
containing an allowed word.

With $b$ hint bits we can select among $2^b$ trees. At width 100,
a 96-bit hint reduces the exact worst case from $2^{100}-1$
questions to 15. With 100 bits it falls to zero. This measures access to
the bans. It gives no lower bound for discovering a mathematical proof
from a fully visible statement.

### How hard is it to verify a claim?

Fix the claim, the allowed inputs and the cost of each observation.
In [Verification](../examples/Hardness.lean), every assignment is allowed.
An untrusted message selects a deterministic tree from a fixed menu.
For a true claim at least one message must succeed. For a false claim
the checker must reject **every** message. The budget bounds the depth
of every tree, including rejection paths.

On each true input, find the smallest set of observations that forces
the claim to hold on every agreeing input. With unrestricted messages,
the largest such minimum is the exact worst-case cost. An accepting path
supplies those observations. Conversely a tree can check the values of
a proposed forcing pattern. This counts input reads only. The finite
examples charge nothing for preparing the menu or reading the message.

For the word example, admit even the table with every word banned.
With at most $k$ distinct messages, verifying that **some** word is
allowed takes at most $q$ reads exactly when $kq \ge 2^d$. At width 100,
96 bits of evidence give a minimum of 16 reads. The free final guess
in discovery must now be checked. Verifying that **no** word is allowed
requires all $2^d$ reads even with unrestricted messages. A single
unread word might be allowed.

The two switch rules below use six independent inputs each.

| Rule | Verify on | Verify off |
|---|---:|---:|
| A. $a \land (b \lor c \lor d \lor e \lor f)$ | 2 | 5 |
| B. $(a \land b) \lor ((c \lor d) \land (e \lor f))$ | 2 | 3 |

These are worst-case reads with unrestricted evidence. For A, if $a$
is on and the rest are off, all five other switches must be checked.
For B, exhibit one off switch from the first pair and one whole off
pair from the last two. Replace every input by a fresh copy of the same
rule. At $n$ levels both on claims cost $2^n$, while the off claims cost
$5^n$ and $3^n$. The proof uses disjoint inputs at every gate.

### How much closer is a solution?

[Progress.lean](../examples/Progress.lean) asks three questions under fixed
rules. Distance is the least remaining cost. Certifying it takes a completion
at that cost and an exclusion of every cheaper one. An empty set of legal
completions has no finite distance.

**Relative progress.** Suppose every proof must pass through X or Y.
Each letter names the entire unfinished state, including reusable results.
Only the prices of reaching those states are known.

| Minimum entry cost | X | Y |
|---|---:|---:|
| Before | 9 | 12 |
| After | 6 | 7 |

Every old proof has a replacement saving at least three. If a completion
exists, the optimum improves by three to five units, even if the best
route changes. Either endpoint is possible when only one state can finish.
An unpriced shortcut around both states can invalidate the comparison.

The [exhaustive Collatz example](../examples/dependencies/exhaustive.json)
leaves 16 classes. Suppose a method requires a separate proof for each,
costing one unit per submission plus the work inside it, with no sharing.
The [completion theorem](../Problema/Completion.lean) makes any one of these
class proofs sufficient for the entire conjecture. Charge one more unit
for applying that theorem. From any old completion costing $n$, there is
one costing at most $1+\lfloor n/16\rfloor$, saving at least 14 units.
The bound needs no class proof as input. Certifying the conjecture still
requires evidence. An unrestricted proof could already use the shortcut.

The same file compares $16t+3$ and $1024t+227$. They reach $9t+2$ after
four and ten accelerated steps respectively, with no earlier visit to 1.
If either reaches 1, the second takes exactly six steps longer. Here the
unit is a trajectory step, distinct from work to prove convergence.

**Direction.** Which missing fact is worth seeking? Three methods have
entry prices $(1,20)$, $(20,1)$ and $(4,4)$. Committing to the third
costs at most three extra units over the best choice in hindsight.
Learning which exit occurs on an optimal route lets us pick the right
specialist. A fee of one cuts the worst extra cost to one. At four,
skipping the discovery wins. The ranking compares the supplied tests.
Using a result requires evidence that the observation is correct.

### Can a whole proof method fail?

For [Collatz descent](#collatz-descent), split the positive integers into
any finite number of classes. Choose a natural-number rank that, within
each class, never decreases as the numbers get larger beyond some cutoff.
Can we guarantee a strictly lower rank within a fixed number of accelerated
steps from every sufficiently large start?

`Hardness.Descent.blocked` proves that no such rank exists. For example,
127 climbs to 1457 in six accelerated steps. With three classes and a
two-step deadline, three successive rank drops would visit four increasing
numbers. Two must share a class, contradicting the rank condition if the
climb is above the cutoff. Starts one below powers of two give arbitrarily
long climbs above any cutoff. The impossibility concerns this method.
The conjecture remains open.

Run the examples through Lean and Nanoda with
`cargo test --locked --lib 'replay_' -- --test-threads=2` after `lake build`.
These are standalone Lean examples using the existing questions.

## Prove an entire family

```sh
problema family examples/split.json --symbolic --emit Splits.lean > report.json
problema family examples/split.json --symbolic --check report.json
problema family examples/split.json --check report.json > splits.jsonl
```

The first command proves the eight split questions for **every integer**
$n$, including negative values and values outside the sample grid. For each
question, the generated Lean function returns a witness or evidence of
emptiness, and a certified answer or a refuted promise. Each outcome is
proved correct against the reference statement. A successful family proof
can include both empty and inhabited instances.

The second command reconstructs the theorems and compares the report.
The third verifies the family first, then generates and independently checks
the requested concrete rows. The sample values affect only the grid. In
template wording, a string beginning with `$` denotes an integer parameter.
The printed parameter list gives the Lean argument order. Lean reads the
JSON and English texts of each concrete question, but not of the template, so
the symbolic proof reports `UNPROVED wording`.

To try an unseen value, append the following to `Splits.lean` and run
`lake env lean Splits.lean`. Question indices start at zero.

```lean
#eval (Family3.evaluate 17).answer.value  -- some (some 18)
#eval (Family5.evaluate 17).answer.value  -- some (8, 9)
```

The outer `none` means a refuted promise. For counts, `some none` means
infinite. An `all` response is a predicate. The theorem `Family3.covered`
identifies exactly when a witness and a successful answer exist together.

For `prove-le` the extra theorem `criterion` states the exact parameter
condition. For $x^2=n$ with upper bound 2, the proof has a witness exactly
when $n$ is 0, 1 or 4. Larger perfect squares refute the bound.
Nonsquares have no witnesses, even though their universal claims hold.

Symbolic mode accepts up to 64 questions and eight integer parameters.
Integer ranges, terms, table entries, costs and claims can depend on them.
Explicit domain lists and positive moduli must be fixed in symbolic mode.
The proof never enumerates the parameter grid. Evaluating a particular
finite product can still require enumerating that product. Concrete generation
keeps its existing work limits. Both symbolic and individual evidence must fit
the 64 KiB certificate limit.

## Generate a family

```sh
problema family examples/family.json > roots.jsonl
problema family examples/intervals.json > intervals.jsonl
```

A grid expands the Cartesian product of named integer parameters and questions.
Each line contains either a certified problem and solution, or a separately tagged
refutation of the requested promise. Exit 0 means every row has been checked.
No rows are written on a failed check. The first example produces 32 instances.

```json
{
  "parameters": {"n": [-1, 0, 2, 9]},
  "where": ["square", "$n"],
  "questions": [{"ask":"one"}, {"ask":"all"}, {"ask":"unique"}]
}
```

This smaller grid produces 12 instances. A concrete problem has one `where` and
one `ask`, as in `{"where":["square",9],"ask":"all"}`.

## Finite sets and relations

Which subsets of three labels have at most two members?

```json
{
  "sets": {
    "universes": {"V":["red","green","blue"]},
    "variables": [["A","V"]]
  },
  "where": ["atmost",["var","A"],2],
  "ask": "count"
}
```

The seven solutions include the empty set. Declare `["R","V","W"]` to
choose a binary relation from `V` to `W`. A witness lists the members of
each set and the ordered pairs of each relation. The order of members in
a witness is immaterial. Duplicate members are rejected.

```sh
problema family examples/sets.json --symbolic
problema family examples/set-design.json
problema family examples/relations.json
problema generate examples/path-colors.json > colors-proof.json
problema verify examples/path-colors.json colors-proof.json
```

[The path example](../examples/path-colors.json) assigns one color per vertex
by choosing a relation from 40 vertices to three colors. Consecutive rows
must be disjoint. The exact count is $3 \cdot 2^{39}=1,649,267,441,664$.

| Operation | Prefix expression |
|---|---|
| Variable or literal | `["var","A"]`, `["set","V","red","blue"]`, `["relation","V","W",["pair","red",1]]` |
| Empty or full table | `["empty","V"]`, `["full","V","W"]` |
| Pointwise operations | `union`, `intersection`, `difference` on two like shapes, `complement` on one |
| Membership | `["member",A,x]` or `["member",R,x,y]` |
| Comparisons | `eq`, `ne`, `subset`, `disjoint` on two like shapes |
| Cardinality | `["exactly",A,k]`, `["atleast",A,k]`, `["atmost",A,k]` on a set or relation |
| Cartesian product | `["product",A,B]` gives the pairs from two sets |
| Inverse and composition | `["inverse",R]` swaps axes. `["compose",R,S]` follows `R` then `S` |
| Projection and rows | `["project",R]` gives the first coordinates. Apply it to the inverse for second coordinates. `["row",R,x]` gives the neighbors of `x` |

In the table, `A`, `B`, `R` and `S` stand for nested expressions. Operations
match universes **by name**, even when two universes have the same size.
Combine tests with `and`, `or`, `not`, `implies`, `if`, `iff` or `xor`.
Integer guards and cardinality bounds can use family parameters.
Projection and composition are existential. Multiple witnesses for the
same pair contribute one member. Counting solutions counts assignments
to all declared variables, including any relation being projected.

All [eight questions](../examples/sets.json) are supported. Optimize with
`"cost":["size",["var","A"]]` or `"cost":["weights",2,["cells",1,-3]]`
for two declared variables. Here each member of the first costs two and
the two possible members of the second have individual weights. Weights can
be parameters. For `all`, the [decision diagram](#propositional-logic) uses
`[name,x]` or `[name,x,y]` as the variable. Decisions follow declaration
order, then universe order, with the right axis changing fastest.

A [design](../examples/set-design.json) can prepend a fresh set or relation
using `["define","B",["complement",["var","A"]]]`. Later definitions may
use earlier ones. Each original assignment extends uniquely. Drop the
new fields to recover it. The symbolic proof checks the inverse maps,
the question and any cost or claim.

The interface allows 32 fixed universes of up to 128 distinct integers,
Booleans or labels each, 32 variables and 128 membership bits in total.
Each universe has a single type and may be empty. Limits include depth 20,
4,096 cells per explicit table literal, 65,536 units of expression work,
8,192 circuit gates and the existing diagram and proof budgets. A design
may use up to 12 steps. The [mathematical proof](specification.md#finite-sets-and-relations)
allows arbitrary finite dimensions.

## Certified counting reformulations

`generate` tries a proved counting rule before building a decision diagram
for all eight question types. The rules cover exact subset
sizes, feasible word quotas, permutations, unrestricted partial matchings
and directed acyclic graphs. A conjunction with one independent factor per
declared variable, in declaration order, multiplies the counts. A bound on
one row may be removed when matching or acyclicity already implies it.
See the [examples and formulas](../examples/reformulation/README.md).

```sh
problema reformulate examples/balanced.json --runs 3 --baseline
problema synthesize examples/reformulation/product.json
```

The first command compares verified routes for a fixed count. The second
starts with arithmetic, constructs a problem and recovers the formula before
releasing a verified answer. Both keep the ordinary input, circuit and
verification limits. For example, choosing 64 of 128 members fits the bit
budget but exceeds the circuit budget.

For `all`, the answer is the image of the reduced predicate under the
certified inverse. For `min` and `max`, exact subsets and binary schedules
admit a price threshold for arbitrary signed cell weights. For `prove`,
the quota fixes the size of the set, the word or an individual word row.
Other costs and claims can use a certified table of reduced solutions when
both the square of the count and the number of original cells across those
solutions fit 4,096. The solver retains diagram search when a rule does
not apply. [Run all eight questions on one schedule](../examples/reformulation/README.md#one-schedule-eight-questions).

## Permutations and arrangements

How many ways can we arrange the letters of AAB?

```json
{
  "sets": {
    "universes": {"P":[0,1,2],"S":["A","B"]},
    "variables": [["word","P","S"]]
  },
  "where": ["arrange",["var","word"],2,1],
  "ask": "count"
}
```

The answer is **three**. AAB, ABA and BAA each count once. A witness for
ABA is `{"word":[[0,"A"],[1,"B"],[2,"A"]]}`.

- `["arrange",R,2,1]` assigns one symbol to each position. Supply one
  integer count per symbol in the declared order of the second universe.
  Counts may be family parameters. Zero permits an unused symbol.
  Negative counts and totals that differ from the number of positions
  give no solutions. A missing or extra count is an input error.
- `["permutation",R]` requires one of each symbol. This gives a bijection
  between the two axes. Unequal sizes give no solutions. The empty
  permutation is unique.
- Both operators accept relation expressions. Combine them with
  `member` for fixed positions, `disjoint` for forbidden pairs or
  `coloring` to separate adjacent symbols. Weights charge position–symbol
  pairs in row-major order. All eight question types are available.

```sh
problema family examples/arrangements.json --symbolic
problema family examples/permutations.json
problema family examples/arrangement-design.json
problema generate examples/balanced.json
```

The [permutation family](../examples/permutations.json) counts permutations
of three symbols with 0, 1, 2 and 3 fixed points. The respective counts
are 2, 3, 0 and 1. The [design](../examples/arrangement-design.json) adds
the inverse relation and the positions of A without changing multiplicity.

The [balanced example](../examples/balanced.json) has **1,832,624,140,942,590,534**
solutions, the number of ways to choose 32 positions out of 64. Use an
exact integer reader. The [proof](specification.md#permutations-and-arrangements)
allows any finite dimensions. The CLI uses one membership bit per
position–symbol pair and the existing [diagram limits](#propositional-logic).
The eight-symbol probe now gives **40,320** by choosing positions for
each symbol. Diagram search alone exceeds its application budget.

## Flows, cuts and matchings

A warehouse can send four loads per hour. The destination can receive
four. Can the routes between them carry all four?

```sh
problema generate examples/max-flow.json
problema generate examples/min-cut.json
problema family examples/flows.json --symbolic
problema family examples/cut-design.json
```

The [maximum flow](../examples/max-flow.json) delivers **three**. Send
two loads to A and one to B. A sends one to B and one to T. B sends both
loads to T. The [minimum cut](../examples/min-cut.json) puts S and A
on one side. Only SB, AB and AT lead out, each with capacity one.
Increasing capacity elsewhere cannot raise that ceiling. The
[cut bound](specification.md#flows-cuts-and-matchings) proves both
plans optimal when the flow and cut values agree.

| Arc | SA | SB | AB | AT | BT |
|---|---:|---:|---:|---:|---:|
| Capacity | 3 | 1 | 1 | 1 | 3 |
| Load | 2 | 1 | 1 | 1 | 2 |

Declare `A` as an expression such as
`["arcs","Link","V",["pair","S","H"],["pair","H","T"]]`.
Supply one directed pair per link in declaration order. Endpoints
belong to `V`. Parallel links keep separate names.

| Expression | Meaning |
|---|---|
| `["flow",F,A,s,t,q]` | Send exactly `q` units from `s` to `t`. Omit `q` to allow any nonnegative value. Terminals must differ. |
| `["cut",S,s,t]` | The vertex set `S` contains `s` and excludes `t`. |
| `["crossing",S,A]` | The set of links leaving `S`, excluding links entering it. |
| `["matching",R]` | A partial bipartite matching. Each row and column has at most one selected pair. Intersect the constraints with `["subset",R,eligible]` to limit assignments. |

For unit capacity use a set of links. For larger capacities use a
link-to-unit relation. Holding the first two units means a flow of
two. Selecting only the second is invalid. Restrict the allowed units
with `subset` to set each link's capacity. Conservation holds at
intermediate vertices. Circulations are permitted and distinct flows
count separately. To maximize throughput, charge +1 per unit leaving
the source, −1 per unit entering it and zero elsewhere.

The [typed solver](../Problema/Standard.lean) covers arbitrary finite
dimensions. The CLI uses the [set limits](#finite-sets-and-relations).
It certifies **13,327** partial matchings on six by six vertices and
**130,922** on seven by seven. A restriction on eligible pairs generally
requires the diagram solver.

## Graph paths, connectivity and trees

How many labeled trees are there on four vertices?

```json
{
  "sets": {
    "universes": {"V":[0,1,2,3]},
    "variables": [["g","V","V"]]
  },
  "where": ["tree",["var","g"]],
  "ask": "count"
}
```

The answer is **16**. Each edge occurs in both directions. Each tree
contributes one assignment, regardless of how its pairs are listed.

A graph `G` is any relation expression with the same vertex universe on
both axes. It may be a fixed graph, a variable or a derived relation.

| Expression | Meaning |
|---|---|
| `["paths",G]` | Relation of pairs joined by a **nonempty** directed walk. A diagonal pair means a cycle through that vertex. |
| `["member",["paths",G],x,y]` | There is a directed route from `x` to `y` using at least one edge. |
| `["connected",G]` | Every distinct ordered pair is reachable (strong connectivity). This holds for zero or one vertex. |
| `["acyclic",G]` | No directed cycle, including loops. |
| `["tree",G]` | Nonempty, symmetric, loop-free, connected, with exactly one fewer undirected edge than vertices. |
| `["path",R,G]` | `R` assigns a different vertex to each position, following edges of `G` in the declared position order. One position gives a path of length zero. With zero positions there are no paths. |

Use `["connected",["union",G,["inverse",G]]]` for weak connectivity.
For spanning paths, combine `["path",R,G]` with `["permutation",R]`.
A reachability pair occurs once even if many routes connect its endpoints.
Declare a position-to-vertex variable to count the distinct simple paths.

```sh
problema family examples/reachability.json --symbolic
problema family examples/simple-paths.json
problema family examples/graph-design.json
problema family examples/ordered-network.json
```

The [budget example](../examples/reachability.json) allows three forward
edges on vertices 0, 1 and 2. With budgets of 0, 1 and 2 edges there are
0, 1 and 4 graphs connecting 0 to 2. At budget 2 the route through 1
refutes the claim that the direct edge is necessary.

The [ordered network](../examples/ordered-network.json) has 28 possible
forward edges on eight vertices. Exactly **256,913,063** subgraphs
connect 0 to 7. The example takes the intersection with the allowed
edges before computing reachability, keeping backward edges out of
the closure calculation.

The [proof](specification.md#graph-paths-connectivity-and-trees) covers
arbitrary finite dimensions. Closure costs $n^3$ work units in the CLI
in addition to [relation and diagram budgets](#finite-sets-and-relations).
The solver certifies **543** acyclic directed graphs on four labeled
vertices and **29,281** on five. The proof counts each graph once even
when several vertex orders respect all its edges.

## Graph coloring

How many ways can we color a triangle with three labeled colors?

```json
{
  "sets": {
    "universes": {"V":[0,1,2],"C":["red","green","blue"]},
    "variables": [["color","V","C"]]
  },
  "where": ["coloring",["var","color"],
    ["relation","V","V",["pair",0,1],["pair",1,2],["pair",2,0]]],
  "ask": "count"
}
```

There are **six** colorings. A witness lists one vertex–color pair per
vertex. The [encoding proof](specification.md#graph-coloring) shows that
each coloring has exactly one such table. Permuting color names can give
a different coloring. Unused colors are allowed.

- `["function",R]` requires exactly one output per input of a binary relation.
  Applying the same test to its inverse as well requires a bijection.
- `["coloring",R,E]` additionally requires different outputs at the endpoints
  of every edge in `E`. Both axes of `E` must be the input universe of `R`.
  Either orientation suffices. A loop makes a proper coloring impossible.
- Both arguments can be relation expressions. Use `subset` with a table
  of allowed pairs for list coloring or `member` for precolored vertices.
  When the graph is a variable, counts include the chosen graph too.

```sh
problema family examples/coloring.json --symbolic
problema family examples/coloring.json
problema generate examples/chromatic.json
problema generate examples/cycle.json
```

The [family](../examples/coloring.json) limits how many vertices may be red
and asks all eight questions. The [five-cycle](../examples/chromatic.json)
minimizes the size of the image of the coloring. The optimum is three
colors out of four available. If the palette is too small to color the
graph, the minimum request is refuted.

The [30-cycle](../examples/cycle.json) has **1,073,741,820** proper colorings
using all three colors. Of the $2^{30}+2$ proper colorings, six alternate
between two colors. The [set limits](#finite-sets-and-relations) apply.
A coloring of $v$ vertices with $k$ colors uses $vk$ membership bits.
A fixed edge relation uses no decision bits and its literal table takes
$v^2$ cells.

## Propositional logic

For example, does a rule requiring $p \Rightarrow q$ imply $q$?

```json
{"booleans":["p","q"], "where":["implies",["var","p"],["var","q"]],
 "ask":"prove", "claim":["var","q"]}
```

The result is a checked counterexample with both bits false. Change the
question to `"ask":"count"` and remove `claim` to count the three models.
Use `iff` in a claim to prove equivalence.

```sh
problema generate examples/no-adjacent.json > count.json
problema verify examples/no-adjacent.json count.json
problema family examples/logic.json --symbolic
problema family examples/logic-design.json
problema family examples/encoded.json --symbolic
```

The [100-bit example](../examples/no-adjacent.json) has **927,372,692,193,078,999,176**
assignments with no adjacent true bits. Its reduced ordered decision diagram
has 198 reachable decision nodes. Keep the count as an exact integer.

- `booleans` lists the variables in public order. Use `true`, `false`,
  `["var","p"]`, `not`, `and`, `or`, `implies`, `if`, `iff` and `xor`.
  `eq` and `ne` are Boolean synonyms for `iff` and `xor`. Integer guards
  `lt`, `le`, `gt` and `ge` compare literals or family parameters.
- The [eight roles](../examples/logic.json) include `min` and `max` with
  `"cost":["weights",2,-4]`, the sum of the weights of true variables
  in declaration order. Negative weights and ties are allowed.
- `all` returns a `nodes` array and a `root` ID in diagram form.
  IDs 0 and 1 reject and accept. Entry $i$ (zero-based) defines ID $i+2$
  and lists a variable followed by the false and true child IDs. Children
  precede parents. Any skipped variable is free. For example, the diagram
  `{"nodes":[["q",0,1],["p",1,2]],"root":3}` represents $p \Rightarrow q$.

[Design steps](../examples/logic-design.json) can prepend a fresh variable
with `["define","t",["xor",["var","p"],["var","q"]]]`. Its value is
determined and its cost is zero. Each old solution extends exactly once.
A [finite seed](../examples/encoded.json) can start with `["encode"]` when
every axis is a list of two distinct values. Sorted names become bits,
false for the first choice and true for the second. Use Boolean connectives,
integer guards and `eq` or `ne` between a variable and one of its values.
For weighted costs add one conditional per sorted axis charging only the
second choice. The grid reports **generated Boolean assignments**.
Decode by discarding helper bits and selecting the corresponding values.
The symbolic report includes both statements and the proof of the mapping.

The JSON interface accepts 0–128 bits, expression depth up to 20, at most
2,048 gates and up to 12 design steps. Finite seeds retain their 12-axis
limit. Diagram construction allows 8,192 nodes, 8,192 conditional applications
and 8,192 counting states, including intermediates. Independent conjuncts
can use separate contiguous groups of bits internally. Witnesses and
weights retain public order. The `all` diagram uses declaration order,
so its size can still depend sharply on that order. A resource limit
leaves a question unresolved.
See the [proof and performance boundary](specification.md#propositional-logic).

## Solve integer systems without enumerating assignments

How many ways can two-item and three-item packs supply exactly $n$ items?
Which way uses the fewest packs? [The pack family](../examples/packs.json)
asks both questions and requests the complete solution set.

```sh
problema family examples/packs.json --symbolic --emit Packs.lean > packs-proof.json
problema family examples/packs.json --check packs-proof.json > packs.jsonl
```

For $n=1,000,000$ there are **166,667** solutions. Two two-item packs and
333,332 three-item packs attain the minimum of 333,334 packs. For $n=1$
the count is zero and minimization has no solution. One proof covers every
integer $n$, including negative values.

Use `integers` for named coordinates over all integers. Here is a single
problem for `problema generate` and `problema verify`.

```json
{
  "integers": ["x", "y"],
  "where": ["and",
    ["ge", ["var","x"], 0],
    ["ge", ["var","y"], 0],
    ["eq", ["add", ["mul",2,["var","x"]], ["mul",3,["var","y"]]], 1000000]
  ],
  "ask": "min",
  "cost": ["add", ["var","x"], ["var","y"]]
}
```

The general solver supports systems with **at most one free integer after
eliminating equalities**. Bounds can be absent, one-sided or enormous.
For `count`, three additional reductions cover a univariate quadratic
equation, an affine disjunction containing an unbounded interval, and
two independent lower bounds with an upper bound on the sum. For example,
$x,y≥0$ and $x+y≤10$ give $11·12/2=66$ pairs. A plain inequality
$x+y≤10$ lacks the two lower bounds required by that rule.

- Declare 1–12 distinct names. Write affine terms with `var`, `add`,
  `sub` and fixed integer multipliers. Parameters can supply offsets and bounds.
- Combine `eq`, `le`, `lt`, `ge`, `gt` with `and`. In an equality a
  remainder such as `["eq",["mod",["var","x"],5],2]` uses a fixed
  positive modulus. A remainder outside the canonical range is impossible.
- Ask for `one`, `unique`, `all`, `count`, `classify`, `min`, `max` or
  `prove`. Use an affine `cost` for optimization or a conjunction of affine
  comparisons in `claim`. An infinite set has count `"infinite"` and
  shape `"unbounded"`. A constant cost can have infinitely many optimizers.
- The concrete `all` answer represents every row exactly once as
  `origin + k * step`, coordinate by coordinate. The integer index runs
  from `lower` through `upper`. A null endpoint is open to infinity and
  reversed bounds give the empty set. Verification checks the generated
  coordinates and interval against the original problem.

The expression limits below apply. Internal elimination allows 24 coordinates
including remainder quotients and limits intermediate products to 512 bits.
Unsupported forms, exhausted proof budgets and failed replay give `unverified`.
This covers a fragment of Presburger arithmetic.

### Generate by reversing a reduction

[The design example](../examples/design.json) starts with $0≤x≤n$ and transforms
it into a system in three variables. The count stays $n+1$ for $n≥0$.
The original optimization objective changes coordinates with the constraints.

```sh
problema family examples/design.json --symbolic --emit Design.lean > design-proof.json
problema family examples/design.json --check design-proof.json > design.jsonl
```

Use up to 12 ordered `steps` in an integer template. Each term uses the other
current coordinates, constants and parameters.

| Step | Forward change |
|---|---|
| `["define","y",term]` | Introduce a new coordinate $y$ equal to the term. |
| `["shift","x",term]` | Add the term to $x$. |
| `["reflect","x",term]` | Replace $x$ by the term minus $x$. |

Before releasing any grid rows the CLI proves a bijection between the seed
and generated feasible sets, with matching question roles and pointwise
objective or claim. The symbolic report records both statements and the
`designed` theorem. Each generated problem can then be checked separately
without its seed or recipe.

## Finite domains

Give each variable a set of possible values. Combine constraints on those
variables and choose a question. For example, how many ways can we color a
triangle using three colors if adjacent vertices must differ?

```json
{
  "domains": {
    "a": ["red", "green", "blue"],
    "b": ["red", "green", "blue"],
    "c": ["red", "green", "blue"]
  },
  "where": ["distinct", ["var","a"], ["var","b"], ["var","c"]],
  "ask": "count"
}
```

The answer is **6**. Change `count` to `all` to enumerate the six assignments,
or to `unique` to get two distinct colorings that disprove uniqueness.

```sh
problema generate examples/colors.json > colors-proof.json
problema verify examples/colors.json colors-proof.json --emit Colors.lean
problema generate examples/dispatch.json
problema family examples/split.json > splits.jsonl
```

[Dispatch](../examples/dispatch.json) minimizes cost over a vehicle label, a rush
flag and an integer trip count. [Splits](../examples/split.json) uses the same
parameter in two domain bounds and a constraint. For $x+y=10$ it yields 11
ordered pairs of nonnegative integers. Minimizing the larger part gives $(5,5)$.

### Compose a constraint

Each named domain is an inclusive integer range such as `{"range":[-3,5]}`
or a list of distinct values of one type (integers, Booleans or labels).
An empty list denotes an empty integer domain. An inverted range is empty.
With zero variables there is exactly one possible assignment, `{}`.

Use JSON literals for constants and `["var","x"]` for a variable. Nest
expressions freely where types agree. The outer `where` expression must be
Boolean. Use `true` for an unconstrained product.

| Operator | Arguments and result |
|---|---|
| `eq`, `ne` | Compare two same-type values |
| `distinct` | Require two or more same-type values to differ pairwise |
| `lt`, `le`, `gt`, `ge` | Compare two integers |
| `and`, `or` | Combine two or more Booleans |
| `not`, `implies` | Negate one Boolean or express implication between two |
| `if` | Choose between two same-type values using a Boolean |
| `add`, `mul` | Sum or multiply two or more integers |
| `abs`, `sub`, `min`, `max` | Absolute value of one integer, or a binary integer operation |
| `mod` | Remainder of an integer modulo a positive integer literal |
| `table` | Require the values of a list of expressions to match an allowed row |

For example, `["table",[["var","day"],["var","shift"]],[[1,"am"],[2,"pm"]]]`
allows precisely the two listed combinations. Any finite relation can be
specified by its allowed rows, subject to the interface limits.

### Choose the question

`one` and `unique` return an assignment. A false promise yields a checked
refutation. `all` returns a list of assignments with set semantics. `count`
returns the exact cardinality. `classify` distinguishes `empty`, `singleton`
and `boundedMany`. For `min` or `max`, add an integer `cost` expression.
Any tied optimum is valid. For `prove`, add a Boolean `claim` to prove on
every feasible assignment. One failing assignment refutes it. A universal
claim over no feasible assignments is true.

Explicit search accepts up to 12 variables and 4,096 candidate assignments,
counting empty axes as size one for the work limit. A single inclusive
integer range with `"where": true` and `"ask": "count"` can exceed that
limit. Its certificate proves the length directly from the endpoints.
Each explicit domain and each table has at most 64 entries. Tables have 1–12
columns. Each expression has at most 127 nodes and depth 12. Labels contain
1–32 printable ASCII characters. Variable names are identifiers up to 32
characters. In templates `$name` denotes an integer parameter. Listings above
256 rows are checked in blocks using one equality for the entire result.
Use `count` when a listing would exceed the 64 KiB certificate limit.
Resource limits and checker timeouts leave a case unverified.

## Exact rational values

```sh
problema family examples/fractions.json
problema family examples/fractions.json --symbolic
```

[The example](../examples/fractions.json) takes the distinct defined values of
$1/n$, $2/(2n)$ and $n/n$. For $n=-2$, the three expressions reduce to
$-1/2$, $-1/2$ and $1$. The complete answer is `[[-1,2],[1,1]]`. The count
is two and the minimum is $-1/2$. For $n=1$ the only solution is 1.
For $n=0$ all three expressions are undefined and the solution set is empty.
The symbolic command proves all eight decisions for every integer $n$.

```json
{
  "where": ["values", ["add", ["div",1,3], ["div",1,6]], ["div",-3,-6]],
  "ask": "unique"
}
```

Both expressions give the same answer `[1,2]`. Write inputs as integer
literals or expressions. A pair `[numerator,denominator]` in a certificate
must be in lowest terms with a positive denominator. Zero is `[0,1]`.

| Input | Meaning |
|---|---|
| `["values", …]` | Distinct defined results of the listed expressions |
| `["div",a,b]` | Exact quotient. Division by zero gives no value |
| `["add",a,b]`, `["sub",a,b]`, `["mul",a,b]` | Sum, difference, product |
| `["neg",a]`, `["abs",a]` | Negation, absolute value |
| `["min",a,b]`, `["max",a,b]` | Lesser or greater value |
| `["when",["lt",a,b],v]` | Include $v$ only when $a<b$. Also supports `le`, `gt`, `ge`, `eq`, `ne` |

An undefined operand makes its enclosing operation undefined. Other entries
in `values` survive. The questions are `one`, `unique`, `all`, `count`, `min`,
`max`, `classify` and `prove-le`. The last asks whether every solution is
at most the value of the `bound` expression. If that expression is
undefined, any solution refutes the claim. An empty set satisfies every
upper bound vacuously. Use `--require-coverage` to require a witness.

This family evaluates expressions over integer parameters. It does not
search for unknown rational roots. The CLI allows 64 candidate expressions
with 127 nodes in total, including literals, and depth 12. The bound has
its own 127-node budget. Integer inputs retain the ±10³⁰ limit. Results
can be much larger, subject to the certificate size and replay limits.

## Ratios, proportions and rates

A delivery service moves 180 units at a rate of 135 units every two hours.
How many hours does the delivery take?

```json
{
  "where": ["ratios", ["eq", ["div",180,["var","x"]], ["div",135,2]]],
  "ask": "unique"
}
```

The equation is $180/x=135/2$. The unique answer `[8,3]` means exactly
2 hours and 40 minutes. Zero cannot be a duration in this equation because
it would make the left side undefined. The mathematical domain includes
all rationals, including negative values. Physical units and sign
restrictions remain the modeler's responsibility.

```sh
problema family examples/ratios.json
problema family examples/ratios.json --symbolic
```

[The example](../examples/ratios.json) asks all eight questions about
$x/n=2$ or $x/n=n$. For $n=0$, neither equation is defined. For $n=2$,
both give the same answer 4. For $n=3$, the answers are 6 and 9.
The symbolic command proves the decisions for every integer $n$.

Use `["ratios",formula]`. A formula is an equation
`["eq",["div",numerator,denominator],rate]`, or a binary `and` or `or`
of formulas. Place the unknown on the left of the equality. The numerator
and denominator may each be a known value or one of these forms.

| Quantity | Expression |
|---|---|
| $x$ | `["var","x"]` |
| $ax$ | `["mul",a,["var","x"]]` |
| $x+b$ | `["add",["var","x"],b]` |
| $ax+b$ | `["add",["mul",a,["var","x"]],b]` |

Use [exact rational expressions](#exact-rational-values) for the coefficients,
known values, rate and `prove-le` bound. An equation fails wherever a value
is undefined. Another branch may still succeed. The eight questions use
the same names and bounds as for rational values.

For `all`, a finite answer lists reduced pairs. The equation $x/x=1$
returns `["rationals-except",[0,1]]`. This means every rational except
zero. An empty exclusion list means the entire rational line. Such answers
have infinite count and neither extremum exists.

### Several unknowns

Use `["ratios",formula,["observe",q]]` to ask about an affine quantity $q$
over every solution in several unknowns. Every variable other than `x` is a
rational unknown, and `x` names the observed value. Numerators, denominators
and $q$ may be any affine expression: sums and differences of unknowns and
known values, and products or quotients with a known side. The eight
questions concern the distinct values of $q$ over all solutions, and `all`
returns a finite list or `rationals-except`. The request

```json
{"where":["ratios",["eq",["div",["var","a"],["sub",["var","a"],["var","b"]]],3],
  ["observe",["add",["var","b"],1]]],"ask":"all"}
```

answers `["rationals-except",[1,1]]`, because $a=3b/2$ and the denominator
$a-b=b/2$ must not vanish.

The CLI accepts up to six unknowns, named by short lowercase words other
than `x`, 64 alternatives after distributing conjunctions, 127 formula nodes
with depth 12 and 1,024 expression nodes in all. The bound has a separate
budget. Comparisons between two ratios that both contain an unknown, such
as $x/3=12/x$, products of unknowns and inequalities are outside this family.

## Finite probability events

Two fair coins are tossed. Given at least one head, what is the probability
that the first coin shows heads? Are the two events still independent?

Number the outcomes HH, HT, TH and TT from 0 to 3. Condition on outcomes
0, 1 and 2. Two of them have a head on the first coin.

```json
{
  "where": ["probabilities", ["weights",1,1,1,1],
    ["chance", ["event",0,1], ["event",0,1,2]]],
  "ask": "unique"
}
```

The certified answer is `[2,3]`. Replace the `chance` query with
`["independent",["event",0,1],["event",0,2],["event",0,1,2]]`.
The answer becomes `[0,1]`, meaning false. The joint probability is
$1/3$ while the product of the two conditional probabilities is $4/9$.
Omitting the final conditioning event gives `[1,1]`, meaning true.
[The composition example](../examples/Compositions.lean) checks all three results.

| Expression | Meaning |
|---|---|
| `["probabilities",["weights",w,…],q,…]` | Distinct defined rational results of the queries |
| `["event",0,2]`, `["event"]`, `["full"]` | Selected outcome indices, no outcomes, all outcomes |
| `["union",a,b]`, `["intersection",a,b]` | Either event, both events |
| `["difference",a,b]`, `["complement",a]` | In $a$ only, outside $a$ |
| `["chance",a]`, `["chance",a,g]` | Probability of $a$, optionally given $g$ |
| `["independent",a,b]`, `["independent",a,b,g]` | Independence indicator for $a$ and $b$, optionally given $g$ |

Weights and the upper bound are [exact rational expressions](#exact-rational-values).
Weights need not sum to one. Each position represents a separate outcome,
even for equal weights. Repeating an index within an event has no effect.
A negative or undefined weight invalidates the space and leaves no results.
A query with zero conditioning mass contributes no result. This includes
unconditional queries when the total weight is zero. A zero probability
or false indicator is a defined result. Use `--require-coverage` to rule
out a vacuous upper bound.

All eight rational questions apply to the set of values. Equal results
count once, including a probability and an indicator with the same value.
Use a single query with `unique` to retain its identity.

```sh
problema family examples/events.json
problema family examples/events.json --symbolic
```

[This family](../examples/events.json) uses weights $1,n,n^2$ and conditions
on the last two outcomes. At $n=0$ neither conditional probability exists.
At $n=1$ both are $1/2$. At $n=3$ the values are $1/4$ and $3/4$, so
the second value refutes the proposed upper bound of $1/2$.

The CLI accepts up to 64 outcomes, 64 queries and 64 indices per event
literal. Indices must be fixed, zero-based and in range for symbolic
verification. Weight terms, queries and event expressions share a budget
of 127 nodes with depth 12 per weight or event. The bound has its own
budget. The typed proof allows arbitrary finite lists. Continuous spaces
and inference from observations are outside this family.

## Population moments

A machine produces either 0 or 4 units in a cycle, with relative weights
1 and 3. The expected output is 3. The population variance is
$(1/4)(0-3)^2+(3/4)(4-3)^2=3$. For a second machine producing 4 and 0
on the same two outcomes, the covariance is $-3$. Their combined output
is exactly 4 on either outcome.

```json
{
  "where": ["moments", ["weights",1,3],
    ["covariance", ["values",0,4], ["values",4,0]]],
  "ask": "unique"
}
```

The answer is `[-3,1]`. Columns share the outcome order. Swapping the
second column's entries changes the answer to `[3,1]`.

| Expression | Result |
|---|---|
| `["moments",["weights",w,…],q,…]` | Distinct defined rational results of the listed queries |
| `["values",x,…]` | One measurement per outcome, retaining order and repeats |
| `["expectation",x]` | Weighted mean of column $X$ |
| `["variance",x]` | Mean squared deviation of $X$ from its weighted mean |
| `["covariance",x,y]` | Mean product of the deviations of $X$ and $Y$ from their respective means |

Use [exact rational expressions](#exact-rational-values) for weights,
measurements and bounds. The weights must be defined and nonnegative
with a positive total. Otherwise the result set is empty. A missing
measurement at a positive weight makes only the queries using that
column undefined. A zero weight removes the outcome from every
calculation. This also lets you condition on a subset of outcomes.

All eight rational questions apply. Equal results count once. To ask for
the mean and variance separately even when they coincide, use one query
per problem. Use `--require-coverage` when you need a defined value.

```sh
problema family examples/moments.json
problema family examples/moments.json --symbolic
```

[The example](../examples/moments.json) uses two equiprobable outcomes and
compares $X=(0,2/n)$ with $Y=(0,2)$. For $n\ne 0$, the mean of $X$ and
its covariance with $Y$ both equal $1/n$. The variance is $1/n^2$.
At $n=0$ all three queries are undefined. At $n=-1$ the variance of 1
refutes the bound of $-1$.

The typed proof accepts arbitrarily many finite outcomes. The CLI
accepts up to 64 outcomes and 64 queries, with 127 expression nodes per
column, 256 across all columns including weights, and depth 12 per term.
The bound has its own budget. This family covers exact population moments
on finite weighted spaces. Sample corrections, inference and integration
over continuous distributions remain outside this scope.

## Weighted linear regression

A calibration run gives inputs 0, 1 and 2 with readings 0, 0 and 3.
The middle measurement was taken twice. What is its residual under the
best affine fit?

```json
{
  "where": ["regression", ["weights",1,2,1],
    ["values",0,1,2], ["values",0,0,3],
    ["residual",1,0]],
  "ask": "unique"
}
```

The minimizing line is $y=-3/4+(3/2)x$. At input 1 it predicts $3/4$.
The observed value minus that prediction gives the answer `[-3,4]`.
The weighted sum of squared residuals is $9/4$, the mean squared error
is $9/16$ and $R^2=2/3$.

Use `["regression",weights,predictors,responses,query,…]`. Match each
entry by position across the three columns. The inputs, weights and
query arguments can be [exact rational expressions](#exact-rational-values).

| Query | Result |
|---|---|
| `["slope"]`, `["intercept"]` | Coefficients $b$ and $a$ of $a+bx$ |
| `["predict",t]` | Predicted response at $t$ |
| `["residual",t,y]` | Signed difference $y-(a+bt)$ |
| `["mse"]` | Weighted mean of the squared residuals |
| `["rss"]` | Weighted sum of the squared residuals |
| `["rsquared"]` | One minus the ratio of MSE to weighted response variance, undefined for a constant response |

A result is available **only when all minimizing lines agree on it**.
If every positive-weight input equals 2 and the weighted mean response
is 4, every minimizing line passes through $(2,4)$. The prediction at 2
is 4. The slope, intercept and prediction at 3 remain undetermined.
If the common input is zero, the intercept is the mean response.

All eight questions apply to the distinct defined results. Ask `unique`
with a single query to keep its identity. An undefined query argument
removes just that query. Weights must be defined, nonnegative and total
more than zero. Both measurements must be defined at every positive weight.
Otherwise the whole fit has no results. A zero-weight row has no influence.

```sh
problema family examples/regression.json
problema family examples/regression.json --symbolic
```

[The example](../examples/regression.json) fits $(1,2)$ and $(1+n,4)$
and asks for the distinct coefficients. At $n=0$ neither coefficient
is identifiable. At $n=2$ both equal 1. At $n=1$ the slope is 2 and the
intercept is zero, so the slope refutes the upper bound of 1.

The typed proof accepts arbitrary finite columns. The CLI supports up
to 64 observations and 64 queries, with 127 expression nodes per column
or argument, 256 in total and depth 12 per term. The bound has its own
budget.

### Several predictors

Use `["predictors",column,…]` in place of the predictor column to fit an
intercept and one coefficient per listed predictor. The queries are
`["intercept"]`, `["coefficient",j]` for the $j$-th listed predictor,
`["predict",t₁,…,t_k]`, `["residual",t₁,…,t_k,y]`, `["mse"]`, `["rss"]` and
`["rsquared"]`. A result counts only when every minimizing fit agrees on it.
If the second predictor doubles the first, the intercept, the fitted values
and $b_1+2b_2$ are fixed, so the prediction at $(1,2)$ exists but neither
coefficient does. The CLI accepts up to 8 predictors, 64 observations, 64
queries and 1,024 expression nodes. Fits without an intercept, other criteria
such as least absolute deviations, nonlinear models and statistical inference
remain outside this scope.

## Estimators and sampling distributions

How often does the sample mean exactly equal the true proportion? For 32
independent fair binary observations, save this as `mean.json` and run
`problema generate mean.json --require-coverage`.

```json
{
  "where": ["estimation",
    ["average",32,["sample",["weights",1,1],["values",0,1]]],
    ["mass",["div",1,2]]
  ],
  "ask": "unique"
}
```

The answer is $300540195/2147483648$ (about 14%). Exactly 16 of the 32
observations must be ones. There are 601,080,390 such samples out of
4,294,967,296 ordered samples. The solver accumulates the weights of equal
sums after each draw and ends with just 33 possible means. A proof connects
that calculation to the complete ordered sample space.

Use `["estimation",design,query,…]`. The eight question types from
[exact rational values](#exact-rational-values) apply to the distinct
defined results. For a single probability or error use `unique`. Use
`count` with `support` alone to count different estimates, regardless
of how many samples produce each one.

| Design | Result |
| --- | --- |
| `["sample",["weights",…],["values",…]]` | One rational estimate per weighted outcome |
| `["point",x]` | A constant estimate |
| `[op,left,right]` | Combine independent draws using `add`, `sub`, `mul`, `min` or `max` |
| `[op,k,design]` | Reduce $k$ independent copies using `sum`, `average`, `product`, `minimum` or `maximum` |

For paired observations, tabulate the resulting estimate on the joint
outcomes in one sample. Using the same design twice draws independently.
Each weight must be defined and nonnegative, with a positive total.
Only positive weights require a defined estimate. Invalid samples and
zero draws yield no results. Undefined query arguments omit that query.

| Query | Result for estimate $T$ |
| --- | --- |
| `["support"]` | Reachable estimates in increasing order |
| `["mass",x]`, `["cdf",x]` | $P(T=x)$ and $P(T\le x)$ |
| `["expectation"]`, `["variance"]` | Mean and population variance |
| `["bias",t]` | $E[T]-t$ |
| `["mse",t]`, `["mae",t]` | $E[(T-t)^2]$ and $E[\lvert T-t\rvert]$ |

[The example](../examples/estimation.json) covers all eight questions for
a two-draw mean with weights $1,n$. Run it on the grid or prove the family
for every integer $n$.

```sh
problema family examples/estimation.json
problema family examples/estimation.json --symbolic
```

The CLI accepts fixed draw counts from 0 through 64, at most 64 outcomes
per sample and 64 queries. Design depth and rational term depth each have
a limit of 12. Each column or query argument allows 127 term nodes, with
256 nodes shared across designs and terms. Concrete evaluation allows
64 distinct estimates per stage and 4,096 operations across the design.
Each pair in a join costs one operation. Repeated minima and maxima use
exact cumulative weights and charge one operation per distinct outcome for
two or more draws. Exact arithmetic and proof verification remain bounded.
The [typed interface](../Problema/Estimation.lean) also accepts arbitrary total
rational transformations and binary functions.

## Finite hypothesis tests and confidence intervals

Which success probabilities survive a lower-tail test after one success
in two independent trials? Save this as `test.json` and run
`problema generate test.json --require-coverage`.

```json
{
  "where": ["inference", ["lower"], ["div",1,2],
    ["models",
      ["law", ["div",1,2], ["sum",2,["sample",["weights",1,1],["values",0,1]]]],
      ["law", ["div",3,4], ["sum",2,["sample",["weights",1,3],["values",0,1]]]]
    ],
    ["confidence",1]
  ],
  "ask": "all"
}
```

The two probabilities of at most one success are $3/4$ and $7/16$.
At level $1/2$ only the label $1/2$ survives. [The example](../examples/inference.json)
varies the count from zero to two, yielding an empty set, a singleton
and then both labels. Run all eight questions on this grid or prove
them for every integer observation.

```sh
problema family examples/inference.json
problema family examples/inference.json --symbolic
```

Use `["inference",tail,level,["models",law,…],query,…]`. Each
`["law",label,design]` gives the distribution of the same statistic
under one hypothesis. Use a weighted `sample` or the `sum` or `average`
of independent copies of a binary sample. Model indices start at zero.
Choose `["upper"]` for large observations, `["lower"]` for small ones
or `["twosided"]` for large absolute distances from the tested label.

| Query | Result |
| --- | --- |
| `["pvalue",i,z]` | Probability under model $i$ of an observation at least as extreme as $z$, including ties |
| `["reject",i,z]` | 1 if the p-value is at most the level, 0 otherwise |
| `["size",i]` | Probability of rejecting $i$ when $i$ is true |
| `["power",i,j]`, `["beta",i,j]` | Probabilities of rejecting and retaining $i$ when $j$ is true |
| `["confidence",z]` | Labels with at least one retained model |
| `["interval",z]` | Smallest and largest retained labels, empty if none survive |

All eight questions apply to distinct defined results. Ask one query at
a time to preserve its identity. Interval endpoints can span gaps in
the accepted set. Coverage of at least $1-\alpha$ assumes a listed model
is true and the score and level were fixed before observing the statistic.

An undefined label, invalid sample or level outside $[0,1]$ leaves no
results. The level and all weights must be defined. Weights must be
nonnegative with positive total and values defined at positive weights.
An undefined observation omits only its query.

The CLI allows 16 models, 16 queries and 64 candidate results. Use up to
64 rows for a single sample or two rows for 1 to 32 repeated draws.
Indices and draw counts are fixed integers. Other arguments are rational
terms of depth at most 12 with 127 nodes per column or argument and
256 overall. The client budgets 4,096 draw combinations and tail
comparisons together. Concrete sampling arithmetic and total model
weights have an 8,192-bit limit. The [typed interface](../Problema/Inference.lean)
accepts arbitrary finite estimation designs and total rational scores.

## Finite sums

The first $10^{30}$ odd numbers sum to $10^{60}$. This request checks
the result by converting a polynomial to the binomial basis.

```json
{
  "where": ["summation",
    ["sum",1000000000000000000000000000000,["powers",1,2,["values",0,1]]]
  ],
  "ask": "unique"
}
```

Use `["summation",["sum",m,s],…]` for sums of $s_i$ from $i=0$ through
$m-1$. All eight [rational questions](#exact-rational-values) apply to the
distinct defined sums. Every scalar must be defined, even for zero terms.
A defined empty sum is zero.

| Summand | Term at index $i$ |
|---|---|
| `["powers",a,h,["values",c0,c1,…]]` | $P(a+hi)$ with $P(x)=c_0+c_1x+\cdots$ |
| `["geometric",q,a,h,["values",c0,c1,…]]` | $q^i P(a+hi)$ with $0^0=1$ |
| `["delta",s]` | $s_{i+1}-s_i$ |
| `["add",s,t]`, `["sub",s,t]` | $s_i+t_i$ and $s_i-t_i$ |

An empty coefficient list represents zero. Starts, steps, ratios and
coefficients take exact rational expressions. [The example](../examples/summation.json)
compares the sum of $k/n$ with the sum of $(k/n)^3$ for $1\le k\le8$.
At $n=0$ neither is defined. At $n=6$ both equal 6. At $n=1$ the sums
are 36 and 1,296.

```sh
problema family examples/summation.json
problema family examples/summation.json --symbolic
```

The CLI accepts up to 32 sums, degree through 12, summand depth 8, scalar depth
12 and 127 summand and scalar nodes in total. Lengths are fixed integers
from zero through $10^{30}$. A summand containing `geometric` limits the
length to 64 and its product with each ratio's expression size to 192.
Reduced results, including intermediate summands, allow 8,192 bits per
numerator and denominator. Infinite series remain outside this fragment.

## Coordinate geometry

How far is $(2,4)$ from the line $x+2y=1$? Ask for the squared
distance to its nearest point.

```json
{
  "where": ["coordinate",
    ["distancesquared",["xy",2,4],["foot",["xy",2,4],["line",1,2,1]]]
  ],
  "ask": "unique"
}
```

The foot is $(1/5,2/5)$. The squared distance is $81/5$.

Use `["coordinate",query,…]`. All eight [rational questions](#exact-rational-values)
apply to the distinct defined scalar results. Write each input point $A,B$
as `["xy",x,y]` with rational expressions for its coordinates.

| Affine locus $L$ | Condition on a point $P=(x,y)$ |
| --- | --- |
| `["line",a,b,c]` | $ax+by=c$ |
| `["through",A,B]` | $A,B,P$ are collinear |
| `["bisector",A,B]` | $P$ is equidistant from $A$ and $B$ |
| `["radical",A,r,B,s]` | $d(P,A)^2-r=d(P,B)^2-s$ |

A point $P$ or $Q$ in a query can be an input point, `["midpoint",A,B]`,
`["intersection",L,M]` for two affine loci, or `["foot",A,L]` for the
nearest point to $A$ on $L$. Parallel or coincident lines have no unique
intersection. Identical endpoints in `through` or `bisector` give the
whole plane, where the nearest point to $A$ is $A$. Empty loci have no
nearest point. Undefined inputs or constructions omit only affected queries.

| Query | Result |
| --- | --- |
| `["abscissa",P]`, `["ordinate",P]` | The $x$ or $y$ coordinate |
| `["distancesquared",P,Q]` | Squared Euclidean distance |
| `["incident",P,L]` | 1 if $P$ lies on $L$, otherwise 0 |
| `["oncircle",P,Q,r]` | 1 if $d(P,Q)^2=r$, otherwise 0 |

All scalars accept [rational terms](#exact-rational-values). Circle arguments
use squared radii. A negative value makes `oncircle` false. The radical
equation accepts any rational offsets. Circle intersections are outside
this fragment.

[The example](../examples/coordinate.json) reads the coordinates where
$x=1$ meets $x+ny=3$. The result sets for $n=0,2,1$ are respectively
empty, $\{1\}$ and $\{1,2\}$.

```sh
problema family examples/coordinate.json
problema family examples/coordinate.json --symbolic
```

The CLI accepts 64 queries, 256 scalar term nodes in total and 127 nodes
at depth at most 12 per term. Reduced results allow up to 8,192 bits each
for numerator and denominator. Verification can still exhaust its budget.

## Rational matrices

The [matrix example](../examples/matrices.json) asks for the distinct components
of the solution of $x+y=2$ and $ny=2$. Run
`problema family examples/matrices.json --symbolic` to certify all eight
questions for every integer $n$. At $n=4$ the concrete request is

```json
{
  "where": ["matrices",
    ["entries",["mul",
      ["inverse",["matrix",["row",1,1],["row",0,4]]],
      ["matrix",["row",2],["row",2]]
    ]]
  ],
  "ask": "all"
}
```

The components are $3/2$ and $1/2$. At $n=2$ both components are 1, so
the count is one. At $n=0$ the inverse is undefined and the count is zero.

Use `["matrices",query,…]`. All eight [rational questions](#exact-rational-values)
apply to distinct defined results. Use `["entry",A,i,j]` for one entry
with zero-based row and column, `["entries",A]` for all entries in row
order, `["trace",A]` for the diagonal sum or `["determinant",A]` for the
determinant. The last two require a square matrix.

| Expression | Result |
| --- | --- |
| `["matrix",["row",a,…],…]` | Equal-length rows of rational terms |
| `["identity",k]` | Identity of order $k$ |
| `["add",A,B]`, `["sub",A,B]` | Entrywise sum or difference of equal shapes |
| `["scale",c,A]`, `["transpose",A]` | Scalar multiple or transpose |
| `["mul",A,B]` | Matrix product with matching inner dimensions |
| `["power",A,e]` | Square matrix raised to $e$, including the identity at zero |
| `["inverse",A]` | Two-sided inverse of a nonsingular square matrix |

An undefined scalar or singular inverse invalidates the expression that
uses it, even at exponent zero. Independent queries still contribute.
Use fixed integer indices, dimensions from 1 to 8 and exponents from 0 to 64.

The CLI allows 64 scalar results before deduplication and 256 matrix and
rational nodes combined. Matrix depth is at most 10. Each rational term
allows depth 12 and 127 nodes. Products cost $mnk$ for shapes $m×n$ and
$n×k$, inverses cost $n^4$, determinants $n^2 2^n/8$ and powers $en^3$, with
4,096 units per request, so one inverse or two determinants of order 8 fill
a request. A separate growth limit of 64 starts at one for literals and
zero for identities. Binary operations add the two sizes, scaling adds
one, transpose preserves size, powers multiply by the exponent and
inverses multiply by the order. Concrete rational arithmetic allows
8,192 bits per reduced numerator or denominator.

The Nietslov declaration writes each matrix in the entries of the question,
as integer numerators over one denominator. It names minors, products and
powers as definitions and divides an inverse by a defined determinant, so
Nietslov decides singularity itself. The pinned Nietslov finds determinants
through order 8, single inverse entries through order 7 and inverse traces
through order 6. Larger declarations return unknown.

## Multivariate polynomial identities

Use `["polynomial",d,P,query,…]` for a polynomial in $d$ variables
over the rationals. A monomial lists one exponent per variable.
For example, the following checks $(X+Y)(X-Y)=X^2-Y^2$ at every
rational point. The answer is `[1,1]`, the rational number one.

```json
{
  "where": ["polynomial",2,
    ["mul",["add",["monomial",1,0],["monomial",0,1]],
           ["sub",["monomial",1,0],["monomial",0,1]]],
    ["identity",["sub",["monomial",2,0],["monomial",0,2]]]
  ],
  "ask": "unique"
}
```

Combine `["monomial",e₁,…,e_d]` and [rational terms](#exact-rational-values)
with binary `add`, `sub`, `mul`, unary `neg` and `["pow",P,k]`.
Division is available inside scalar terms. Every defined expression
raised to power zero gives one. An undefined scalar invalidates its
expression, including under multiplication by zero or a zeroth power.

| Query | Result |
| --- | --- |
| `["identity",Q]` | 1 if $P=Q$ everywhere, 0 otherwise |
| `["coefficient",e₁,…,e_d]` | Coefficient of that monomial, zero if absent |
| `["coefficients"]` | Distinct nonzero coefficients in increasing order |
| `["evaluate",x₁,…,x_d]` | Value at the given rational point |

All eight rational questions apply to the distinct defined results.
An undefined $P$ yields no results. An undefined query argument omits
only that query. The [example](../examples/polynomial.json) tests
$(X/n+nY)^2$ for $n=0,1,2$ and supports `--symbolic`.

The CLI accepts fixed dimensions 0–8 and fixed nonnegative exponents.
Powers, total degree, potential monomials per stage, queries and potential
results each have a limit of 64. Validation allows 4,096 monomial products,
polynomial depth 10 and 256 expression and scalar nodes. Rational terms
allow depth 12 and 127 nodes each. The 8,192-bit estimate counts repeated
factors before cancellation. Verification can still exhaust its budget.

## Polynomial identities over rings

`ringpoly` expands and compares polynomials over exact commutative rings:
the integers, the integers modulo $n$, the fields of
[`fieldsolve`](#linear-systems-over-finite-and-number-fields), and towers
of these extended by roots of any monic polynomial. The
[example](../examples/ringpoly.json) checks $(x+a)^3$ against $x^3+a^3$
over $\mathbb{Z}/6$. The two differ as polynomials when $a=1$, yet agree at
every point:

```json
{
  "where": ["ringpoly",["residues",6],["part",0],1,
    ["pow",["add",["monomial",1],1],3],
    ["identity",["add",["pow",["monomial",1],3],1]],
    ["functional",["add",["pow",["monomial",1],3],1]]],
  "ask": "all"
}
```

The answer is $\{0,1\}$. Use `["ringpoly",R,["part",j],d,P,query,…]`. The
ring $R$ is `["integers"]`, `["residues",n]` for $2 ≤ n ≤ 10^{18}$, a field of
`fieldsolve`, or `["extend",B,c₀,…,c_{k−1}]`. The last adjoins a root of
$r^k+c_{k−1}r^{k−1}+⋯+c_0$ to any ring $B$, with no irreducibility required,
so $\mathbb{Z}[i]$, the dual numbers and $\mathbb{Z}\times\mathbb{Z}$ are
available. `["root"]` names the last adjoined root and `["root",k]` the root
adjoined $k$ steps before it. Polynomials combine monomials and scalars as in
[polynomial identities](#multivariate-polynomial-identities). Division is
defined only in fields.

Each element is written by its coordinates in $1,r,…$, each coordinate in
those of the ring it extends, and `["part",j]` reports coordinate $j$ of the
flattened list.

| Query | Result |
| --- | --- |
| `["identity",Q]` | 1 if every coefficient of $P$ and $Q$ agrees, 0 otherwise |
| `["functional",Q]` | 1 if $P$ and $Q$ agree at every point of a finite ring, 0 otherwise |
| `["coefficient",e₁,…,e_d]` | The reported coordinate of that coefficient |
| `["coefficients"]` | The reported coordinate of every nonzero coefficient |
| `["evaluate",x₁,…,x_d]` | The reported coordinate of the value at that point |

The CLI accepts dimensions 0–8, three nested extensions of degree up to 8
with coefficients up to $10^6$ and 16 coordinates in all, 64 monomials, total degree 64, 64 queries and
coefficients of 4,096 bits. Products are limited to 65,536 units of
ring multiplications and key comparisons, and a functional identity to
4,096 points and 32,768 units, so the slowest certificate takes about
12 s of CPU. Rational functions, power series and localizations such
as $\mathbb{Z}[1/2]$ are not available.

## Design a history

Use `problema history` or `problema::history::certify` to prescribe a
behavior and get its parameter set. Both modes require the original
request for replay. A failed replay releases no answer or proof file.

```sh
problema history examples/history/tower.json > report.json
problema history examples/history/tower.json --check report.json --emit HistoryProof.lean
problema history examples/history/mixed.json
problema history examples/history/complete.json
problema history examples/history/transfer.json
```

The [tower design](../examples/history/tower.json) asks for twelve alternating
steps after a long rise and three halvings.

```json
{"stages":[["tower",2048,6561],["collatz","OEOEOEOEOEOE"]]}
```

Every natural parameter $x$ works exactly when $x=609\pmod{4096}$.
Stages run from left to right, passing a natural value to the next stage.

| Stage | Effect on $x$ |
| --- | --- |
| `["affine",a,b]` | Return $ax+b$ with odd $a$. |
| `["bits","01"]` | Read a zero then a one, removing each low bit. |
| `["collatz","OE"]` | Require an odd step $(3x+1)/2$ then an even step $x/2$. |
| `["tower",m,q]` | Set $k=2(m+qx)$ with odd $q$. Start at $2^k-1$ and return the value after $k+3$ accelerated steps. |
| `["repeat",n,stages]` | Run this nonempty block $n>0$ times. Blocks can nest. |

Every observed bit or parity contributes one to `observations`. The
answer gives the sole `residue` modulo `period` for all matching inputs.
The [mixed example](../examples/history/mixed.json) composes all five
operations. Its certificate also covers every finite repetition count.

### Complete a trajectory

Supply a chronological `word` of E and O, a `residue` modulo $3^m$
where $m$ is `power`, and a positive `target`. This asks for a family of
starts with those observations that join the target trajectory. For any
natural index $t$, use the following exact formula.

$$
E=\text{exponent}+\text{period}\cdot t,\qquad
N=\text{base}+2^{\text{depth}}3^m
\frac{2^E\cdot\text{join}-\text{endpoint}}{3^{\text{gain\_power}}}.
$$

The division is exact. After the word, $N$ has value $2^E\cdot\text{join}$.
After $E$ further halvings it meets the target at `target_steps`.
Each prescribed endpoint has exactly one such start. The starts increase
strictly. The design makes no claim about the first meeting or the set
of all possible meeting times.

The [completion](../examples/history/complete.json) matches the first
23 steps of 27 and its residue modulo 19,683. Every generated start
reaches 1. The [transfer](../examples/history/transfer.json) joins 54 at 41
after two steps of 54. Transfer proves equal convergence outcomes.
It can carry an open obligation. The emitted `sufficient` theorem
concerns the **whole** observed class, which includes starts outside
the constructed family.

Inputs use unsigned 64-bit integers. Plans allow 1–4,096 expanded stages
and require an observation. An odd Collatz step uses two stages.
Completion accepts 1–4,096 letters including at least one O, $0\le m\le40$,
and a canonical residue. Large outputs are decimal strings. The usual
64 KiB and proof replay limits apply independently of these input bounds.
The [formal results](specification.md#history-design) quantify over
unbounded natural parameters.

## Design two histories together

Choose a family and two independent step limits. The question asks which
parameters admit a positive smaller start whose history meets the original
one. The answer gives a formula for each smaller start and an exact test
for **every** pair of budgets inside the window.

```sh
problema history examples/history/window.json
problema history examples/history/powers.json > report.json
problema history examples/history/powers.json --check report.json --emit Powers.lean
```

The [line example](../examples/history/window.json) uses the following input.

```json
{"map":[3,1],"line":[6099,78732],"window":[2,32]}
```

The start is $6099+78732t$ for natural $t$. The map halves even inputs
and takes odd $n$ to $(3n+1)/2$. For instance, one rule has
`index = [1828,59049]`, `steps = [2,32]` and
`smaller = [132966399,4294967296]`. Substitute any natural $u$.
At $t=1828+59049u$ the second step of the original start agrees with
step 32 of $132966399+4294967296u$.

To apply a smaller budget, retain the rows whose two costs both fit.
An index pair $[r,s]$ means $t=r+su$. A miss across all retained rows
rules out **every** smaller start in that window. Rows may overlap.
For a given parameter, keep the matching pairs for which no other matching
pair improves one cost without increasing the other.

The [power example](../examples/history/powers.json) uses
`{"powers":[4096,8],"window":[31,32]}`. Here $k=4096+2·3^8t$
and the starting number is $2^k-1$. Each row's `parameter` selects $t$
directly. The output `line` gives the underlying progression $b+sv$.
Use $v=(2^k-1-b)/s$ in the row's `index` to obtain $u$ for the smaller
start. No expansion of $2^k$ is needed for classification.

The 29-step test on the smaller side covers three residues per 59,049.
At 31 steps it covers twelve. A second meeting point raises that to
thirteen at 32 steps. All thirteen classes are excluded as sources of a
**least** Collatz counterexample. Convergence of each smaller premise
remains a separate question.

Two larger, reproducible requests use the same command.

| Input | Meaning |
| --- | --- |
| `{"powers":[4096,8],"window":[34,35]}` | Extend the same question to 35 smaller-side steps. |
| `{"powers":[52203412,17],"window":[42,43]}` | Restrict to $t=3978+19683u$ and allow 43 smaller-side steps. Here `parameter` refers to $u$. |

The emitted `remainder` proof works on any prior parameter domain.
`reduction` and `recursive` apply the rules to the underlying line inside
the positive integers. They preserve any invariant and can follow smaller
premises all the way to a residual case. See the
[proof contracts](specification.md#two-sided-history-design).

Inputs use unsigned 64-bit integers. Each step limit is at most 64.

- For `map = [m,c]`, $m$ is 3, 5, 7 or 9 and $c$ is positive, odd and
  smaller than $m$. Both line coefficients must be positive and the
  stride divisible by $2^A$ for source limit $A$.
- For `powers = [e,d]`, $e$ is even, $1≤A≤e$, $0≤d≤64$ and
  $k=e+2·3^dt$. This form uses the accelerated Collatz map.
  The decimal strings `covered` and `period` give the exact count per
  common period, including when multiple witnesses overlap.
- Generation stops if an inverse crosses zero, ordering changes within
  a line, or the proposal exceeds 32,768 branch visits or 256 rules.
  Refine the family or reduce the window in that case. The standard
  report size and replay limits also apply. No partial result is released.

### Generalize a verified history

Add `"generalize":true` to either window form. This asks which input
restrictions can be dropped while keeping the same solution formulas.

```sh
problema history examples/history/generalize.json
problema history examples/history/threshold.json > report.json
problema history examples/history/threshold.json --check report.json --emit Threshold.lean
```

The [threshold example](../examples/history/threshold.json) uses
`{"powers":[52203412,25],"window":[2,57],"generalize":true}`.
There is a match exactly when $t≡9615\pmod{19683}$. Nine low ternary
digits of $t$ suffice. The pair 9,615 and 16,176 agrees on eight digits
and gives opposite answers.

The entire family below satisfies $T^2(n)=T^{57}(w)$ and $0<w<n$ for every
natural $u$. Its members need only satisfy the displayed affine formula.

$$
n=120326771115473487+200126180395998828u,\qquad
w=86649908650400767+144115188075855872u.
$$

Even inputs and inputs above one congruent to 1 modulo 4 descend in at
most two steps. Combining these cases with the formula excludes every
$n≡20263680917474073\pmod{3^{35}}$ as a least Collatz counterexample.
Convergence for each smaller premise remains open in this design.

| Field under `answer.generalization` | How to read it |
| --- | --- |
| `extensions` | One pair of wider progressions per original rule, in the same order and with the same step counts. |
| `source`, `smaller` | Each pair denotes base plus stride times the same new parameter. |
| `embed` | Offset and multiplier mapping the old rule parameter to the new one. |
| `ordinary` | Optional residue and modulus giving a sufficient condition for all starts above one, with at most two source steps and the stated smaller-side budget. |
| `repeat` | Optional certificate for arbitrarily many successive applications on suitably refined progressions. The starting progression can depend on the requested length. |
| `precision` | The fewest low digits in the stated radix that determine whether the **full** window has any match. `classes` lists the disjoint accepted residues. `twins` distinguishes the last required digit when at least one is needed. |

For a power window with exactly two source steps, `answer.ordinaryModulus`
is a sufficient modulus on the starting **number**. At the same residue
as a tower, any start above one that is 3 modulo 4 shares all its subwindow
answers. The other three binary cases admit direct descent. The minimal
digit claim concerns the input **parameter**, separately from this modulus.

Generalization retains the original work and replay limits. A large
request can be split into subfamilies. The
[proof contracts](specification.md#generalizing-histories) describe the
scope of each minimality and transfer guarantee.

## Design matched problems

Use `problema relate` to design problems and solutions together with a
specified relationship. Replay needs both the original request and report.
The Rust entry point is `problema::relate::certify`.

```sh
problema relate examples/relate/count.json > report.json
problema relate examples/relate/count.json --check report.json --emit Pairs.lean
problema relate examples/relate/promises.json
```

In the [count design](../examples/relate/count.json), vary $n$ in $x^2=n$.
For $-1,0,1,2,4,9$ the counts are $0,1,2,0,2,2$. Request every increase.
The boundary list also shows where the count drops. The last two problems
share the answer two even though they have different roots.

| Field | Contract |
|---|---|
| `family` | Ordinary family template. Each parameter list has distinct values. |
| `vary` | One parameter with at least two values. Keep all other parameter positions and the question slot fixed. |
| `observe` | `coherence` (question promise holds), `coverage` (a feasible point exists), or `count` (all questions must ask for counts). |
| `pairs` | `adjacent` or `all`, from earlier to later in the supplied list. |
| `outcome` | `same`, `different`, `increase`, `decrease` or `any`. Booleans use 0 and 1. Infinite counts exceed every finite count. |

Indices start at zero in `answer.cases`, ordered by parameter declaration
with the question slot varying fastest. `values` gives the observations.
`pairs` contains every requested match. An empty list certifies absence
on this grid. Independently, `boundaries` contains every adjacent change
and `transfer` every pair with interchangeable **observed** answers.
Adjacency only concerns supplied samples. A failed promise has a checked
refutation. [The promise example](../examples/relate/promises.json) compares
uniqueness and an upper bound separately.

Each case retains its own proofs under `Case0`, `Case1`, etc. The report
lists dependencies for these and the joint `Matched` theorems. Supplied
reformulation steps also retain their symbolic checks. One release fits
one batch of up to 32 cases, 4,096 combined states and 64 KiB each for
request, generated proof source and report including provenance.

### Design a common history with two first descent times

```sh
problema relate examples/relate/transfer.json
problema relate examples/relate/survivors.json
```

In the [small design](../examples/relate/transfer.json), every $15+64t$
reaches $20+81t$ after six accelerated steps without descending. The
smaller $13+54t$ reaches the same point in one. Both reach one together
or both fail. This rules out the entire family as **least** counterexamples.
Exactly the even indices descend next. Two generated subfamilies first
descend at steps 7 and 59 (11 and 96 ordinary steps).

Use the [delayed descent](#construct-a-family-with-a-late-first-descent)
prefix fields under `collatz`. Set `shared` for the minimum number of
additional odd steps in the common parity history and `gap` for a strict
lower bound on the difference in accelerated first descent times. Both
accept 0 through 4,096. The [long design](../examples/relate/survivors.json)
shares 6,482 steps and first descends at 6,483 and 12,977.

Read each line as intercept plus stride times a natural parameter.
The parent gives starts, junctions and smaller predecessors. Each branch
gives its parent index (`index`, `step`), start (`start`, `stride`),
and first lower value (`endpoint`, `gain`). Large integers use decimal
strings. Parameters are independent. To vary just the lowest parent-index
bit, take a late index $j$ and use $\lfloor j/2\rfloor$ as the early
branch parameter. A separate theorem permits arbitrarily long delays
inside this same parent, beyond any finite example. The certificates
establish first descent and transfer. Convergence of all starts stays open.

## Inductive proofs for repeated processes

`problema orbits` generates a problem and its checked answer together.
Use `--check` with the original request to replay an answer. Use
`--emit` with a new filename to keep the Lean source. The Rust API is
`problema::orbits::certify`. Every report lists the dependencies of
`faithful`, `coherent`, `correct`, `released` and the supporting theorems.
Lean and Nanoda must accept every target. The usual 64 KiB limits and
90-second checker timeouts apply. Failed proof search leaves the question open.

### Construct a family with a late first descent

```sh
problema orbits examples/orbits/small.json > result.json
problema orbits examples/orbits/small.json --check result.json --emit Family.lean
```

```json
{"base":2,"bits":0,"modulus":1,"residue":0,"odd_steps":6}
```

An accelerated step sends an even input to $n/2$ and an odd input to
$(3n+1)/2$. The [small example](../examples/orbits/small.json) asks for six
consecutive odd updates before a descent. For **every** $t≥0$ the start
$575+1024t$ first falls below itself after 10 accelerated steps, or 16
ordinary steps, at $410+729t$. The first six updates are odd and the
last four are even. The output encodes the two lines as decimal strings
`start + stride*t` and `endpoint + gain*t`.

Set `bits` to $d$ between 0 and 63 and `base` to the least integer above
one in the desired class modulo $2^d$. At each prefix of length $i≤d$
the number $h$ of odd updates must satisfy $3^h≥2^i$. Choose any odd
`modulus` up to $2^{32}-1$ and a nonnegative `residue` smaller than it.
`odd_steps` requests $k$ additional odd updates, from 0 to 4,096. The
generator chooses the final halving run. It gives one infinite family.
Other solutions can exist.

The [long example](../examples/orbits/late.json) combines the class of 27
modulo $2^{23}$ with its class modulo 19,683. After 4,073 more odd steps,
the starts are still above their initial values. They first descend at
accelerated step **6,483**, ordinary step **10,573**. The first
representative has 1,956 decimal digits.

The theorem `Synthesized.family` also covers **arbitrary** $k$ and any
lower bound on the starting integer. It proves existence of starts in
the same two classes with first accelerated descent strictly after $d+k$
and by $2(d+k)+1$. The start can depend on $k$. A first descent rules
out a least counterexample. Convergence of every surviving start remains
an open question.

### Which patterns can repeat forever?

```sh
problema orbits examples/orbits/escape.json
problema orbits examples/orbits/five.json
```

```json
{"mul":3,"add":1,"word":"O","at":"575"}
```

The general odd step is `(mul*n+add)/2` with positive odd coefficients
up to 255. Read the word in execution order. Use 1 to 128 letters
`O` for an odd update and `E` for halving. `affine` gives $[A,B,D]$
for the guarded block $(Ax+B)/D$. `repeats_forever` contains **all**
positive starts that repeat the given word indefinitely. Optional `at`
is a positive decimal string with at most 4,096 digits and no leading
zeros. It adds the exact number of complete repetitions or `"infinite"`.
The example above gives six repetitions. The [cycle](../examples/orbits/cycle.json)
`OE` repeats forever from 1. The [mixed block](../examples/orbits/mixed.json)
`OOEO` has no such start.

Replace `word` and `at` by `seed` (positive unsigned 64-bit integer)
and `budget` (1 through 128) to discover a repeating block.
For [5n+1](../examples/orbits/five.json) starting from 5, one step reaches 13.
The word `OOOEEEE` returns to 13 and the orbit never visits 1.
`visit_one` gives a checked visit time or null for a proof of avoidance.
If no return occurs in the budget, the only claim is `distinct_prefix`,
the number of distinct visited states including the seed. See the
[finite window](../examples/orbits/window.json).

### Discover a ranking function or an infinite run

```sh
problema orbits examples/orbits/resource.json
problema orbits examples/orbits/pump.json
```

Use `states` from 1 through 32 with controls numbered from zero, a
`start` control and up to 128 `edges` of the form
`[source,target,take,give]`. A step consumes `take` reserve units and
then adds `give`, both unsigned 32-bit amounts. Insufficient reserve
disables the edge. The initial reserve can be any natural number.

An edge escaping the current set of controls forces a new control.
An edge violating strict descent forces a larger offset at its source.
`discovery` records the former witnesses. `repairs_reverse` keeps the
final necessary offset updates in reverse order. A successful rank
`scale*reserve + offsets[control]` bounds the length of every run from
the start. The [resource example](../examples/orbits/resource.json) gives
$4n+9$ steps for initial reserve $n$, even though one action increases
the reserve and an unreachable control loops forever. The offsets are
pointwise least on the invariant at the reported scale.

An [infinite run](../examples/orbits/pump.json) gives a sufficient initial
reserve, a path to the loop, its entry state, a nonempty circuit and
the reserve gained per lap. The proof constructs a single infinite
execution from that initial state. Other runs can still terminate.

See [the mathematical specification](specification.md#inductive-orbit-certificates)
for the ranking, repetition and construction proofs.

## Compressing a search

`problema compress` accepts a weighted machine or a binary Collatz
dependency request. The two forms use different proofs. Supply `--check`
to replay a report against its original input and `--emit` to save the
checked Lean source to a new file.

### Paths with prices

```sh
q=examples/compression/routing.json
problema compress "$q" > paths.json
problema compress "$q" --check paths.json --emit Routes.lean
```

The [routing example](../examples/compression/routing.json) has exactly
18,446,744,073,709,551,616 accepting paths of length 64. Their prices
range from 64 to 571. The path at zero-based rank
10,000,000,000,000,000,000 costs 435. The solver uses one nonempty
shared state per layer and reconstructs the paths in the original machine.

A small input with two distinct paths of the same price is

```json
{"states":[[true,[[0,7],[0,7]]]],"start":0,"steps":1,"rank":"1"}
```

A state is an acceptance flag and an ordered list of edges. Each edge
contains a destination state and a nonnegative price. States and edges
are indexed from zero. A word gives the outgoing edge index at each
step. Acceptance is tested only at the end. Rank is optional and uses
lexicographic order of words. Counts and ranks use canonical decimal
strings so that large integers round-trip. Here the second word is
`[1]`, the count is `"2"` and both prices are 7. A rank outside the
solution set fails. Without a rank an empty answer has count zero and
null extrema.

The report lists layers from one remaining step up to the requested
horizon. Each reference gives a block index and a price offset.
Block zero is empty. At depth zero block one accepts the empty word.
Each later block contains a multiset of edges to previous blocks.
The solver removes dead continuations and shares rows after subtracting
the common minimum price and sorting. Repetition matters. Equal total
counts alone would be insufficient to share a block.

The limits are 64 states, 256 edges, 128 steps and prices up to
4,294,967,295. Steps times the sum of states and edges must fit 4,096.
The 64 KiB wire and generated source limits and the usual proof checker
timeouts can require smaller requests.

### Counting Collatz continuations

```sh
problema compress examples/compression/collatz.json --emit Continuations.lean
```

The [input](../examples/compression/collatz.json) runs binary dependency
discovery from the root to depth 12. It groups the 144 remaining
progressions by number of odd updates. The group sizes are
38, 60, 35, 10 and 1 starting at eight odd updates. The additional test
checks every subsequent prefix through 1,024 accelerated steps. Its
answer is an exact count of the retained binary classes.

`dependencies` must specify a binary 3n+1 page whose final period is a
power of two. `steps` is the absolute depth, from the end of that page
through 2,048. Every starting class must meet the initial cutoff.
The theorem retains obligations outside the page and handles starts
below 100,000 separately. The answer gives a necessary filter for a
least counterexample. A surviving progression may still converge.

The [composition rules](../Problema/Prefix.lean) let a larger experiment
join independently certified pages, discharge the small cases and
combine the result with a coprime filter. The command checks one page.
The [specification](specification.md#certified-compression) explains the
arithmetic and the meaning of the counts.

## Discovering dependencies

`problema dependencies` looks for whole progressions whose answers follow
from smaller inputs. Its map halves even numbers and takes
$(a n + c)/2$ on odd numbers. Set `mul` to $a$ and `add` to $c$.
Both coefficients must be odd integers from 1 to 9.

```sh
problema dependencies examples/dependencies/fifteen.json --emit Join.lean
```

For Collatz, the [request](../examples/dependencies/fifteen.json) starts at
$64k+15$ for all natural $k$. Six accelerated steps lead to $81k+20$.
One step from $54k+13$ reaches the same value. Since $54k+13<64k+15$,
no member of the first progression can be the least counterexample.
In particular, 15 reaches 20 before it ever drops below 15. The
certificate works even when the shared value exceeds the start.

For each rule, read `base + stride*k` as the original input and
`smaller_base + smaller_stride*k` as its premise. The two paths meet
after `steps` and `smaller_steps` accelerated steps respectively.
Zero steps on the smaller side certify direct descent. Each rule handles
`period / stride` classes in the output period. The generator tries
a rule before subdividing, allowing one lemma to replace many searches.

### Continue only the remaining problems

```sh
q=examples/dependencies/binary.json
problema dependencies "$q" > checked.json
problema dependencies "$q" --check checked.json --next 8 > next.jsonl
head -n 1 next.jsonl > first.json
problema dependencies first.json
```

The first report contains 56 rules and 144 pending classes modulo 4,096.
The third command replays the original request and report before writing
one JSON request per pending class. Each request covers eight additional
binary splits. Together these leave 15,870 classes modulo 1,048,576.
Direct first-descent testing alone leaves 27,328 at the same horizon.
The difference of 11,458 counts classes removed by smaller premises.
It does not count new proofs of first descent by that horizon.

The [ternary request](../examples/dependencies/ternary.json) finds 13 rules
and leaves 1,174 classes modulo 2,187. A least counterexample must pass
both filters. The product bound is at most 18,631,380 candidates per
2,293,235,712 consecutive numbers. These rules restrict the possible
location of a least counterexample. They give no probability that the
conjecture holds. The [composition example](../tests/Dependencies.lean)
shows how to certify a combined statement and an upper bound in Lean.

The same composition works with a symbolic bound. For every $p>0$ the
ternary rules and the [weighted mask](#bound-the-exceptions-without-listing-them)
together leave at most $(1174/2187)\cdot 10^{-p}$ of each block of
$2187\cdot 2^{82p}$ consecutive integers. The [filter theorems](../Problema/Filters.lean)
also allow every positive precision to be required simultaneously.

### What the minimum means

`pending` lists the least starts above one, with common stride `period`.
The list is necessary and sufficient for covering the requested progression
using the returned rules. When solving a restricted request, obligations
outside its scope remain in force. A reduction does not independently
prove a premise in another progression.

For a stronger test, set `exhaustive` to true. The
[example](../examples/dependencies/exhaustive.json) leaves 16 classes out of
256 and proves that none of the 16 admits **any** strictly smaller
positive-stride affine premise with a uniform parity path on both sides.
`excluded` counts those negative proofs. Subdivision can still help.
The separate Collatz `obstruction` is a global example that defeats the
stated time window when the smaller path is no longer than the original.
The witness need not belong to a restricted request.

Other maps, such as [5n+1](../examples/dependencies/other.json), receive a
reduction for every property invariant under one step. The property and
its invariance proof are explicit parameters. In the Collatz case the
tool supplies the proof for reaching one under the ordinary map as well.

Use a positive `stride` and the least representative `base` from 2 through
`stride + 1`. Each split divides the progression into two or three children.
Depth ranges from 0 to 12, with at most 4,096 classes and final period
at most $2^{30}$. The proposer allows two million inverse visits per
request. The existing 64 KiB report and proof replay limits apply.
Exhaustive checking can cost considerably more. Use smaller pages if a
check exceeds a limit. A failure certifies nothing.

## Collatz descent

For an even integer take $n/2$, and for an odd integer take $3n+1$.
A **first descent** is the first ordinary step at which the value falls
strictly below the start. Showing that every $n>1$ eventually descends
would prove the Collatz conjecture by strong induction. The universal
question remains open.

### Generate classes and follow up on the remainder

```sh
problema collatz examples/collatz/start.json > start-proof.json
problema collatz examples/collatz/start.json --check start-proof.json --emit Start.lean
```

[The request](../examples/collatz/start.json) is `{"base":2,"bits":0,"depth":4}`.
It covers all starts $n≥2$. The search uses accelerated steps. `E` means
one halving. `O` means an odd update followed by the forced halving.
The `steps` field counts ordinary steps.

Of the 16 classes modulo 16, **13 descend within four accelerated steps**.
The open classes start at 7, 11 and 15. For example, the `OOEE` row has
base 3, stride 16, height 2 and gain 9. Every $16k+3$ first drops to
$9k+2$ at ordinary step 6 for $k≥0$. Even starts descend at once and
occupy eight classes. The totals count classes at the requested horizon.
The [12-step scan](../examples/collatz/twelve.json) resolves 3,870 of
4,096 classes and generates 226 follow-up problems.

Each open row includes a `next` request while another bit fits. Copy it
directly or extract it with jq. For instance, refine the class of 11.

```sh
jq '.answer.classes[] | select(.base == 11) | .next' start-proof.json > next.json
problema collatz next.json
```

The two subclasses start at 11 and 27 modulo 32. The former descends at
step 8. The latter remains open at this horizon. Increase `depth` to
follow several levels at once. The [late example](../examples/collatz/late.json)
jumps directly to a surviving prefix. It certifies the first descent of
**every** $27 + 2^{59} k$ at ordinary step 96, including $27 → 23$.

For a new request, `base` is the least integer ≥2 in its class modulo
$2^{\mathrm{bits}}$. That class must still be open. The next `depth`
accelerated steps split it into $2^{\mathrm{depth}}$ subclasses. For
each returned row, start at `base + stride*k` with $k≥0$. The endpoint is
`height + gain*k`. If `first_drop` is false, the orbit
stayed at or above the start through the endpoint. Nothing is asserted about later steps.

Depth is 1–12, and prefix length plus depth is at most 64. Use exact
integers when handling large JSON numbers. The 64 KiB report limit
can require splitting a large request. A mixed comparison or failed
replay leaves the result unverified.

### Bound the exceptions without listing them

```sh
problema collatz examples/collatz/bound.json --emit Bound.lean
```

Request `{"digits":1000}` to certify that in **any block of**
$2^{82000}$ consecutive integers the fraction of starts above 1 that
have not descended within 164,000 ordinary steps, measured against the
whole block, is at most $10^{-1000}$. This is a uniform upper bound.
It gives no exact count for a smaller sample. The theorem works for every
positive precision $p$ with block length $2^{82p}$ and time $164p$.
The CLI accepts 1–1,000,000 decimal places.

The [proof](specification.md#collatz-descent) also establishes natural
density one for eventual descent. A density-zero exception set could
still contain a counterexample. The fraction that eventually reaches
1 is a separate question.

## Affine recurrences

Starting with $(0,1)$, replace $(x,y)$ by $(y,x+y)$ at every step.
Which values appear in the two coordinates after eight steps?

```json
{
  "where": ["recurrence",
    ["initial",0,1],
    ["step",["affine",0,0,1],["affine",0,1,1]],
    ["at",8,["affine",0,1,0]],
    ["at",8,["affine",0,0,1]]
  ],
  "ask": "all"
}
```

The answer is `[[21,1],[34,1]]`, the reduced fractions for $F_8$ and
$F_9$. Use `["recurrence",["initial",…],["step",row,…],query,…]`.
Index zero gives the initial state. Each row `["affine",b,a,…]` adds
the constant $b$ to a weighted sum of the current coordinates. Supply one
coefficient per coordinate and one update row per new coordinate.
All rows use the same old state. A query `["at",t,row]` evaluates its
row on the state at index $t$.

Use [exact rational expressions](#exact-rational-values) for all entries.
An undefined seed or step coefficient leaves the whole set empty, even
at index zero. An undefined observation omits only that query. All eight
questions apply to the distinct defined values. [The example](../examples/recurrence.json)
varies the second seed from undefined to zero to one.

```sh
problema family examples/recurrence.json
problema family examples/recurrence.json --symbolic
```

The CLI allows $1\le d\le 8$ coordinates, 64 observations and fixed
indices from 0 to $10^{30}$. The sum of $(d+1)^3$ times the bit length
of each index is at most 4,096, counting zero as zero bits. Terms allow
depth 12 and 127 nodes each, 256 nodes in total and a separate bound.
Concrete dot products allow 8,192 bits per reduced numerator or denominator
at each addition. The [proof](../Problema/Recurrence.lean) covers arbitrary
finite dimensions and natural indices for fixed affine updates.

## Counting by inclusion-exclusion

How many ordered pairs on $0,1,2$ meet both $\{0,1\}$ and $\{1,2\}$?

```json
{
  "where": ["counting",3,["groups",["labels",0,1],["labels",1,2]],
    ["words",2,2],["injections",2,2]],
  "ask": "all"
}
```

Seven of the nine pairs qualify. Only $(0,0)$ and $(2,2)$ miss a group.
Forbidding repeated letters also removes $(1,1)$, leaving six. The answer
is `[[7,1],[6,1]]`. All eight [rational questions](#exact-rational-values)
apply to distinct defined results. Here `count` returns 2. Use `unique`
with a single query to obtain its value.

Use `["counting",m,["groups",["labels",…],…],query,…]`. The alphabet is
$0,\ldots,m-1$. Each query `["words",k,t]` counts length-$k$ words
meeting exactly $t$ groups. Use `["injections",k,t]` to forbid repeated
letters. A group is met if any of its labels occurs. Duplicate groups
count separately. Duplicate labels within one group have no effect.
Labels outside the alphabet never occur. The empty word meets zero groups.

The size $m$, each label and $t$ are rational expressions that must yield
nonnegative integers. Invalid sizes or labels leave no results. An invalid
$t$ omits its query. An impossible valid request gives zero.

```sh
problema family examples/counting.json
problema family examples/counting.json --symbolic
```

The CLI takes fixed lengths from 0 to 64, up to 7 groups, 32 labels in
total and 32 queries. The expressions share 127 nodes with depth at most
12. The bound has its own budget. With $g$ groups and $L$ labels, the
work limit is $3^g\sum_q(1+L+k_q)\le 65{,}536$. Concrete results must
fit in 8,192 bits. The [typed proof](../Problema/CountingSieve.lean) covers
arbitrary finite inputs.

## Ordinary generating functions

How many ways can unit squares and dominoes cover a strip of length 128?
A tile contributes $z$ or $z^2$, so an ordered row has generating function
$1/(1-z-z^2)$. Save this as `tilings.json` and run
`problema generate tilings.json --require-coverage`.

```json
{
  "where": ["generating",
    ["div",["series",1],["series",1,-1,-1]],
    ["coefficients",128]
  ],
  "ask": "unique"
}
```

The coefficient is $407305795904080553832073954$. Each new coefficient
adds the previous two, starting at $1,1$. The checker computes just the
first 129 coefficients.

Use `["generating",F,["coefficients",d,…]]`. The eight questions from
[exact rational values](#exact-rational-values) apply to the distinct
defined values $[z^d]F$. Use `unique` for one degree. Equal coefficients
count once even when they come from different degrees.

| Expression | Meaning |
| --- | --- |
| `["series",a,b,…]` | $a+bz+\cdots$, followed by zeros. An empty list gives zero. |
| `["add",F,G]`, `["sub",F,G]` | Sum and difference |
| `["mul",F,G]`, `["pow",F,k]` | Cauchy product and natural power, with $F^0=1$ |
| `["div",F,G]` | Formal quotient, requiring $G(0)\ne0$ |

All input coefficients must be defined rational terms, including those
above the requested degrees and inside zeroth powers. An undefined
expression or an empty request yields no values. [The example](../examples/generating.json)
uses all eight questions for the first three coefficients of $1/(n-z)$.

```sh
problema family examples/generating.json
problema family examples/generating.json --symbolic
```

The CLI accepts up to 64 coefficients per leaf and 64 requests. Degrees
are fixed integers from 0 to 128. Exponents are fixed from 0 to 64, with
product at most 64 along each branch when zeros count as ones. Series and
rational terms each allow depth 12, with 127 scalar nodes per leaf and
256 series and scalar nodes combined. Let $N$ be one plus the largest
degree (1 for no requests), $B$ the number of binary series operations
and $K$ the sum of exponents. The CLI requires $N^2(B+K)\le 16{,}641$
and limits reduced coefficient numerators and denominators to 8,192
bits. Verification can still exhaust its budget.

## Discrete and continuous distributions

A wait is zero one time in four. Otherwise it is uniform between zero
and two minutes. What is the median wait? Save this as `wait.json` and
run `problema generate wait.json --require-coverage`.

```json
{
  "where": ["distribution",
    ["mixture",["atom",1,0],["uniform",3,0,2]],
    ["quantile",["div",1,2]]
  ],
  "ask": "unique"
}
```

The median is $2/3$ minute. At that point the atom contributes $1/4$
and the uniform contributes $(3/4)(1/3)=1/4$ to the cumulative probability.

Use `["distribution",["mixture",component,…],query,…]`. Components are
`["atom",weight,x]` or `["uniform",weight,a,b]`. Atoms can repeat and
intervals can overlap. All scalars accept [rational terms](#exact-rational-values).
Weights must be defined and nonnegative with positive total. Positive
weights require defined locations and $a<b$ for uniforms. Invalid mixtures
yield no results. Undefined query arguments omit just that query.

| Query | Result |
| --- | --- |
| `["below",x]`, `["cdf",x]` | $P(X<x)$ and $P(X\le x)$ |
| `["mass",x]` | $P(X=x)$, zero for a purely continuous law |
| `["open",a,b]`, `["closed",a,b]` | Probability of $(a,b)$ or $[a,b]$ |
| `["leftclosed",a,b]`, `["rightclosed",a,b]` | Probability of $[a,b)$ or $(a,b]$ |
| `["quantile",p]` | First point where the CDF reaches or exceeds $p$, defined for $0<p\le1$ |

Empty intervals have probability zero. The eight questions concern distinct
defined query results. [The example](../examples/distribution.json) varies the
uniform weight. Run `problema family examples/distribution.json --symbolic`
to check all eight questions for every integer weight.

The CLI allows $m\le32$ components and $q\le32$ queries, including $k$
quantiles, with $m(q+mk)\le1024$. Each term allows 127 nodes and depth 12,
with 192 nodes across the mixture and queries. The Rust sweep bounds reduced
numerators and denominators at 8,192 bits. Verification can still reach
resource limits.

## Finite topological spaces

The two subbasic opens $\{0,1\}$ and $\{1,2\}$ intersect in $\{1\}$.
Consequently the map below is continuous. The only proper nonempty open
in the target has preimage $\{1\}$. The answer is $1$.

```json
{
  "where": ["topology",["space",3,["points",0,1],["points",1,2]],
    ["continuous",["space",2,["points",1]],["map",0,1,0]]
  ],
  "ask": "unique"
}
```

Use `["topology",space,query,…]`. A space `["space",k,P,…]` has points
$0,\ldots,k-1$ and the topology generated by the listed sets
`P = ["points",i,…]`. An empty list of generators gives the indiscrete
topology. Repeated indices have no effect.

A selection `A` is a point list, `["neighborhood",i]` for the smallest
open containing $i$, or `["sublevel",t,["values",h,…]]` for the points
with $h_i\le t$. Supply one height per point. Undefined rational heights
or an undefined threshold omit that query. Wrap any selection in `["interior",A]`,
`["closure",A]` or `["boundary",A]`.

| Query | Result |
| --- | --- |
| `["members",A]` | Each point index in the selection |
| `["size",A]` | Number of selected points |
| `["open",A]`, `["closed",A]` | Whether the selection is open or closed, respectively |
| `["basis",P,…]` | Whether the listed sets form a basis for this topology |
| `["continuous",target,["map",j,…]]` | Whether the map is continuous, with one target index per source point in order |

Tests yield $1$ for true and $0$ for false. The eight
[rational questions](#exact-rational-values) apply to the distinct
defined results. [The example](../examples/topology.json) gives an empty
interior, then one point, then two. Check every integer threshold with
`problema family examples/topology.json --symbolic`.

Point counts, indices and maps are fixed literals. The CLI accepts 0–32
points per space, up to 32 sets per subbasis or basis, 32 indices per
set and 16 queries. Selection depth is at most 4 including the leaf.
Rational terms share 127 nodes with depth at most 12. Subbases and
proposed bases share 4,096 entries, counting each family, set and listed
index. Both concrete and symbolic requests allow at most 128 potential
results and 131,072 estimated operations across nested point tests.

## Rational linear systems

The [example](../examples/linsolve.json) solves $x+y=2$ and $x+(1+n)y=3$.
At $n=0$ the equations conflict. At $n=1$ the two coordinates coincide,
so the answer set is $\{1\}$. At $n=2$ the request below gives $3/2$ and $1/2$.

```json
{
  "where": ["linsolve",2,
    ["equations",["equation",2,1,1],["equation",3,1,3]],
    ["solution",0],["solution",1]],
  "ask": "all"
}
```

Use `["linsolve",d,["equations",row,…],query,…]`. Each row
`["equation",b,a,…]` gives the right-hand side followed by $d$ coefficients.
All are rational terms. An undefined row entry removes every result.
Columns start at zero. A column is free if it depends on earlier columns.
Indicators return 1 for true and 0 for false.

| Query | Result |
| --- | --- |
| `["rank"]`, `["nullity"]` | Rank and nullity of the coefficient matrix |
| `["consistent"]`, `["determined"]` | Whether the system has a solution or exactly one solution, respectively |
| `["isfree",j]` | Whether column $j$ is free |
| `["solution",i]` | Coordinate $i$ of the unique solution, if one exists |
| `["particular",i]` | Coordinate $i$ with all free coordinates zero |
| `["specified",i,["values",u,…]]` | Coordinate $i$ with each free coordinate set to its corresponding value |
| `["kernel",j,i]` | Coordinate $i$ of the null vector with free coordinate $j$ set to one and the other free coordinates zero |

An inconsistent system has no particular or specified solution. A specified
assignment needs $d$ defined rational terms. A kernel query needs a free
column $j$ and works even for inconsistent equations.

All eight [rational questions](#exact-rational-values) apply to distinct
defined results. Run `problema family examples/linsolve.json --symbolic`
to certify the example for every integer $n$. The CLI accepts 0–12 unknowns,
0–16 equations, up to 64 queries and 256 rational term nodes in total.
Use fixed integer dimensions and indices. Each term allows 127 nodes and depth 12.
Reduced numerators and denominators in concrete elimination and substitution
are limited to 8,192 bits each.

## Linear systems over finite and number fields

`fieldsolve` solves the same systems over any field the CLI can certify:
the rationals, the integers modulo a prime $p$, or either of them with a
root $r$ of a monic irreducible polynomial adjoined. These include every
number field and every finite field. The [example](../examples/fieldsolve.json)
works over $\mathbb{Q}(\sqrt2)$ and reports the coordinate of $\sqrt2$:

```json
{
  "where": ["fieldsolve",["adjoin",["rationals"],-2,0],["part",1],2,
    ["equations",["equation",1,1,["root"]],["equation",0,["root"],1]],
    ["solution",0],["solution",1]],
  "ask": "all"
}
```

The solution is $x=-1$, $y=\sqrt2$, so the answer is $\{0,1\}$.
Use `["fieldsolve",F,["part",j],d,["equations",row,…],query,…]` with the
rows and queries of [rational linear systems](#rational-linear-systems).
The field $F$ is `["rationals"]`, `["modulo",p]` or `["adjoin",B,c₀,…,c_{k−1}]`.
The last adjoins a root $r$ of $r^k+c_{k−1}r^{k−1}+⋯+c_0$ to the rationals or
to a prime field $B$. Entries are integers, `["root"]` and their `add`, `sub`,
`mul`, `div`, `neg` and `["pow",t,k]`. Division by zero leaves the row
undefined.

Each element is written by its coordinates in $1,r,…,r^{k−1}$, and
`["part",j]` reports coordinate $j$, counted from zero. Residues are
reported from 0 to $p−1$. Ranks, nullities and indicators are reported as
they are. Lean checks that $p$ is prime and that the polynomial is
irreducible from evidence the CLI supplies: a trial factorization over the
rationals by Kronecker's method, or the absence of factors modulo $p$.

The CLI accepts primes below $2^{31}$, monic polynomials of degree 1 to 8
with coefficients up to $10^6$ in absolute value, 0–12 unknowns, 16
equations, 64 queries and 48 coordinates over the base field in all.
Fields with transcendental elements, such as rational functions in a
parameter, are not available.

The Nietslov declaration needs smaller fields. Nietslov's images take at
most 24 single-letter rational unknowns, so a residue is written as a root
of one polynomial with a factor for each value. A declaration therefore
exists only for primes below 100,000 and up to 24 base coordinates, and
it must stay under 1.9 MB. For six unknowns that means primes in the
hundreds; larger primes give no declaration.

## Rational subspaces

The vectors below span the plane $x=y+z$. The orthogonal projection of
$(1,1,1)$ is $(4/3,2/3,2/3)$. This query returns $4/3$.

```json
{
  "where": ["subspaces",
    ["span",3,["vector",1,1,0],["vector",1,0,1]],
    ["project",["vector",1,1,1],0]
  ],
  "ask": "unique"
}
```

Use `["subspaces",["span",d,G,…],query,…]`. Each generator $G$ or test
vector $v$ is `["vector",a,…]` with exactly $d$ rational terms.
The empty list spans zero and is independent. Undefined generators
invalidate the whole span. An undefined test vector omits that query.

| Query | Result |
| --- | --- |
| `["dimension"]`, `["independent"]` | Dimension of the span, or independence of the full generator list |
| `["contains",v]`, `["perpendicular",v]` | Membership in the span or its orthogonal complement |
| `["basis",k,i]` | Coordinate $i$ of orthogonal basis vector $k$ |
| `["project",v,i]`, `["residual",v,i]` | Coordinate $i$ of the orthogonal projection or of $v$ minus that projection |
| `["distancesq",v]` | Squared Euclidean distance to the span |

Gram–Schmidt processes generators in order, discarding zero remainders
and keeping the others without normalization. Indices start at zero.
Choose $k$ below the generator count and $i<d$. A missing basis vector
gives no result. Tests give 1 for true and 0 for false.
All eight [rational questions](#exact-rational-values) apply to distinct
defined results. Run `problema family examples/subspaces.json --symbolic`
to verify [the example](../examples/subspaces.json) for every integer parameter.

Dimensions and indices are fixed literals. The CLI allows $0\le d\le12$,
16 generators, 32 queries and 256 scalar nodes in total, with at most
127 nodes and depth 12 per term. The candidate solver limits vector
numerators, common denominators and reduced result parts to 8,192 bits.

## Rational eigenvalues and diagonalization

The [spectrum example](../examples/spectrum.json) asks for the rational
eigenvalues of $A=\begin{pmatrix}0&1\\ n&0\end{pmatrix}$.
The characteristic equation is $t^2=n$. At $n=2$ the set is empty,
at $n=0$ it contains only zero and at $n=9$ it contains $-3$ and $3$.
Run `problema family examples/spectrum.json --symbolic` to certify all
eight questions for every integer $n$.

```json
{
  "where": ["spectrum",
    ["matrix",["row",0,1],["row",9,0]],
    ["projector",3,0,1]
  ],
  "ask": "unique"
}
```

The upper-right entry of the projection onto the $3$-eigenline along the
$-3$-eigenline is $1/6$. Use `["spectrum",["matrix",["row",a,b],["row",c,d]],query,…]`.
All [rational questions](#exact-rational-values) apply to the distinct
defined results. The four entries, $t$, $x$ and $y$ are rational terms.
Indices $i,j$ are fixed integers 0 or 1.

| Query | Result |
| --- | --- |
| `["eigenvalues"]` | All rational eigenvalues |
| `["eigenpair",t,x,y]` | 1 if $(x,y)$ is a nonzero eigenvector for $t$, otherwise 0 |
| `["eigenvector",t,i]` | Coordinate $i$ of the chosen eigenvector for $t$ |
| `["diagonalizable"]` | 1 if a rational eigenbasis exists, otherwise 0 |
| `["diagonal",i]` | Entry $D_{ii}$ in $A=PDP^{-1}$ |
| `["basis",i,j]` | Entry $P_{ij}$ |
| `["projector",t,i,j]` | Entry $(i,j)$ of the spectral projection for $t$ |

For an eigenvalue $t$, take the first nonzero vector among
$(b,t-a)$, $(t-d,c)$ and $(1,0)$. For distinct roots, $P$ has those
vectors as columns in increasing eigenvalue order. A scalar matrix uses
$P=I$ and its sole spectral projection is $I$. A defective repeated
root still has an eigenvector. The last three queries require a rational
diagonalization. The vector and projector queries also require $t$ to
be an eigenvalue.

An undefined matrix entry eliminates every result. An undefined
rational argument in a query affects only that query. The CLI allows 127 rational nodes in the
matrix and queries combined, depth 12 per term and 64 results before
deduplication, counting two slots per `eigenvalues` query.

## Polynomial factors

The identity $X^3-3X+2=(X-1)^2(X+2)$ gives a double root at $1$.
This request checks the factorization, measures the multiplicity and
reads the constant coefficient of the quotient by $(X-1)^2$.
The three results are $1,2,2$, giving two distinct answers.

```json
{
  "where": ["factors",["values",2,-3,0,1],
    ["reconstruct",["values",1,-2,1],["values",2,1]],
    ["multiplicity",1],
    ["quotient",["values",1,-2,1],0]
  ],
  "ask": "all"
}
```

Use `["factors",P,query,…]` with `["values",c0,c1,…]` for every
polynomial, constant first. The empty list `["values"]` represents
zero. Trailing zeros have no effect. All eight [rational questions](#exact-rational-values)
apply to distinct defined results. Coefficients and points accept
rational expressions. An undefined coefficient in $P$ excludes every
result. An undefined query operand excludes only its query.

| Query | Result |
|---|---|
| `["quotient",D,j]` | Coefficient of $X^j$ in $Q$ for $P=DQ+R$ |
| `["remainder",D,j]` | Coefficient of $X^j$ in $R$ |
| `["divisible",D]` | 1 if $R=0$, otherwise 0 |
| `["residue",a]` | Remainder $P(a)$ modulo $X-a$ |
| `["multiplicity",a]` | Greatest $m$ such that $(X-a)^m$ divides $P$, undefined for $P=0$ |
| `["reconstruct",F,…]` | 1 if the product equals $P$, otherwise 0. The empty product is 1. |

Division requires $D\ne0$ and gives $R=0$ or $\deg R<\deg D$.
Absent coefficients are zero. Reconstruction checks supplied factors
without asserting irreducibility. [The example](../examples/factors.json)
compares the orders of $n(X-1)^2$ at $1$ and $n$. The result sets at
$n=0,1,2$ are respectively $\varnothing$, $\{2\}$ and $\{0,2\}$.

```sh
problema family examples/factors.json
problema family examples/factors.json --symbolic
```

The CLI permits 32 queries, 33 coefficients per polynomial, fixed
indices from 0 to 32, scalar depth 12 and 127 scalar nodes in total.
Each reconstruction takes up to 16 factors of combined degree at most
32 before trimming. With $n$ input coefficients, the 1,152-unit work
budget charges $n$ times the divisor length for each division query,
$n$ for a residue and $n(n+1)/2$ for a multiplicity. For products,
read factors right to left and charge each length times one plus the
accumulated degree. Reduced arithmetic results allow 8,192 bits per
numerator and denominator.

## Rational and integer polynomial roots

The cubic $2x^3-3x^2+1=(x-1)^2(2x+1)$ has two distinct rational
roots, $1$ and $-1/2$. Switching `rational` to `integral` keeps only $1$.

```json
{
  "where": ["polyroots",["rational",["values",1,0,-3,2]]],
  "ask": "all"
}
```

Use `["polyroots",query,…]`. Each query takes a polynomial
`P = ["values",c0,c1,…]` in ascending powers with exact rational
coefficients. The empty list represents the zero polynomial.

| Query | Result |
|---|---|
| `["rational",P]` | All rational roots of a nonzero polynomial |
| `["integral",P]` | All integer roots of a nonzero polynomial |
| `["infinite",P]` | 1 for the zero polynomial, 0 otherwise |

An undefined coefficient drops its query. The two list queries are
undefined for the zero polynomial. Use `infinite` to distinguish that
case from a polynomial with no roots. All eight [rational questions](#exact-rational-values)
act on the union of distinct defined results. The [example](../examples/polyroots.json)
checks the cubic $2x^3-3nx^2+n$ as the root count changes from zero to one to two.

```sh
problema family examples/polyroots.json
problema family examples/polyroots.json --symbolic
```

The CLI accepts 16 queries, 33 coefficients per polynomial, scalar depth
12 and 127 scalar nodes in total. After clearing denominators, the
concrete search tests divisors up to the square root of the absolute
first nonzero coefficient and, for rational roots, the absolute last
nonzero coefficient. Across queries it allows 256 divisor trials and
1,024 coefficient visits, charging zero and both signs of every divisor
pair before removing unreduced fractions.

## Counting up to symmetry

How many ways can we color six beads with two colors if we can turn the
ring over? What changes if we can only rotate it?

```json
{
  "where": ["symmetry",["bracelets",6,2],["necklaces",6,2]],
  "ask": "all"
}
```

The answer is `[[13,1],[14,1]]`. Reflection identifies one pair of the
14 necklaces. `count` returns 2, the number of distinct results.

Use `["symmetry",query,…]`. `["necklaces",m,k]` counts colorings of $m$
positions with $k$ labeled colors up to rotation. `["bracelets",m,k]` also
allows reflection. Colors may repeat or go unused. The empty ring has one
coloring, even with no colors. Give $k$ as an [exact rational expression](#exact-rational-values)
whose value is a nonnegative integer. A negative, fractional or undefined
palette omits its query. Combine counts with `["add",a,b]` or `["mul",a,b]`.
Both inputs must be defined. All eight questions apply to the distinct
results in [the example](../examples/symmetry.json).

```sh
problema family examples/symmetry.json
problema family examples/symmetry.json --symbolic
```

The CLI accepts 32 queries, fixed lengths 0–128, query depth 8, palette
term depth 12 and 127 nodes across queries and palette terms. The sum of
length times palette term size is at most 256. Each concrete count, sum and
product fits in 8,192 bits. The [proof](../Problema/Symmetry.lean) covers
arbitrary natural lengths and palette sizes.

## Connected components of finite spaces

In the [example](../examples/components.json) the subbasic opens are
$\{0,1\}$ and $\{1,2\}$. At threshold $1$ the subspace contains only
the two endpoints. Each lies in its own component, so the answers are
$0$ and $2$. At threshold $2$ the middle point joins them and the sole
representative is $0$.

```json
{
  "where": ["components",["space",3,["points",0,1],["points",1,2]],
    ["sublevel",1,["values",0,2,1]],["representatives"]],
  "ask": "all"
}
```

Use `["components",space,A,query,…]` with the [finite space](#finite-topological-spaces)
syntax. Select the whole space with `["whole"]`, a subset with
`["points",i,…]`, or the points of height $h_i\le t$ with
`["sublevel",t,["values",h,…]]`. An undefined threshold or height
omits every result. Components use the topology induced on $A$.

| Query | Result |
| --- | --- |
| `["connected"]` | Whether $A$ has at most one component, including the empty case |
| `["same",i,j]` | Whether both points lie in the same component of $A$ |
| `["component",i]` | Members of the component of $i$, empty if $i$ is outside $A$ |
| `["representatives"]`, `["sizes"]` | Least index or size of each component |
| `["componentcount"]` | Number of components |
| `["clopen",P]` | Whether point list $P$ is a subset of $A$ both open and closed in $A$ |
| `["clopencount"]` | Number of clopen subsets of $A$, including the empty set |

Tests return $1$ or $0$. The eight rational questions use distinct results.
For example, two equal-sized components give one distinct size. Run
`problema family examples/components.json --symbolic` to check every integer threshold.

Use fixed counts and indices. The CLI accepts 0–32 points, up to 32
generators and 32 indices per list, 16 queries and 128 potential results.
Rational terms share 127 nodes with depth at most 12. The work bound is
$k^2(k+q+g+i+t)\le 131{,}072$ for $k$ points, $q$ queries, $g$ generators,
$i$ listed point indices across generators, subset and clopen tests,
and $t$ rational nodes in the sublevel.

## Homeomorphisms of finite spaces

```json
{
  "where": ["homeomorphism",
    ["space",3,["points",1]],
    ["images",["space",3,["points",0]],0]
  ],
  "ask": "all"
}
```

The unique isolated point 1 must go to 0. Either remaining target can
receive source point 0, so the answers are 1 and 2. In the
[parameterized example](../examples/homeomorphism.json), changing the
source generator gives zero, one or two possible images. Verify it with
`problema family examples/homeomorphism.json --symbolic`.

Use `["homeomorphism",source,query,…]`. Each space `["space",k,G,…]`
is generated by the listed sets on points $0,\ldots,k-1$. Each `G` is
`["points",i,…]` or `["sublevel",t,["values",h,…]]` for the points with
$h_i\le t$, with one height per point. Undefined thresholds or heights
omit all results using that space. The eight rational questions apply
to the distinct defined results. Tests return 1 for true and 0 for false.

| Query | Result |
| --- | --- |
| `["homeomorphic",target]` | Whether any homeomorphism exists |
| `["images",target,i]` | Every possible image of point $i$ under a homeomorphism |
| `["check",target,["map",j,…]]` | Whether the supplied map is bijective and continuous in both directions. Give one target index per source point in order |
| `["kolmogorov"]` | Whether each pair of distinct points can be distinguished by an open set ($T_0$) |
| `["profile"]` | The sizes of the smallest open neighborhoods |
| `["frequency",q]` | Number of points whose smallest open neighborhood has size $q$. Use 1 for isolated points. Undefined $q$ omits this result |

Use fixed counts, indices and maps. The CLI allows 0–32 points, 32
generators per space, 32 indices per set and 16 queries. Automatic search
on equal-sized spaces allows up to five points. Unequal sizes rule out a
bijection immediately. Rational terms share 127 nodes with depth at most
12. Concrete and symbolic inputs allow 128 potential results, 4,096
entries across spaces and 262,144 estimated operations. The estimate
charges every permutation and each possible target of an image query.

## First-order logic on finite domains

Which points can belong to a selected set if every selected point must
be eligible? Here only points 0 and 2 have positive eligibility scores.
Each can be selected in some model, so `all` returns 0 and 2.

```json
{
  "where": ["quantified",3,
    ["tables",["relation",1,2,0,1],["relation",1,["hole"],["hole"],["hole"]]],
    ["theory",["forall",["implies",["atom",1,["bound",0]],["atom",0,["bound",0]]]]],
    ["witnesses",["atom",1,["bound",0]]]],
  "ask": "all"
}
```

Use `["quantified",k,["tables",R,…],["theory",P,…],query,…]`. The domain
is $0,\ldots,k-1$. Each `["relation",a,c,…]` lists exactly $k^a$ cells in
row-major order, with the last argument varying fastest. A nullary relation
has one cell even on the empty domain. A positive rational term means true.
Each `["hole"]` independently takes either truth value. An undefined term
leaves the entire family without results.

Terms are point indices or `["bound",i]`, counting binders outwards from
zero. Formulas use `true`, `false`, `["eq",x,y]`, `["atom",r,x,…]` for
relation $r$ indexed from zero, unary `not`, binary `and`, `or`, `implies`
and `iff`, and `["forall",P]` or `["exists",P]`. For example,
`["forall",["exists",["atom",0,["bound",1],["bound",0]]]]` asks whether
every point has a successor in relation 0.

A model is a completion satisfying every theory sentence. Query forms
`[name,P]` contribute the following results.

| Name | Results |
|---|---|
| `models` | Codes of models satisfying $P$, reading holes in table order as binary digits, first most significant |
| `number` | Number of models satisfying $P$ |
| `possible`, `entails` | 1 if $P$ holds in some model or every model respectively, otherwise 0 |
| `witnesses`, `forced` | Points satisfying $P$ in some model or every model respectively. Each query introduces one outer binder |

With no models, `entails` returns 1 and `forced` returns every point.
Use `["models",["not",P]]` for counterexamples. All eight questions
operate on distinct results across queries. Run
`problema family examples/quantified.json --symbolic` for the
[parameterized example](../examples/quantified.json).

Domain sizes, arities and indices must be fixed. The CLI allows 0–64
points, arities 0–4, 16 tables, 128 cells including up to 8 holes,
16 theory sentences and 16 queries. Formula trees have depth at most 12
and 127 nodes in total. The same limits apply separately to scalar terms.
The CLI caps potential results at 128 and estimated work at 65,536 units,
charging all completions, quantifier expansions and table lookups.

## Axis-aligned solids

Two unit cubes share a face. Their union has volume 2 and surface area 10.

```json
{
  "where": ["solids",
    ["volume",["union",["box",0,0,0,1,1,1],["box",1,0,0,2,1,1]]],
    ["surface",["union",["box",0,0,0,1,1,1],["box",1,0,0,2,1,1]]]
  ],
  "ask": "all"
}
```

Use `["solids",query,…]`. The box `["box",x,y,z,u,v,w]` is
$[x,u)\times[y,v)\times[z,w)$. A zero or reversed width makes it empty.
Combine solids with `["union",A,B]`, `["intersection",A,B]` or
`["difference",A,B]` (remove $B$ from $A$).

Use `["volume",A]`, `["surface",A]` or `["contains",A,x,y,z]`.
Surface includes cavity walls and omits shared interior faces. Membership
gives 1 inside and 0 outside. An undefined rational coordinate omits its
whole query. All eight [rational questions](#exact-rational-values) apply
to the distinct defined results. Run
`problema family examples/solids.json --symbolic` to check the
[box example](../examples/solids.json) for every integer parameter.

The CLI permits 16 queries, eight boxes per query and 127 rational nodes
in total, with scalar depth at most 12. A box contributes one signed term.
For operands with $m,n$ terms, intersection uses $mn$, difference $m+mn$
and union $m+n+mn$. The total budget is 128 terms, counting a surface
query with $k$ terms as $k^2$.

## Integer tuples with a bounded sum

How many integer triples in $[0,2]^3$ sum to 3? The six permutations
of $(0,1,2)$ and the tuple $(1,1,1)$ give seven.

```json
{
  "where": ["regions",["lowers",0,0,0],["uppers",2,2,2],3,3,["population"]],
  "ask": "unique"
}
```

Use `["regions",["lowers",a,…],["uppers",b,…],L,H,query,…]`. All
coordinate bounds and the two bounds on the sum are inclusive. Signed
bounds are allowed. Reversed bounds give an empty region.

| Query | Result |
|---|---|
| `["population"]` | Number of feasible tuples, including zero |
| `["position",x,…]` | Rank of a feasible tuple in ascending lexicographic order |
| `["unrank",r,j]` | Coordinate $j$ of the tuple at rank $r$ |
| `["least",m,…]`, `["greatest",m,…]` | Minimum or maximum sum of coordinates marked 1 |

Ranks and axes start at zero. In the example, `["position",1,1,1]`
returns 3 and `["unrank",3,2]` returns 1. Use a separate question per
axis to recover a tuple in order. All eight [rational questions](#exact-rational-values)
operate on the distinct defined results. The outer `count` counts those
results. Use `population` with `unique` to count assignments.

Bounds, tuple entries and ranks accept rational expressions that yield
integers. A missing or nonintegral bound removes all results. Invalid
ranks, infeasible points and extrema on empty regions give no result.
Axis indices and mask bits must be fixed literals.
Run `problema family examples/regions.json --symbolic` to check the
[example family](../examples/regions.json) for every integer parameter.

The CLI permits 2–8 axes, 32 queries and 127 scalar nodes of depth at most
12. The 4,096-unit budget charges $2^d$ for population, $2^{d+1}$ for
position and $d$ per objective. Unranking costs
$\sum_{j=0}^{d-1}2^{d-j}(2+B_j)$ where $B_j$ is the larger bit estimate
of the two bounds for axis $j$. Count magnitude bits (at least one) for
signed 64-bit literals, 100 for larger literals or parameters, and one
plus the sum of child estimates for each operator.

## Quantified integer projections

For which integers $t ≥ 0$ does an integer $y$ satisfy $2t + 1 ≤ y ≤ 7$?
The projection is $[0,3]$ in the integers. This request returns its two
endpoints, so the answer is `[[0,1],[3,1]]`.

```json
{"where":["projections",
  ["exists",["and",["ge",["axis"],0],
    ["and",["le",["affine",2,1],["bound",0]],["le",["bound",0],7]]]],
  ["least"],["greatest"]],"ask":"all"}
```

Use `["projections",formula,query,...]`. Each `["exists",p]` or
`["forall",p]` binds an integer over the whole number line. Index 0 is
the innermost binder, 1 the next out. Combine comparisons
`eq ne lt le gt ge` with binary `and or implies` and unary `not`.

| Operand | Meaning |
| --- | --- |
| Rational expression | Constant |
| `["axis"]`, `["affine",a,b]` | $t$, $at+b$ |
| `["bound",i]`, `["offset",i,a,b]` | $y_i$, $y_i+at+b$ |

Slopes $a$ must evaluate to integers. Offsets $b$ can be fractional.
An undefined formula scalar or nonintegral slope gives no results.

| Query | Result |
| --- | --- |
| `["least"]`, `["greatest"]` | Attained extrema of feasible $t$ |
| `["above",r]`, `["below",r]` | Least feasible $t ≥ r$, greatest feasible $t ≤ r$ |
| `["among",["values",r,...]]` | Listed values that are feasible integers |
| `["size"]` | Number of feasible integers if finite, including zero |
| `["possible"]`, `["necessary"]` | 1 if some, respectively every, integer $t$ is feasible, else 0 |

Missing extrema, infinite sizes and undefined query arguments contribute
no value. All eight questions operate on the distinct defined results.
For example, the outer `count` above is 2. A `size` query would return 4.

Limits are formula depth 12, 127 formula and scalar nodes combined,
16 queries and 64 output slots. Expansion is checked before evaluation.
Each intermediate disjunctive normal form allows 32 clauses, 32 bounds
per clause and 64 bounds total, using conservative width estimates.

## Integer divisibility

The common multiples of $-2$ and $3$ from $-6$ through $6$ are
$-6,0,6$. The width is 13 because the window includes both endpoints.

```json
{
  "where": ["divisors",["commonmultiples",-6,13,-2,3]],
  "ask": "all"
}
```

Use `["divisors",query,…]`. All eight [rational questions](#exact-rational-values)
apply to the distinct defined results. A query is an integer expression
or a window. An integer expression is a rational term with an integral
value or a binary operation below on two integer expressions. Undefined
or nonintegral operands omit the affected query.

| Expression | Result |
|---|---|
| `["gcd",a,b]`, `["lcm",a,b]` | Nonnegative gcd or lcm. Both give zero at $(0,0)$ |
| `["divides",a,b]` | 1 if $b=ak$ for some integer $k$, otherwise 0 |
| `["coprime",a,b]` | 1 if the gcd is 1, otherwise 0 |
| `["exactdiv",a,b]` | $a/b$ when $b$ is nonzero and divides $a$, otherwise undefined |

Use `["commondivisors",s,w,a,…]` or `["commonmultiples",s,w,a,…]`
to list integers in $[s,s+w)$ dividing every operand or divisible by
every operand, respectively. The start and operands are integer expressions.
With no operands both windows return the whole interval. Every integer
divides zero, and zero divides only zero.

The CLI permits 32 queries and 32 positions in total, charging each
window its fixed nonnegative literal width and each expression query
one position. Integer expressions have depth at most 8, counting a
rational term as one leaf. Rational terms have depth at most 12.
The queries share a budget of 127 rational nodes and binary operations.
Run `problema family examples/divisors.json --symbolic` to check the
[common divisor example](../examples/divisors.json) for all integers.

## Coupled nonlinear integer equations

The ordered pairs with $u+v=4$ and $uv=-5$ are $(-1,5)$ and $(5,-1)$.
Projecting onto $u$ returns $-1$ and $5$.

```json
{
  "where": ["nonlinear",["line",1,4],
    ["equations",["conic",0,1,0,0,0,-5]],["project",1,0,0]],
  "ask": "all"
}
```

Use `["nonlinear",level,["equations",row,…],query,…]`. For $z=mu+v$,
`["line",m,t]` sets $z=t$ and `["split",m,b,c]` sets $z^2+bz=c$.
Every `["conic",a,b,c,d,e,f]` requires $au^2+buv+cv^2+du+ev=f$.
The level and rows must evaluate to integers or the system yields no results.

| Query | Result |
|---|---|
| `["project",a,b,c]` | Values of $au+bv+c$ with rational coefficients |
| `["pairs"]` | Number of distinct ordered pairs |
| `["infinite"]` | 1 for infinitely many pairs, otherwise 0 |
| `["contains",u,v]` | 1 if this integer pair satisfies every equation, otherwise 0 |

An infinite system contributes only indicators. Invalid query arguments
drop that query. The [eight rational questions](#exact-rational-values)
act on distinct defined results. For example, projecting both pairs above
onto $u+v$ gives one value, while `pairs` returns 2.

The CLI accepts 1–8 rows, up to 16 queries and 127 scalar nodes in
total at depth up to 12. Reduced projections allow 8,192 bits per
numerator and denominator. Replay the [family](../examples/nonlinear.json)
with `problema family examples/nonlinear.json` or add `--symbolic` to
check all integer parameter values.

## Rational equations with denominator restrictions

Solve $x/(x-1)=2/(x-1)^2$. Clearing denominators gives
$(x-1)(x-2)(x+1)=0$. Both quotients exclude $1$, leaving $-1$ and $2$.

```json
{
  "where": ["equations",
    ["rational",
      ["over",["values",0,1],["values",-1,1]],
      ["over",["values",2],["values",1,-2,1]]]
  ],
  "ask": "all"
}
```

Use `["equations",query,…]`. Each query has the form
`[kind,["over",A,B],["over",C,D]]` for $A/B=C/D$ in one variable.
Each polynomial is `["values",c0,c1,…]` in ascending powers with exact
rational terms. An empty column represents zero. An undefined coefficient
drops the query. A zero denominator excludes the point even if a common
factor cancels.

| Kind | Result |
|---|---|
| `rational` | All rational solutions when finite |
| `integral` | All integer solutions when finite |
| `infinite` | 1 for infinitely many solutions in either domain, 0 otherwise |

Infinite solution sets contribute no list. For example, $(x^2-1)/(x-1)=x+1$
returns 1 under `infinite`. An identically zero denominator leaves no solutions.
All eight [rational questions](#exact-rational-values) act on the distinct
defined results across queries. The [example](../examples/equations.json)
varies the right numerator to give zero, one and two solutions.

The CLI allows eight queries, 17 coefficients per polynomial, 640 coefficient
products across both cross products and all queries, and 127 scalar nodes
of depth at most 12. The input coefficient denominators in each defined
equation must have a least common multiple of at most 2,048 bits. Concrete
lists share 256 divisor trials and 1,024 coefficient visits under the
[polynomial root limits](#rational-and-integer-polynomial-roots), counting
the residual and both original denominators for each candidate.

## Triangular polynomial systems

Solve $x^3=x$, $y^2=xy$ and $xy=1$ over the rationals. The solutions
$(1,1)$ and $(-1,-1)$ give two values of $x+2y$, namely $3$ and $-3$.

```json
{
  "where": ["polysys",
    ["triangular",["monic",0,-1,0],["monic",0,["sparse",["term",-1,1]]]],
    ["zeros",["sparse",["term",1,1,1],["term",-1,0,0]]],
    ["sparse",["term",1,1,0],["term",2,0,1]]
  ],
  "ask": "all"
}
```

Use `["polysys",["triangular",row,…],["zeros",P,…],image]`.
Each `["monic",c0,…,c(d-1)]` introduces the next coordinate $t$ and
imposes $t^d+\sum_{j=0}^{d-1} c_j t^j=0$. Each coefficient is a
[rational term](#exact-rational-values) or a polynomial
`["sparse",["term",a,e1,…,ek],…]` summing $a x_1^{e_1}\cdots x_k^{e_k}$.
Include one nonnegative literal exponent per earlier coordinate.
The extra equations under `zeros` and the image use all coordinates.
Every extra equation must vanish. With no rows there is one empty tuple.

All eight questions concern distinct image values. An undefined scalar in
the system gives no results. The [example](../examples/polysys.json) solves
$x^2=n$ and $y^2=x$ for an integer parameter.

The CLI allows 12 rows, degrees 1–16 with product at most 64, eight extra
equations, 1–32 terms per sparse polynomial and term degree at most 32.
Scalar depth is at most 12 with 127 scalar nodes in total. Concrete runs
allow 1,024 term evaluations and 8,192 bits per reduced numerator,
denominator and estimated coordinate power. Nonlinear rows share the
[polynomial root](#rational-and-integer-polynomial-roots) budgets of 256
divisor trials and 1,024 coefficient visits across all substitutions.

## Plane constructions and triangle similarity

What is the squared distance between the two possible third vertices
when a unit right triangle is copied onto the segment from $(2,2)$ to $(2,5)$?

```json
{
  "where": ["plane",
    ["distancesquared",
      ["direct",["triangle",["xy",0,0],["xy",1,0],["xy",0,1]],["xy",2,2],["xy",2,5]],
      ["opposite",["triangle",["xy",0,0],["xy",1,0],["xy",0,1]],["xy",2,2],["xy",2,5]]]
  ],
  "ask": "unique"
}
```

The two images are $(-1,2)$ and $(5,2)$. Their squared distance is $36$.

Use `["plane",query,…]` with all eight [rational questions](#exact-rational-values).
Write ordered triangles $T,U$ as `["triangle",A,B,C]`. Each point may be
`["xy",x,y]` with rational terms or another construction.

| Construction | Result |
| --- | --- |
| `["direct",T,P,Q]`, `["opposite",T,P,Q]` | Send $A,B$ to $P,Q$ and return the image of $C$, preserving or reversing orientation. Both segments must have positive length. |
| `["reflect",X,A,B]` | Reflection of $X$ across the line through distinct points $A,B$ |
| `["circumcenter",T]` | Unique point equidistant from all three vertices |

Read `["abscissa",P]`, `["ordinate",P]` or `["distancesquared",P,Q]`.
The queries `["congruent",T,U]` and `["similar",T,U]` return 1 for a match
in the given order and 0 otherwise. Both allow reflection and repeated
vertices. `["scalesquared",T,U]` returns the unique squared scale from $T$
to $U$. Two singletons are congruent and similar with no unique scale.
Undefined inputs or constructions omit only affected results.

The [example](../examples/plane.json) varies the target segment. The JSON
client accepts 32 queries, 256 scalar expression nodes in total and
three nested constructions per path. Individual terms allow depth 12
and 127 nodes. Concrete point coordinates in common denominator form
and reduced results have an 8,192-bit limit per integer.

## Exact quadratic radicals

For $u=1+\sqrt2$, the conjugate product is $-1$ and the coefficient
of $\sqrt2$ in $u^3$ is 5. The value of $u$ itself is irrational, so
the two rational answers are $-1$ and 5.

```json
{
  "where": ["radicals",2,
    ["value",["surd",1,1]],
    ["value",["mul",["surd",1,1],["conjugate",["surd",1,1]]]],
    ["coefficient",["power",["surd",1,1],3]]
  ],
  "ask": "all"
}
```

Use `["radicals",d,query,…]` with one shared rational radicand.
A negative or undefined $d$ gives no results. Write `["surd",a,b]` for
$a+bT$ with $T^2=d$. The inputs $d,a,b$ are rational expressions.
Combine terms with `["add",u,v]`, `["sub",u,v]`, `["mul",u,v]`,
`["conjugate",u]` (replace $T$ by $-T$) or `["power",u,k]`.

| Query on $u=a+bT$ | Result |
|---|---|
| `["sign",u]` or `["compare",u,v]` | Sign of $u$ or $u-v$ at $T=\sqrt d$, as $-1,0,1$ |
| `["value",u]` | $a+b\sqrt d$ if rational |
| `["constant",u]` or `["coefficient",u]` | $a$ or $b$ in the formal basis, even for square $d$ |
| `["trace",u]` or `["norm",u]` | $2a$ or $a^2-b^2d$ |

Undefined coefficients omit the affected query, even under a zeroth
power. All eight [rational questions](#exact-rational-values) apply to
the distinct defined results. Run
`problema family examples/radicals.json --symbolic` for the
[parameterized example](../examples/radicals.json).

The CLI permits 32 queries, radical depth 10, scalar depth 12 and fixed
integer exponents from 0 to 64. Count the scalar nodes of $d,a,b$
at each surd, at most 127 per surd and 384 overall after charging
each powered subtree $\max(1,k)$ times. Reduced result numerators
and denominators may each use up to 8,192 bits.

## Real polynomial and rational inequalities

Solve $(z-2)^2(z-5)/(z-2)^2 \le 0$ for real $z\ge2$. The denominator
excludes 2. The solution interval $(2,5]$ has infimum 2, no least element
and greatest element 5. The query results are `[[2,1],[5,1]]`.

```json
{
  "where": ["signs",
    ["nonpositive",1,["roots",["root",2,2],["root",5,1]],["roots",["root",2,2]]],
    ["infimum",["atleast",2]], ["least",["atleast",2]], ["greatest",["atleast",2]]
  ],
  "ask": "all"
}
```

Use `["signs",P,query,…]`. A predicate `[test,c,N,D]` tests the sign of
$cN(z)/D(z)$. Use `positive`, `negative`, `nonnegative`, `nonpositive`,
`zero` or `nonzero`. Each product `["roots",["root",r,n],…]` multiplies
factors $(z-r)^n$. The empty product is 1. A denominator zero makes
the atomic test false before cancellation. Supply rational terms for
$c,r$ and fixed integer multiplicities from 1 to $10^{30}$.

Build regions with `["line"]`, `["at",r]`, `["above",r]`, `["below",r]`,
`["atleast",r]` and `["atmost",r]`. Both $P$ and each region $Q$ allow
all predicates, binary `and` and `or`, and unary `not` (set complement).

- `["possible",Q]` and `["every",Q]` give 1 when $P$ holds somewhere
  or everywhere in $Q$, respectively, and 0 otherwise.
- `["infimum",Q]` and `["supremum",Q]` return finite bounds of $P\cap Q$
  when they exist. `["least",Q]` and `["greatest",Q]` require attainment.

An undefined scalar in $P$ omits all results. One in $Q$ omits that query.
All eight [rational questions](#exact-rational-values) apply to the distinct
defined results. Run `problema family examples/signs.json --symbolic`
to check the [endpoint example](../examples/signs.json) for all integers.

The CLI allows 16 queries and 127 predicate and rational expression nodes
combined. Predicate depth is at most 8 and scalar depth at most 12.
For each query count $k$ root factors and point or ray tests in $P$ and $Q$
together, including repeats. The sum of $(1+k)^2$ over queries is at most 512.

## Piecewise and absolute-value equations

Solve $2|x-1|=3$ over the real line. The two roots are $-1/2$ and $5/2$.

```json
{
  "where": ["piecewise",0,0,["knots",["absolute",2,1]],["roots",3]],
  "ask": "all"
}
```

Use `["piecewise",a,b,["knots",term,…],query,…]`. Start with $ax+b$ and add
each term. `["absolute",w,c]` adds $w|x-c|$. `["bend",l,c,r]` adds
$l(x-c)$ to the left of $c$ and $r(x-c)$ to the right, with value zero at
$c$. All scalar inputs are [rational expressions](#exact-rational-values).
The distinct centers cut the line into closed cells, including the two
outer rays. With no knots the only cell is the whole line.

Each query takes a level $t$ and describes solutions of $f(x)=t$.

| Query | Result |
|---|---|
| `["roots",t]` | All roots if there are finitely many. No values for an infinite level set |
| `["points",t]` | Roots on nonconstant cells, including shared endpoints |
| `["starts",t]`, `["ends",t]` | Finite left or right endpoints of cells identically equal to $t$ |
| `["flat",t]` | 1 if infinitely many roots exist, otherwise 0 |
| `["lefttail",t]`, `["righttail",t]` | 1 if the level extends to negative or positive infinity respectively, otherwise 0 |

For $|x-2|+|x+2|=4$, the solution is $[-2,2]$. Here `flat` gives 1,
`starts` gives $-2$ and `ends` gives $2$. Redundant knots still split
flat cells. Undefined coefficients or centers suppress the whole result.
An undefined level skips only its query. All eight questions act on
distinct returned rationals. A count of endpoints measures endpoints,
even when the solution set is infinite.

Run `problema family examples/piecewise.json` or add `--symbolic` for the
all-integer proof. The CLI allows 16 knots, 32 queries and at most 64
pairs of a query and a potential cell, counting one more cell than
the number of knots. Scalar depth is at most 12 with 127 nodes across
the expression. Returned numerators and denominators allow 8,192 bits.

## Triangle lengths and angles

The rays from the origin to $(1,1)$ and $(-1,7)$ have lengths $\sqrt2$
and $\sqrt{50}$. Their product is 10, so the sine and cosine are rational.
This returns $4/5$, $3/5$ and $16/25$. The two irrational side lengths
contribute no values.

```json
{
  "where": ["triangles",
    ["triangle",["xy",0,0],["xy",1,1],["xy",-1,7]],
    ["side",1], ["side",2], ["sine",0], ["cosine",0], ["spread",0]
  ],
  "ask": "all"
}
```

Use `["triangles",["triangle",A,B,C],query,…]`. Each vertex is
`["xy",x,y]` with rational expressions. A missing coordinate makes every
measurement undefined. The fixed index $i$ is 0 for $A$, 1 for $B$ or 2 for $C$.

| Query | Measurement |
|---|---|
| `["side",i]`, `["quadrance",i]` | Length of the opposite side and its square |
| `["sine",i]`, `["cosine",i]`, `["tangent",i]`, `["cotangent",i]` | Interior angle ratios at vertex $i$ |
| `["spread",i]`, `["cosinesquared",i]` | Squared sine and squared cosine |
| `["altitude",i]`, `["altitudesquared",i]` | Distance to the opposite line and its square |
| `["area"]`, `["signedarea"]` | Unsigned area and oriented area, positive counterclockwise |
| `["circumradius"]`, `["circumradiussquared"]` | Radius of the unique circumcircle and its square |

Two nonzero rays determine an angle, including zero and straight angles.
A right angle has no tangent. Collinear rays have no cotangent.
An altitude needs distinct base points. A circumcircle needs noncollinear
vertices. Each query contributes its exact rational value when defined.
The [family](../examples/triangles.json) exercises all eight questions.
The client accepts 64 queries, depth 12 and 127 arithmetic nodes across
the coordinates. Reduced result integers are limited to 8,192 bits.

## Trigonometric identities on the rational unit circle

Does $\cos(x-y)=\cos x\cos y+\sin x\sin y$ for every permitted pair
of angles? The answer is `[1,1]`, the rational number one.

```json
{
  "where": ["trigpoly",2,["cos",1,-1],
    ["identity",["add",["mul",["cos",1,0],["cos",0,1]],
                       ["mul",["sin",1,0],["sin",0,1]]]]
  ],
  "ask": "unique"
}
```

In `["trigpoly",d,P,query,…]`, each angle independently ranges over all
rational pairs $(c,s)$ with $c^2+s^2=1$. The pair gives its cosine and
sine. Use `["cos",k₁,…,k_d]` or `["sin",k₁,…,k_d]` for the angle
$\sum_i k_i x_i$. An empty sum is zero. Combine these expressions and
[rational terms](#exact-rational-values) with binary `add`, `sub`, `mul`,
unary `neg` and `["pow",P,m]`. Division is available within scalars.
The language uses circle coordinates throughout. It has no radian inputs,
angle intervals or tangent.

| Query | Result |
| --- | --- |
| `["identity",Q]` | 1 if $P=Q$ everywhere, 0 otherwise |
| `["offset",Q]` | Constant $P-Q$ if it exists |
| `["evaluate",["circle",c₁,s₁],…]` | $P$ at one rational unit point per angle |

All eight questions apply to distinct defined results. An undefined scalar
invalidates its expression, including a zeroth power. Otherwise power zero
gives one. An undefined source gives no results. A missing offset, an invalid
point or an undefined query argument omits that query. The [symbolic
example](../examples/trigpoly.json) compares $n+\sin^2 x$ with $1-\cos^2 x$.

The CLI requires fixed $d$ from 0 to 8, integer frequencies of magnitude
at most $10^{30}$ and fixed powers from 0 to 32. It allows 64 queries,
expression depth 10 and 256 expression and scalar nodes. Each scalar allows
depth 12 and 127 nodes. Before cancellation it allows 32 signed frequencies
per stage, 512 frequency products and an 8,192-bit estimate for coefficients,
comparisons and evaluations. Evaluation requires every resulting frequency
component to have magnitude at most 40. The sum of their absolute values
across evaluations cannot exceed 4,096. Verification may exhaust its budget.

## Periodic sine and cosine equations

Find the points in $[0,1)$ turns where the first and second sine harmonics
agree and the cosine equals its value at one sixth of a turn.

```json
{
  "where": ["rotations",["rightopen",0,1],
    ["eq",["sin",2,0],["sin",1,0]],
    ["eq",["cos",1,0],["cos",0,["div",1,6]]]
  ],
  "ask": "all"
}
```

The first equation gives $0,1/6,1/2,5/6$. The second leaves $1/6,5/6$.

Use `["rotations",interval,equation,…]`. The interval is `["closed",l,r]`
for $[l,r]$, `["open",l,r]` for $(l,r)$, `["leftopen",l,r]` for $(l,r]$
or `["rightopen",l,r]` for $[l,r)$. Each `["eq",u,v]` compares two sides
of the form `["sin",a,b]` or `["cos",a,b]` at $ax+b$ turns. A zero rate
gives a constant. The first pair of rates must be integer literals of
different absolute values. All other inputs are [rational expressions](#exact-rational-values).
An undefined scalar or reversed interval leaves no solutions. The eight
questions apply to distinct rational solutions.

Run `problema family examples/rotations.json --symbolic` to verify the
[example](../examples/rotations.json) for all integers. The CLI allows 1–16
equations and 127 scalar nodes in total, with depth at most 12. Concrete
requests allow 64 integer phases across the two branches of the first
equation, counted before removing shared roots or open endpoints.
The phase count times the number of equations must be at most 256.

## Function limits

At 1, the left branch $(x^2-1)/(x-1)$ tends to 2 and the right
branch $3-x$ tends to 2. The unique two-sided limit is 2 even though
the quotient has a hole at 1.

```json
{
  "where": ["approach",
    ["limit",1,["over",["values",-1,0,1],["values",-1,1]],["values",3,-1]]
  ],
  "ask": "unique"
}
```

Use `["approach",query,…]`. Each query has the form `["limit",a,f]`
or `["limit",a,left,right]`. Replace `limit` with `leftlimit` or
`rightlimit` to use only that side. A single formula applies on both
sides. Use `["values",c0,c1,…]` for $c_0+c_1x+\cdots$ and
`["over",p,q]` for a quotient of two such polynomials. An empty
`values` list represents zero. Points and coefficients accept
[rational expressions](#exact-rational-values).

All eight questions use the distinct finite limits on the rational line.
Undefined points or required coefficients, identically zero denominators
and poles give no result. A jump gives no two-sided limit. The unused
side of a one-sided query may be undefined.

The CLI allows 32 queries and 17 entries per polynomial. Across the
queries, scalar expressions share 127 nodes with depth at most 12.
For each list of length $m$, let $d=\max(0,m-1)$. The product of $d$
and the point expression's node count is at most 48. The sum of
$md/2$ over all lists is at most 512. Each reduced result has at most
8,192 bits per component. See the [example family](../examples/approach.json).

## Polynomial derivatives and strict local extrema

Where does $(2t-1)^4$ have a strict local minimum? Save this as
`minimum.json` and run `problema generate minimum.json --require-coverage`.

```json
{
  "where": ["derivatives",["values",1,-8,24,-32,16],["minima"]],
  "ask": "unique"
}
```

The answer is `[1,2]`. At $t=1/2$ the first three derivatives vanish.
The positive fourth derivative gives a strict local minimum.

Write `["derivatives",["values",c0,c1,...],query,...]` for
$P(t)=c_0+c_1t+\cdots$ over the rationals. An empty coefficient list
means zero. Coefficients and query arguments other than the order accept
rational terms. An undefined coefficient excludes the whole polynomial.
An undefined query argument excludes just its query.

| Query | Result |
| --- | --- |
| `["differentiate",k,a]` | $P^{(k)}(a)$, with order zero giving $P(a)$ |
| `["tangent",a,b]` | $P(a)+P'(a)(b-a)$ |
| `["stationary"]` | All rational zeros of $P'$. A constant gives no finite list |
| `["minima"]`, `["maxima"]` | All rational strict local minimum or maximum locations |
| `["minvalues"]`, `["maxvalues"]` | Values of $P$ at those locations |

The eight questions apply to the distinct defined results.
Run `problema family examples/derivatives.json` to vary $t^3-3nt$.
Add `--symbolic` to prove the [family](../examples/derivatives.json)
for every integer $n$.

The CLI accepts up to 17 coefficients and 16 queries, fixed orders
0 through 32 and 127 rational term nodes at depth up to 12.
Stationary and extremum queries share the polynomial root search
limits of 256 divisor trials and 1,024 evaluation terms.
Computed fractions allow 8,192 bits per component.

## Polynomial integrals

The integral of $x^2$ from $-1$ to $2$ is $3$. Subtracting the values of
$5+x^3/3$ at the same endpoints gives the same answer, so the result is
unique.

```json
{
  "where": ["integrals",
    ["integral",-1,2,["values",0,0,1]],
    ["sub",["primitive",5,2,["values",0,0,1]],["primitive",5,-1,["values",0,0,1]]]
  ],
  "ask": "unique"
}
```

Use `["integrals",q,…]` with any of the eight
[rational questions](#exact-rational-values). Answers range over distinct
defined results. Write $P(x)=c_0+c_1x+\cdots$ as `p = ["values",c0,c1,…]`.
An empty coefficient list represents zero.

| Query | Value |
|---|---|
| `["integral",a,b,p]` | Signed integral of $P$ from $a$ to $b$ |
| `["primitive",c,t,p]` | $c+\int_0^t P(x)\,dx$, the antiderivative with value $c$ at zero |
| `["add",q,r]`, `["sub",q,r]` | Sum or difference of two queries |

Reversing the endpoints negates the integral. Endpoints, constants and
coefficients take rational expressions. They must all be defined, even
on a point interval. Run `problema family examples/integrals.json --symbolic`
to check the [example family](../examples/integrals.json) for every integer $n$.

The CLI allows 32 queries, 32 coefficients per polynomial, query depth 8,
scalar depth 12 and 127 query and scalar nodes in total. For each polynomial
the coefficient count times the combined node count of its two scalar
arguments must be at most 192. Reduced sums and differences allow 8,192
bits each for numerator and denominator. The [Lean proof](../Problema/Integral.lean)
covers every finite degree and arbitrary rational intervals.

## Sequence limits and infinite sums

The alternating geometric series with first term 3 and ratio $-1/2$
sums to 2. The telescoping differences $4/(i+2)^2-4/(i+3)^2$ add 1.
The unique result is $3$.

```json
{
  "where": ["convergence",
    ["infinitesum",["mode",3,["div",-1,2]],["telescope",4,2,2]]
  ],
  "ask": "unique"
}
```

Use `["convergence",query,…]`. Each query adds its terms pointwise from
index $i=0$. An empty list of terms denotes the zero sequence.

| Query | Permitted terms |
|---|---|
| `["limit",term,…]` | `["mode",a,q]` for $a q^i$ and `["reciprocal",a,b,k]` for $a/(i+b)^k$ |
| `["infinitesum",term,…]` | `["mode",a,q]` and `["telescope",a,b,k]` for $a/(i+b)^k-a/(i+1+b)^k$ |
| `["converges",query]` | Either query above. Returns 1 for convergence and 0 for divergence |

Take $0^0=1$. Equal ratios combine before the convergence test.
A divergent limit or sum contributes no value. Undefined scalars and
$b\le 0$ suppress the affected query, including a test. All eight
[rational questions](#exact-rational-values) apply to the distinct
defined results. [The example](../examples/convergence.json) compares
the limit of $1+(n/2)^i$ with the sum of $(n/2)^i$.

The CLI accepts up to 32 queries with up to 16 terms each. The exponent $k$
is a fixed integer from 1 through 16. Rational expressions for $a,b,q$
allow depth 12 and 80 nodes in total, counting each node of $b$ with
weight $k$. Reduced accumulators allow 8,192 bits per component.

## Finite groups

Parity maps the cyclic group of order four onto the group of order two.
The kernel consists of the labels $0$ and $2$.

```json
{
  "where": ["finitegroups",
    ["cayley",["row",0,1,2,3],["row",1,2,3,0],["row",2,3,0,1],["row",3,0,1,2]],
    ["kernel",["cayley",["row",0,1],["row",1,0]],["map",0,1,0,1]]
  ],
  "ask": "all"
}
```

Use `["finitegroups",G,query,…]`. Each table `["cayley",["row",i,…],…]`
has $k$ rows of $k$ fixed labels from $0$ through $k-1$. Row $x$, column
$y$ gives $xy$. The checker finds the identity. Only `["isgroup"]`
contributes a result when the source fails the group axioms.

| Query | Result |
| --- | --- |
| `["isgroup"]`, `["abelian"]` | Group and commutativity tests, respectively |
| `["identity"]`, `["center"]` | Identity label or all central labels |
| `["subgroup",A]` | Whether the listed elements form a subgroup |
| `["generated",A]`, `["generatedsize",A]` | All labels in the subgroup generated by $A$, or its order |
| `["homomorphism",H,F]` | Whether the map from $G$ to $H$ preserves products |
| `["kernel",H,F]`, `["image",H,F]` | Source labels sent to the identity, or target labels attained |

Use `A = ["elements",q,…]` and `F = ["map",q,…]` with one map entry per
source label in order. Repeated generators have no effect. The empty
list generates the identity subgroup. Each $q$ is a rational expression
that must evaluate to a label in the relevant table. An invalid label
or a target that fails the group axioms omits that query. Kernels and
images also require a homomorphism.

Tests yield $1$ for true and $0$ for false. All eight
[rational questions](#exact-rational-values) apply to the distinct
defined results. The CLI allows 0–8 rows per table, up to 8 queries and
up to 8 labels per element list. Rational entries share 127 nodes with
depth at most 12. Verify [the cyclic example](../examples/finitegroups.json)
for every integer generator label with
`problema family examples/finitegroups.json --symbolic`.

## Finite rings and quotients

In the ring of residues modulo four, take the quotient by $\{0,2\}$.
Both classes solve $x^2=x+2$. Their least labels are 0 and 1.

```json
{
  "where": ["rings",
    ["ring",0,1,
      ["addition",["row",0,1,2,3],["row",1,2,3,0],["row",2,3,0,1],["row",3,0,1,2]],
      ["multiplication",["row",0,0,0,0],["row",0,1,2,3],["row",0,2,0,2],["row",0,3,2,1]]],
    ["subset",0,2],
    ["roots",["times",["indeterminate"],["indeterminate"]],["plus",["indeterminate"],["label",2]]]
  ],
  "ask": "all"
}
```

Use `["rings",["ring",z,e,A,M],["subset",i,…],query,…]`. Labels run
from $0$ to $N-1$. Supply the zero and identity labels $z,e$ and square
tables `["addition",row,…]` and `["multiplication",row,…]`. In each
`["row",v,…]`, the row index is the left operand and the column index
is the right operand. These indices, table entries and subset labels
are fixed integers. Repeated subset labels have no effect.

| Query | Result |
|---|---|
| `["isring"]` | 1 for an associative ring with identity, otherwise 0 |
| `["ideal"]` | 1 for a ring with a two-sided ideal as given, otherwise 0 |
| `["order"]` | Number of quotient classes |
| `["coset",t]` | Every label in the class of $t$ |
| `["units"]` | Least label of each invertible class |
| `["roots",p,q]` | Least label of each class satisfying $p(x)=q(x)$ |

The last four queries require both checks to pass. The zero ring and
whole ideal are allowed. Build expressions from `["indeterminate"]`,
`["label",t]`, `["plus",p,q]` and `["times",p,q]`. Multiplication need
not commute. Each $t$ is a [rational expression](#exact-rational-values)
that must evaluate to a label. A missing, nonintegral or out-of-range
label skips that query. The eight questions use distinct results.

Run `problema family examples/rings.json --symbolic` for all integer
parameters. The CLI allows $1\le N\le8$, at most $N$ subset entries,
16 queries and 127 combined ring and rational expression nodes. Maximum
depth is 8 for ring expressions and 12 for each rational expression.

## Finite fields and extensions

In the field of four elements, labels 2 and 3 stand for $t$ and $t+1$
with $t^2=t+1$. Lift the unit of the two-element field and divide by $t$.

```json
{"where":["extensions",
  ["field",4,
    ["plus",0,1,2,3,1,0,3,2,2,3,0,1,3,2,1,0],
    ["times",0,0,0,0,0,1,2,3,0,2,3,1,0,3,1,2]],
  ["value",["fdiv",
    ["lift",["field",2,["plus",0,1,1,0],["times",0,0,0,1]],["map",0,1],1],
    2]]],"ask":"unique"}
```

The answer is label 3, since $t(t+1)=1$.
`["field",n,["plus",...],["times",...]]` lists both tables in row-major
order on labels 0 through $n-1$, with identities 0 and 1.
After the ambient field, give up to 16 queries.

- `["isfield"]`, `["subfield",["points",...]]` and
  `["embedding",F,["map",...]]` return 1 for true and 0 for false.
  A map lists the image in the ambient field of each element of $F$ in label order.
- `["value",e]` accepts rational label expressions and binary
  `fadd`, `fsub`, `fmul` and `fdiv`. Use `["lift",F,["map",...],e]` to
  evaluate $e$ in $F$ and apply the checked embedding. A failed lift,
  a zero denominator or a missing, fractional or out-of-range label
  leaves the expression undefined.

Invalid ambient fields make every test false and every value undefined.
All eight questions concern distinct defined rational labels and indicators.
The ordering is on labels. Field sizes are fixed integers from 2 through 8.
Tables, maps and point lists use fixed labels. Point lists allow up to
8 entries and ignore duplicates. The sum of cubed sizes across all field
occurrences may reach 640. Value expressions allow 127 nodes in total and
depth 12, including rational terms.

## Ordinary differential equations

Solve $y'''=6$ with $y(-1)=-1$, $y(1)=1$ and $y''(1/2)=3$.
The unique polynomial is $y(t)=t^3$. Its value at 2, slope at 2 and
integral from 2 back to 0 give `[[8,1],[12,1],[-4,1]]`.

```json
{
  "where": ["ode", ["values",6],
    ["conditions",["ends",-1,-1,1,1],["pin",["div",1,2],3]],
    ["differentiate",0,2], ["differentiate",1,2], ["integral",2,0]
  ],
  "ask": "all"
}
```

Use `["ode",["values",c0,c1,…],["conditions",block,…],query,…]`.
Read the blocks from left to right, starting with $f=y$.

| Block | Required values | Next function |
|---|---|---|
| `["pin",a,u]` | $f(a)=u$ | $f'$ |
| `["ends",a,u,b,v]` | $f(a)=u$ and $f(b)=v$ with $a\ne b$ | $f''$ |

The final function must equal $c_0+c_1t+\cdots$, or zero for `["values"]`.
Repeated pins at one point give ordinary initial data. Query
`["differentiate",k,t]` for $y^{(k)}(t)$, including $k=0$, or
`["integral",a,b]` for the signed integral of $y$.
All eight [rational questions](#exact-rational-values) concern distinct
defined observations. Undefined coefficients or conditions and coincident
points within an `ends` block give no observations. An undefined query
operand drops only its own result.

The CLI permits differential order 1–12, up to 17 coefficients and 16
queries. Only $k$ needs a fixed integer literal from 0 to 32. The other
scalars accept rational expressions of depth at most 12 and 127 nodes
in total. For each point, its node count times the sum of differential
order and coefficient count must be at most 192. Reduced candidate
calculations allow 8,192 bits per numerator and denominator.

Run `problema family examples/ode.json --symbolic` to check the
[endpoint example](../examples/ode.json) for all integers.

If $y$ also appears on the right-hand side, use a
[system of differential equations](#systems-of-differential-equations).

## Polynomial transport

What are the value and both partial derivatives of the polynomial solution
of $u_t+2t u_x=2$ with $u(x,0)=2x^2$ at $(3,1)$? Save this as
`transport.json` and run `problema generate transport.json --require-coverage`.

```json
{
  "where": ["pde",
    ["transport",["values",0,2],["values",2]],
    ["initial",0,["values",0,0,2]],
    ["value",3,1], ["partialx",3,1], ["partialt",3,1]
  ],
  "ask": "all"
}
```

The solution is $u(x,t)=2(x-t^2)^2+2t$. The answer is
`[[10,1],[8,1],[-14,1]]`. The two slopes satisfy $-14+2\cdot8=2$.

Write `["pde",["transport",v,q],["initial",a,p],query,...]` for
$u_t+v(t)u_x=q(t)$ on $\mathbb Q^2$ with $u(x,a)=p(x)$. Each polynomial
uses `["values",c0,c1,...]` in ascending powers. An empty list means zero.
The queries `["value",x,t]`, `["partialx",x,t]` and `["partialt",x,t]`
return $u$, $u_x$ and $u_t$ at $(x,t)$. Coefficients, trace time and
coordinates accept rational terms. Undefined equation or initial data
exclude all results. An undefined coordinate excludes only that query.

All eight questions apply to distinct defined observations. Run
`problema family examples/pde.json --symbolic` to certify the
[parameterized example](../examples/pde.json) for every integer $n$.
The CLI accepts 17 coefficients per polynomial, 16 observations and
127 rational term nodes at depth up to 12. Concrete arithmetic checks
reduced numerators and denominators against an 8,192-bit limit.

Other equations in time and space, such as the heat equation, are
[systems of differential equations](#systems-of-differential-equations).

## Systems of differential equations

The Lorenz equations are nonlinear, and no formula is known for their
solutions. The derivatives at the start are still exact fractions. This
problem asks for the third ones at $(1,1,1)$.

```json
{
  "where": ["evolution",
    ["system", ["start",0],
      ["equation", ["d","x","t"], ["mul",10,["sub","y","x"]], ["initial",1]],
      ["equation", ["d","y","t"], ["sub",["mul","x",["sub",28,"z"]],"y"], ["initial",1]],
      ["equation", ["d","z","t"], ["sub",["mul","x","y"],["mul",["div",8,3],"z"]], ["initial",1]]],
    ["at", ["d","x",["t",3]], ["d","y",["t",3]], ["d","z",["t",3]]]
  ],
  "ask": "all"
}
```

The answer is `[[-8530,3],[63125,9],[4171,27]]`.

For a partial differential equation, name the space variables and choose a
point. The heat equation in the plane turns $x^2y^2$ into
$x^2y^2+2t(x^2+y^2)+4t^2$, so $u=10$ and $u_t=14$ at $(1,2)$ and $t=1/2$.

```json
{
  "where": ["evolution",
    ["system", ["start",0], ["space","x","y"],
      ["equation", ["d","u","t"], ["add",["d","u","x","x"],["d","u","y","y"]],
        ["initial", ["mul",["pow","x",2],["pow","y",2]]]]],
    ["at", ["t",["div",1,2]], ["point",1,2], "u", ["d","u","t"]]
  ],
  "ask": "all"
}
```

| Part | Meaning |
|---|---|
| `["start",a]` | The initial time |
| `["space","x",...]` | The space variables, at most three. Leave it out for ordinary differential equations |
| `["equation",["d","u",["t",k]],P,["initial",p,...]]` | $\partial_t^k u=P$. The $k$ initial expressions are $u,u_t,\ldots$ at time $a$, as polynomials in space |
| `["at",["t",b],["point",c,...],e,...]` | Observe each expression $e$ at time $b$ and point $c$. Without `["t",b]` the time is $a$ |

`["d","u","t","x","x"]` is $u_{txx}$, and `["t",3]` stands for three
derivatives in time. Expressions combine these derivatives, the unknowns,
`"t"`, the space variables and rational constants with `add`, `sub`, `mul`,
`neg` and `pow`. A right side can use space derivatives of any order. Its time
derivatives must be lower than the one that the equation for that unknown gives.
Names have up to 16 letters and digits. The name `t` is taken.

**What an answer means.** The equations fix every coefficient of the power
series around the chosen point. Exactly one series solves the system, and every
smooth solution has the same derivatives there at time $a$. An answer doesn't
claim that a smooth solution exists or how long it lasts.

At any other time the values are reported only when every unknown is a
polynomial in $t$ of degree less than its order plus 16. The solution of
$y'=y$ has no result at time 1, since $e$ is not rational. The engine never
reports a truncated series.

Sines, exponentials and quotients enter as further unknowns. For the pendulum
$\theta''=-\sin\theta$ add $s=\sin\theta$ and $c=\cos\theta$ with $s'=c\theta'$ and
$c'=-s\theta'$.

An undefined start or constant in the system removes every result. An
undefined time or coordinate removes its `at` group, and an undefined
observation only itself. All eight [rational questions](#exact-rational-values)
apply. Run `problema family examples/evolution.json --symbolic` to certify a
[steepening wave](../examples/evolution.json) $u_t+uu_x=0$ for every integer slope.

The CLI accepts eight unknowns, orders up to 8, powers up to 16, eight `at`
groups and 16 observations with up to 32 derivatives in time and 16 in space.
A problem can have 256 expression nodes and numbers of 8,192 bits. A work
estimate declines systems that would take too long to check. Nonlinear systems in several space
variables reach it first.

## Continuity and uniform convergence

On $[0,1]$, $t^k$ converges pointwise. Its limit jumps at 1, so convergence
is not uniform. Multiplication by $1-t$ removes the jump. The three
tests give $1,0,1$ and the distinct answers are $0$ and $1$.

```json
{
  "where": ["continuity",
    ["pointwise",0,1,["values",1]],
    ["uniformly",0,1,["values",1]],
    ["uniformly",0,1,["values",1,-1]]
  ],
  "ask": "all"
}
```

Use `["continuity",query,…]`. All points, coefficients and values use
[rational expressions](#exact-rational-values). Polynomials use
`["values",c0,c1,…]` in ascending powers, with an empty list for zero.

| Query | Result |
|---|---|
| `["extendat",a,f]` | Unique assignment at $a$ making $f$ continuous there, if one exists |
| `["continuousat",a,z,f]` | Test continuity after assigning $z$ at $a$ |
| `["pointwise",a,b,p,q]` | Test pointwise convergence of $q(t)+p(t)t^k$ on $[a,b]\cap\mathbb Q$ |
| `["uniformly",a,b,p,q]` | Test uniform convergence of the same sequence |
| `["pointvalue",a,b,p,q,t]` | Limit at $t$ if pointwise convergence holds on the whole interval |
| `["uniformvalue",a,b,p,q,t]` | Limit at $t$ if uniform convergence holds on the whole interval |

Each $f$ is a polynomial or `["over",p,q]` for two polynomials. Replace
$f$ with two formulas for separate left and right branches. In the two
convergence tests, omitting $q$ means zero. Tests return 1 or 0.
Undefined scalars, reversed intervals and evaluations outside the
interval contribute no value. All eight questions use distinct defined
results. See the [example family](../examples/continuity.json).

The CLI allows 32 queries, 17 coefficients per polynomial and 127
scalar nodes of depth at most 12 across queries. For a list of length
$m$, let $d=\max(0,m-1)$. Sum $md/2$ per branch polynomial and $d$
per sequence polynomial, up to 512. Multiply $d$ by the scalar node
count of $a$ for branches and $p$, or of $t$ for evaluated $q$.
Each product is at most 48. Reduced results and sequence evaluation
accumulators allow 8,192 bits per component.

## Compactness on the rational line

The sequence $1/k$ together with zero is compact. The open balls
$(-1/2,1/2)$ and $(3/4,5/4)$ cover zero and every term except $1/2$.
The unique gap is $1/2$.

```json
{
  "where": ["compactness",
    ["tails",["tail",0,1],["point",0]],
    ["gaps",["ball",0,["div",1,2]],["ball",1,["div",1,4]]]
  ],
  "ask": "unique"
}
```

Use `["compactness",["tails",component,…],query,…]`. The set is the
union of all components in the usual metric on $\mathbb Q$.
A `["point",x]` contributes $x$. A `["tail",a,b]` contributes
$a+b/k$ for every positive integer $k$. Add `["point",a]` to include
its limit explicitly. Another component can also supply that limit.

| Query | Result |
|---|---|
| `["iscompact"]` | 1 if the union is compact, 0 otherwise |
| `["missinglimits"]` | All points in the closure absent from the union |
| `["covers",ball,…]` | 1 if every point of the union lies in at least one ball, 0 otherwise |
| `["gaps",ball,…]` | Each uncovered point component and the first uncovered value of each tail in increasing $k$ |

A `["ball",c,r]` contains $y$ when $|y-c|<r$. Nonpositive radii
give empty balls. Undefined component data suppress the whole result.
An undefined ball suppresses only its query. All eight
[rational questions](#exact-rational-values) apply to the distinct
defined results. [The example](../examples/compactness.json) combines
missing limits with first uncovered values.

The CLI allows 12 components, 12 queries, 8 balls per query and
64 rational expression nodes in total at depth at most 12.
Let $t$ be the component count rounded up to at least one.
The product of $t$ and the query count must be at most 64.
Each compactness or missing-limit query costs $t^2$ units and
each query with $m$ balls costs $t(m+1)^2$, with 256 units in total.
Reduced gap coordinates allow 8,192 bits per numerator and denominator.

## Finite measures and simple integrals

The generators separate $0$ and $1$ but keep $2$ and $3$ in the same
atom. The function takes the same value at both points, so it is
measurable. Its integral is $-2(1/2)+(1/3)(1)+1(2+0)=4/3$.

```json
{
  "where": ["measure",
    ["space",4,["points",0,1],["points",1,2,3]],
    ["weights",["div",1,2],1,2,0],
    ["integrate",["values",-2,["div",1,3],1,1]]
  ],
  "ask": "unique"
}
```

Use `["measure",["space",k,A,…],["weights",w,…],query,…]`. Each
`A = ["points",i,…]` lists a set of zero-based point indices. The sets
generate a sigma algebra. Two points belong to the same atom exactly
when they occur in the same generators. Repetitions have no effect.
With no generators the only events are the empty set and the whole space.

Supply one rational term per point in each weight or function column
`F = ["values",v,…]`. A negative or undefined weight invalidates all
results. Weights can sum to zero and are never normalized. An undefined
function value omits its query, even at a point of weight zero.

| Query | Result |
| --- | --- |
| `["event",A]` | 1 if $A$ is a union of atoms, 0 otherwise |
| `["mass",A]` | Sum of weights in $A$ if it is an event, otherwise omitted |
| `["inner",A]`, `["outer",A]` | Largest mass of an event inside $A$, smallest mass of an event covering $A$ |
| `["atom",i]` | Mass of the atom containing point $i$ |
| `["measurable",F]` | 1 if $F$ is constant on each atom, 0 otherwise |
| `["integrate",F]` | Signed integral of a measurable function, otherwise omitted |

All eight [rational questions](#exact-rational-values) apply to the distinct
defined results. Run `problema family examples/measure.json --symbolic`
to verify the [two integrals](../examples/measure.json) for every integer weight.

The CLI accepts 0–32 points, at most 32 generators, 32 indices per set and
16 queries. Counts and indices are fixed literals. Rational terms share
127 nodes with depth at most 12. For $G=1+\sum_A(1+|A|)$ over the generator
lists, the work limit is 131,072 units. An atom query costs $kG$. A set
or function query with $m$ listed entries costs $k^2(G+m+1)$. Repetitions
count toward these limits.

## Inductive definitions and induction proofs

Atom 0 is a fact. It proves 1, and together they prove 2. Atom 3 only
depends on itself and has no finite proof. The answer is $1$.

```json
{
  "where": ["induction",
    ["rules",4,
      ["rule",2,["premises",0,1]],
      ["rule",1,["premises",0]],
      ["rule",0,["premises"]],
      ["rule",3,["premises",3]]],
    ["proof",2,["steps",0,1,2]]],
  "ask": "unique"
}
```

Use `["induction",["rules",k,rule,…],query,…]`. Atoms $0,\ldots,k-1$
can encode tuples of several mutually inductive predicates. Each
`["rule",x,["premises",a,…],g]` derives $x$ once every listed premise
holds. Omit the guard $g$ to enable the rule unconditionally. A supplied
guard must be defined and positive to enable the rule. Empty premises give
base cases. Start from no atoms and apply rules until no new atom follows.

| Query | Result |
| --- | --- |
| `["members"]`, `["size"]` | Derived indices in ascending order, or their number |
| `["project",V]` | Labels of the derived atoms |
| `["derivable",x]` | Whether $x$ has a finite derivation |
| `["proof",x,["steps",a,…]]` | Whether every step follows from earlier steps and $x$ occurs |
| `["invariant",P]` | Whether every derived atom belongs to $P$ |
| `["closed",P]` | Whether every rule enabled with premises in $P$ concludes in $P$ |
| `["fixed",P]` | Whether the set of such conclusions equals $P$ |

Use `["atoms",a,…]` or `["positive",V]` for $P$. Supply one rational
expression per atom in `V = ["values",v,…]`. Positive selects indices with
a defined positive value. Tests give 1 or 0. The eight
[rational questions](#exact-rational-values) apply to the distinct
defined results. Run `problema family examples/induction.json --symbolic`
to check the [guarded chain](../examples/induction.json) for all integers.

The CLI uses fixed counts and indices. It accepts up to 64 atoms, 64
rules, 64 entries per list, 16 queries and 128 potential results.
Rational terms share 127 nodes with depth at most 12. For the work
limit, count rules, premise occurrences and guard nodes together as $W$.
Count one scan per atom, one per closed or invariant query, one per atom
per fixed query and one per proof step as $S$. Let $L$ be the largest of
1, the atom count and the lengths of atom sets and proof lists. Require
$W\le384$ and $WSL\le524288$.

## Generating and proving Horn implications

Which assumptions suffice to prove atom 4? Atoms 0 and 1 together yield
3, which implies 4. Atom 2 also implies 4 on its own. The two minimal
sets have codes 3 and 4.

```json
{
  "where": ["conjectures",5,
    ["theory",["horn",1,3,0,1],["horn",1,4,3],["horn",1,4,2]],
    ["explain",["given",0,1,2],4]],
  "ask": "all"
}
```

Use `["conjectures",k,["theory",clause,…],query,…]`. Atoms are fixed
indices from 0 through $k-1$. A clause `["horn",w,a,b,…]` concludes $a$
when all listed premises hold. An empty body gives a fact. The rational
term $w$ enables the clause exactly when defined and positive.

Write $H$ as `["given",i,…]`. Set codes sum $2^i$ over distinct members.
The empty set has code 0.

| Query | Results |
|---|---|
| `["explain",H,g]` | Codes of all inclusion-minimal subsets of $H$ implying $g$ |
| `["theorems",H]` | All atoms implied by $H$, including the assumptions |
| `["follows",H,g]` | 1 if $H$ implies $g$, otherwise 0 |
| `["height",H,g]` | Least proof height if provable. Assumptions have height 0, facts 1, and other rules add 1 to the maximum premise height |
| `["refute",H,g]` | Code of the least model containing $H$ and omitting $g$, if one exists |

All eight questions use distinct defined results. The CLI allows 64 atoms,
64 clauses, 16 queries, 256 premise and assumption entries combined, and
seven entries per explanation pool. Guards allow 127 nodes in total and
depth 12. The search and output budgets below apply even to symbolic
input.

For $c$ clauses and $b$ premise entries, the search budget is
$(k+1)(1+c+b)S\le131072$. Compute $S$ by summing one per query, replacing that
charge by $k+1$ for `height` and $(p+1)2^p$ for `explain` with $p$
pool entries. Up to 128 result slots are available. Charge $k$ for
`theorems`, $2^p$ for `explain` and one otherwise. Run
`problema family examples/conjectures.json --symbolic` to verify the
[parameterized example](../examples/conjectures.json).

## Single-variable integer constraints

| Form | Meaning at integer x |
|---|---|
| `["free"]` | Every x |
| `["le",a,b]` | a times x is at most b |
| `["and",p,q]` | Both constraints hold |
| `["or",p,q]` | Either constraint holds, including both |
| `["not",p]` | p fails at x |
| `["except",p,q]` | p holds and q fails at x |
| `["move",k,p]` | p holds at x − k |
| `["reflect",p]` | p holds at −x |
| `["square",n]` | x² equals n. This form stands alone. |
| `["quadratic",a,b,c]` | ax² + bx + c = 0. This form stands alone. |
| `["power",m,n]` | x raised to the integer exponent m equals n. This form stands alone. |

Use `one`, `unique`, `all`, `min`, `max`, `count`, `classify`, or
`{"ask":"prove-le","bound":b}`. The last asks for proof that every solution is
at most b. The four classes are empty, singleton, bounded with several elements,
and unbounded. For `all`, use a finite `["set", ...]` or an inclusive
`["span",lo,hi]` with `null` for a missing endpoint. Duplicates have set semantics.

### Integer unions and exclusions

```sh
problema family examples/unions.json
problema family examples/unions.json --symbolic
```

[The example](../examples/unions.json) asks all eight questions about the
integers from 0 through $n$ except 1. At $n=3$ the complete answer is
`["union",["span",0,0],["span",2,3]]`. There are three solutions. The minimum
is 0 and the maximum is 3. The bound $x≤1$ fails at 3. At $n=1$ the only
solution is 0. For every negative $n$ the set is empty and the bound holds
vacuously. The symbolic command proves the decisions for every integer $n$.

Nest `or`, `not` and `except` with `le`, `free`, `and`, `move` and `reflect`.
For example, `["or",["le",1,-2],["le",-1,-2]]` describes the two rays
$x≤-2$ and $x≥2$. Neither extremum exists. For an `all` answer, use
`["union",["span",null,-2],["span",2,null]]`. A missing endpoint extends
a span indefinitely. Overlapping and adjacent spans merge, so solutions
count once. The proof checks endpoints and gaps without listing the
integers between them. The JSON constraint limit remains 63 nodes and
depth 12. The nonlinear equations in the table are separate forms.

### Integer quadratics

```sh
problema family examples/quadratics.json
problema family examples/quadratics.json --symbolic
```

[The example](../examples/quadratics.json) asks all eight questions about
$2x^2-4x+n=0$. At $n=2$ the repeated root 1 counts once. At $n=0$
the complete answer is $\{0,2\}$. The claim $x≤1$ fails at 2.
At $n=3$ there is no solution. The bound then holds vacuously, and
the coverage certificate reports the empty set.

All three coefficients and the bound can be independent integer parameters.
If $a=0$, the solver handles linear and constant equations, including the
identity with infinitely many solutions. For a genuine quadratic it checks
at most two candidates, even when the roots are far apart. For example,
`["quadratic",-6,4,2]` has exactly one integer root, 1. Its other root
is $-1/3$. The [typed example](../examples/Compositions.lean) composes a
quadratic with a shift and a derived coordinate.

### Exact integer powers

```sh
problema family examples/powers.json
problema family examples/powers.json --symbolic
```

[The fourth-root grid](../examples/powers.json) distinguishes no integer
root, one root at zero, and two signed roots. The upper bound 1 is false
for 16 because 2 is a root. Both the exponent and target can be independent
integer parameters. The controlled wording uses `pow($x, m)`.

| Form | Complete solution set |
| --- | --- |
| `["power",3,-27]` | −3 |
| `["power",4,16]` | −2 and 2 |
| `["power",0,1]` | Every integer, including zero |
| `["power",-3,-1]` | −1 |
| `["power",-2,0]` | Empty |

We use the integer convention $x^0=1$ even at zero. For negative $m$,
solve $x^{|m|}n=1$. This excludes a zero base and avoids rounding.
The magnitude bound reduces the search to at most two signed candidates
for any nonzero exponent. For example, an exponent of $10^{30}$ allows
only bases 0 and ±1 at the public target sizes.

### Input limits

JSON input is bounded to 64 KiB per file, source integers of magnitude at most
10³⁰, 63 expression nodes, depth 12, 32 explicit set entries and 512 rows per grid
with at most eight parameters. These are interface limits. Lean definitions allow
other response types, domains and propositions. Add a new question by specifying
its promises and response condition before writing a generator. Never allow a
submitted JSON string to supply a Lean command.
