# Problema

Problema helps mathematicians and developers turn one specification into a family of mathematical questions with answers or refutations checked by Lean and Nanoda.

## Why Problema?

A solver can find a root of $x^2 = 9$. If you ask for **every** root, you also
need evidence that the list is complete. If you ask for **the unique** root,
the question itself makes a false promise.

Problema checks the wording against the formal question, tests whether the
givens can hold, and proves the question's promises and the answer's correctness
separately. You can repeat those checks for a grid of inputs or prove a result
for every integer value of a parameter.

All [66 catalog families](COVERAGE.md) support eight question types within
[their stated mathematical scopes](standard/README.md#typed-proofs).
The [guide](GUIDE.md) gives runnable specifications and CLI limits.
Problema doesn't interpret free-form prose or solve arbitrary Lean goals.
A failed search leaves the question open.

## Demonstration

[This problem](examples/roots.json) asks for all integer roots of $x^2 = 9$.

```json
{"where":["square",9],"ask":"all"}
```

[This submission](examples/missing.json) lists only 3 and supplies −3 as a
counterexample. The verifier checks the omission.

```console
$ problema verify examples/roots.json examples/missing.json
VERIFIED fidelity / VERIFIED coverage inhabited / VERIFIED coherence / REFUTED validity
```

The question is sound. The answer is incomplete. Exit code `2` means the
refutation was proved.

## Status

**0.1.0 · Pre-release** · Maintained by [Mikko Kotila](https://github.com/mikkokotila)
· [Changelog](CHANGELOG.md) · [Verification runs](https://github.com/Arithmology/Problema/actions/workflows/check.yml)

Linux and macOS are supported with Rust 1.100.0 and Lean 4.37.1.
CI runs on Ubuntu 24.04. The [coverage register](COVERAGE.md) reports which
families have proofs for every typed input and where the CLI reaches its limits.

## Install

You need Git, a C linker, [rustup](https://rustup.rs/) and
[elan](https://github.com/leanprover/elan#installation) on your path.
The checkout pins both toolchains. Use the full [Lean distribution](https://github.com/leanprover/lean4/releases/tag/v4.37.1)
for `leanexport` and `nanoda_bin`.

```sh
git clone https://github.com/Arithmology/Problema.git
cd Problema
lake build
cargo build --locked
export PATH="$PWD/target/debug:$PATH"
```

Run the examples from this trusted checkout. The binary uses its compiled Lean
modules and [Nanoda policy](nanoda.json). Rebuild if you move it.

## Quickstart

Generate a certificate for both roots, then check it against the original problem.

```sh
problema generate examples/roots.json > roots-proof.json
problema verify examples/roots.json roots-proof.json
```

Both commands report the same result.

```text
VERIFIED fidelity / VERIFIED coverage inhabited / VERIFIED coherence + validity
```

The `answer` field in `roots-proof.json` is `["set", -3, 3]`.
Exit code `0` confirms the requested checks. Exit code `1` means verification
didn't complete successfully.

## Usage

Change `ask` to request `one`, `unique`, `all`, `count`, `min`, `max`, `classify`
or `prove`. For a single integer or rational value, ask `prove-le` with a `bound`.

| Task | Command |
| --- | --- |
| Read the question before solving | `problema language examples/roots.json` |
| Export a [mathematical manifest](GUIDE.md#manifest) | `problema manifest examples/sum.json` |
| Check whether the givens have a solution | `problema cover examples/roots.json` |
| Export a proof to a new file | `problema verify examples/roots.json roots-proof.json --emit Roots.lean` |
| Find where two questions differ | `problema compare examples/sum.json examples/diagonal.json` |
| [Invert tests for a confidence set](GUIDE.md#finite-hypothesis-tests-and-confidence-intervals) | `problema family examples/inference.json` |
| [Sum a polynomial over an arithmetic grid](GUIDE.md#finite-sums) | `problema family examples/summation.json` |
| [Intersect lines and certify nearest points](GUIDE.md#coordinate-geometry) | `problema family examples/coordinate.json` |
| [Compute matrix powers and inverses](GUIDE.md#rational-matrices) | `problema family examples/matrices.json` |
| [Test exact multivariate identities](GUIDE.md#multivariate-polynomial-identities) | `problema family examples/polynomial.json` |
| [Design two histories and certify the exact cost limits](GUIDE.md#design-two-histories-together) | `problema history examples/history/powers.json` |
| [Prescribe observations and construct infinite families](GUIDE.md#design-a-history) | `problema history examples/history/tower.json` |
| [Vary one parameter, locate changes and certify transfers](GUIDE.md#design-matched-problems) | `problema relate examples/relate/count.json` |
| [Synthesize ranks, analyze loops and construct delayed descents](GUIDE.md#inductive-proofs-for-repeated-processes) | `problema orbits examples/orbits/late.json` |
| [Count paths, certify extrema and recover a ranked witness](GUIDE.md#compressing-a-search) | `problema compress examples/compression/routing.json` |
| [Discover dependencies and certify remaining cases](GUIDE.md#discovering-dependencies) | `problema dependencies examples/dependencies/binary.json` |
| [Certify Collatz descent and generate follow-up problems](GUIDE.md#collatz-descent) | `problema collatz examples/collatz/start.json` |
| [Jump to a term of an affine recurrence](GUIDE.md#affine-recurrences) | `problema family examples/recurrence.json` |
| [Count words that hit overlapping groups](GUIDE.md#counting-by-inclusion-exclusion) | `problema family examples/counting.json` |
| [Extract generating function coefficients](GUIDE.md#ordinary-generating-functions) | `problema family examples/generating.json` |
| [Find quantiles of mixed distributions](GUIDE.md#discrete-and-continuous-distributions) | `problema family examples/distribution.json` |
| [Check continuity on a finite space](GUIDE.md#finite-topological-spaces) | `problema family examples/topology.json` |
| [Solve a rational linear system](GUIDE.md#rational-linear-systems) | `problema family examples/linsolve.json` |
| [Project onto a rational subspace](GUIDE.md#rational-subspaces) | `problema family examples/subspaces.json` |
| [Diagonalize a rational 2 × 2 matrix](GUIDE.md#rational-eigenvalues-and-diagonalization) | `problema family examples/spectrum.json` |
| [Divide polynomials and check multiplicities](GUIDE.md#polynomial-factors) | `problema family examples/factors.json` |
| [Find all rational or integer roots](GUIDE.md#rational-and-integer-polynomial-roots) | `problema family examples/polyroots.json` |
| [Count necklaces and bracelets](GUIDE.md#counting-up-to-symmetry) | `problema family examples/symmetry.json` |
| [Find connected components](GUIDE.md#connected-components-of-finite-spaces) | `problema family examples/components.json` |
| [Decide whether two finite spaces are homeomorphic](GUIDE.md#homeomorphisms-of-finite-spaces) | `problema family examples/homeomorphism.json` |
| [Count models of a first-order theory](GUIDE.md#first-order-logic-on-finite-domains) | `problema family examples/quantified.json` |
| [Measure unions and differences of solids](GUIDE.md#axis-aligned-solids) | `problema family examples/solids.json` |
| [Count and index bounded integer tuples](GUIDE.md#integer-tuples-with-a-bounded-sum) | `problema family examples/regions.json` |
| [Eliminate unbounded integer quantifiers](GUIDE.md#quantified-integer-projections) | `problema family examples/projections.json` |
| [Find common divisors and multiples](GUIDE.md#integer-divisibility) | `problema family examples/divisors.json` |
| [Solve coupled conics over integer pairs](GUIDE.md#coupled-nonlinear-integer-equations) | `problema family examples/nonlinear.json` |
| [Solve rational equations while excluding poles](GUIDE.md#rational-equations-with-denominator-restrictions) | `problema family examples/equations.json` |
| [Project solutions of triangular polynomial systems](GUIDE.md#triangular-polynomial-systems) | `problema family examples/polysys.json` |
| [Test triangle similarity and construct circumcenters](GUIDE.md#plane-constructions-and-triangle-similarity) | `problema family examples/plane.json` |
| [Compare quadratic radicals exactly](GUIDE.md#exact-quadratic-radicals) | `problema family examples/radicals.json` |
| [Solve factored real inequalities](GUIDE.md#real-polynomial-and-rational-inequalities) | `problema family examples/signs.json` |
| [Find roots of piecewise affine functions](GUIDE.md#piecewise-and-absolute-value-equations) | `problema family examples/piecewise.json` |
| [Recover triangle lengths and angle ratios](GUIDE.md#triangle-lengths-and-angles) | `problema family examples/triangles.json` |
| [Check a trigonometric identity](GUIDE.md#trigonometric-identities-on-the-rational-unit-circle) | `problema family examples/trigpoly.json` |
| [Solve periodic sine and cosine equations](GUIDE.md#periodic-sine-and-cosine-equations) | `problema family examples/rotations.json` |
| [Compare one-sided function limits](GUIDE.md#function-limits) | `problema family examples/approach.json` |
| [Differentiate polynomials and find strict extrema](GUIDE.md#polynomial-derivatives-and-strict-local-extrema) | `problema family examples/derivatives.json` |
| [Integrate polynomials exactly](GUIDE.md#polynomial-integrals) | `problema family examples/integrals.json` |
| [Test convergence and sum series](GUIDE.md#sequence-limits-and-infinite-sums) | `problema family examples/convergence.json` |
| [Find generated subgroups and test maps](GUIDE.md#finite-groups) | `problema family examples/finitegroups.json` |
| [Compute in finite quotient rings](GUIDE.md#finite-rings-and-quotients) | `problema family examples/rings.json` |
| [Check finite fields and embeddings](GUIDE.md#finite-fields-and-extensions) | `problema family examples/extensions.json` |
| [Solve polynomial ODEs with mixed boundary data](GUIDE.md#ordinary-differential-equations) | `problema family examples/ode.json` |
| [Recover a transport solution and its partial derivatives](GUIDE.md#polynomial-transport) | `problema family examples/pde.json` |
| [Check continuity and uniform convergence](GUIDE.md#continuity-and-uniform-convergence) | `problema family examples/continuity.json` |
| [Find a missing limit point or the first uncovered term](GUIDE.md#compactness-on-the-rational-line) | `problema family examples/compactness.json` |
| [Compute measurable envelopes and exact integrals](GUIDE.md#finite-measures-and-simple-integrals) | `problema family examples/measure.json` |
| [Verify inductive invariants and derivations](GUIDE.md#inductive-definitions-and-induction-proofs) | `problema family examples/induction.json` |
| [Discover minimal sufficient premises and refute conjectures](GUIDE.md#generating-and-proving-horn-implications) | `problema family examples/conjectures.json` |
| Compute [sampling probabilities and estimation error](GUIDE.md#estimators-and-sampling-distributions) | `problema family examples/estimation.json` |
| Fit [weighted lines and certify residuals](GUIDE.md#weighted-linear-regression) | `problema family examples/regression.json` |
| Compute [expectation, variance and covariance](GUIDE.md#population-moments) | `problema family examples/moments.json` |
| Compute [conditional probabilities and independence](GUIDE.md#finite-probability-events) | `problema family examples/events.json` |
| Recover an unknown quantity from [ratios and rates](GUIDE.md#ratios-proportions-and-rates) | `problema family examples/ratios.json` |
| Compare and simplify [exact rational values](GUIDE.md#exact-rational-values) | `problema family examples/fractions.json` |
| Count ranges with exclusions and prove every parameter case | [Integer unions](GUIDE.md#integer-unions-and-exclusions) · `problema family examples/unions.json --symbolic` |
| Prove [exact powers](GUIDE.md#exact-integer-powers) across a parameter family | `problema family examples/powers.json --symbolic` |
| Solve [integer quadratics](GUIDE.md#integer-quadratics) across all eight questions | `problema family examples/quadratics.json` |
| Check every sample in a grid | `problema family examples/split.json` |
| Prove the same family for every integer parameter | `problema family examples/split.json --symbolic` |
| Compare [certified routes for all eight question types](examples/reformulation/README.md) | `problema reformulate examples/balanced.json --baseline` |
| Generate a problem and proof from a formula | `problema synthesize examples/reformulation/product.json` |
| Replay the coverage register | `problema measure --check` |

[Full user guide](GUIDE.md) · [Rust API](src/lib.rs) · [Mathematical specification](SPECIFICATION.md) · [Examples](examples/)

## Help

- **Questions** — Ask in [GitHub Issues](https://github.com/Arithmology/Problema/issues).
- **Bugs** — [Open an issue](https://github.com/Arithmology/Problema/issues/new) with a minimal input, the command and its output.
- **Security** — [Email the maintainer privately](https://mikkokotila.com/contact/). Keep sensitive details out of issues.

## Contributing

Contributions are welcome. See the [contribution guide](GUIDE.md#contributing)
for examples, regression tests and the checks to run before opening a pull request.

## License

[MIT License](LICENSE) © 2026 Mikko Kotila.

## Citation

If you use Problema in your research, please cite the software as specified in
[CITATION.cff](CITATION.cff).

Kotila, M. Problema (Version 0.1.0) [Computer software]. https://github.com/Arithmology/Problema

```bibtex
@software{Kotila_Problema,
  author = {Kotila, Mikko},
  license = {MIT},
  title = {{Problema}},
  url = {https://github.com/Arithmology/Problema},
  version = {0.1.0}
}
```
