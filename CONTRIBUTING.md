# Contributing to Problema

A small example of the behavior you want to change is the best place to start, whether it is a wrong answer, a question the engine declines or a family it does not cover.

[README](README.md) · [Documentation](docs/README.md) · [Changelog](CHANGELOG.md)

## Report a problem

[Open an issue](https://github.com/Porismo/Problema/issues/new) with a minimal input, the command and its output. Report security issues [privately](https://mikkokotila.com/contact/).

## Propose a change

1. Follow the [installation instructions](README.md#install) and create a branch from the latest `main`.
2. Keep the change focused on one result. Include a regression test. For a new mathematical family, follow the [coverage standard](standard/README.md#adding-a-family). If the set of supported inputs changes, update the examples and the [coverage register](standard/README.md#updating-the-register).
3. Run the [checks](#checks) and note which ones you ran.
4. Open a pull request with a [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) title. Say what changed and how you checked it. Add a line to the [changelog](CHANGELOG.md) if a reader would notice the change.

Merging needs an approval from someone other than the last person to push.

## Checks

```sh
lake build
lake env leanchecker -v Problema
lake env lean -DwarningAsError=true examples/Compositions.lean
lake env lean -DwarningAsError=true tests/Composition.lean
cargo test --locked -- --test-threads=4
cargo run --locked -- measure --check
```

CI runs them once for each pull request, on the merge result, and again on
`main`. It also [compares every published question with Nietslov](docs/guide.md#manifest).

The suite independently rechecks the library, exercises 192 integer cases,
checks every binary Boolean relation and every three-bit truth table with a
free coordinate, compares seven set predicates on 2,048 assignments, checks
three-color counts against direct function enumeration on all 512 directed
graphs on three vertices (loops included), checks reachability, connectivity,
cycles, trees and simple path counts on the same graphs, counts words of length zero
through five over three symbols, compares two interpretations at 131,000
points, checks all 512 triples of events on a three-outcome space against
six equiprobable tickets, compares 729 pairs of columns against directly centered
observations, tests the regression normal equations on the same 729 pairs,
compares five estimators with exhaustive sampling at four sample sizes
and six targets, and attempts to pass invalid certificates. [Fidelity tests](src/tests.rs)
deliberately change bounds, operators, coordinates, question roles, objectives,
claims and the final target. The suite includes a fixture that Lean accepts from an undeclared trust
assumption and Nanoda rejects. The [limit proofs](Problema/Limits.lean) establish
why a general engine must be allowed to leave a question unresolved.

CI also runs [Kani](https://model-checking.github.io/kani/install-guide.html)
on [ten Rust rules](src/limits.rs). It checks the product and batch limits
over machine-sized integers and objective direction over signed 8-bit
coefficients and endpoints. It also checks branch selection over optional
signed 16-bit costs and distinct, in-bounds indices for relation cells on
axes of up to 128 elements. The coloring harness checks the update for
zero or one selected color against each possible 8-bit suffix count.
The diagram harness checks the ordering of both branches before a
direct split. The graph harness checks the full closure routine against
walks of lengths one through three on every three-vertex directed graph.
The capacity harness verifies that each of the 256 possible eight-unit
rows is accepted exactly when the selected positions form an initial segment.
The ranking harness checks that one repair is overflow-safe and gives
the least offset forcing strict descent under the search limits.
These checks cover those functions only.
CI reuses an earlier verdict while the rules and the pinned verifier are unchanged.
Kani is optional for local use of the engine.

```sh
cargo install --locked --version 0.68.0 kani-verifier
cargo kani setup
kani src/limits.rs --output-format terse
```

### Migration baseline

The [frozen implementation](https://github.com/Porismo/Problema/tree/a702ead8d6a2ab3d0606d9b39564316bfc34b402)
supplied 2,119 calls from its tests and examples. Replaying the inputs without
test doubles gave matching JSON values, judgments and rejection decisions.
The comparison included 1,317 proposals, 643 input and wording checks, 96
verification batches, 47 family operations, 12 comparisons and 4 audits.
This is regression evidence. Mathematical acceptance still requires both
proof checkers. The suite retains [all 92 historical rejection fixtures](tests/rejections.jsonl)
and a [prior certificate](tests/roots-proof.json) for replay. Two former size
rejections now require positive proof replay, for 4,097 items counted and
257 rows listed. The remaining 90 must still fail.
