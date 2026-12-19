# Mathematical coverage standard · Edition 1

[Current register](../COVERAGE.md) · [Catalog](catalog.json) · [Workload](benchmarks.json) · [Results](results.json)

**Can the engine generate, solve and certify a class of problems?** This is a
different question from [instance coverage](../SPECIFICATION.md), which asks
whether a particular problem has a feasible assignment.

The catalog is Problema's target list. Edition 1 takes the four initial
classes and the eighteen proposed extensions and divides them into 66 families.
Each family has one permanent identifier and one primary area. The partition
is a project decision. It makes no claim to count all of mathematics or to
weight families by difficulty or use.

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

The executable assessor can award levels 0–3. Levels 4 and 5 are reserved
until the corresponding evidence can be checked. Concretely, for a declared
input set $I$, question set $Q(i)$ and reference meaning $R(i,q)$, level 4
requires a total procedure and a proof for every $i\in I$ and $q\in Q(i)$
that it produces a faithful reading, checked feasibility and a
[resolved outcome](../SPECIFICATION.md#universal-families). Unknown cannot
satisfy that obligation. Level 5 additionally requires closure of $I$ and
transport of those judgments for every allowed transformation sequence,
including multiplicity, objectives and claims where applicable. These
obligations need precise, potentially restricted fragments. Some broad
targets may have [inherent limits](../SPECIFICATION.md#5-why-the-verifier-may-return-unknown).

## Evidence and failure rules

[Benchmarks](benchmarks.json) declare the mathematical input, parameter values,
questions, expected cardinality and which promises should be refuted. These
expectations are specified separately from the solver. A design recipe also
has an independently written target. The runner compares expanded questions
against direct substitution into that target or the plain template.

Edition 1 uses one integer parameter per template. Core templates exercise
`one`, `unique`, `all`, `count`, `min`, `max`, `classify` and `prove`.
For single integers the last role is restricted to upper bounds. New kinds
of mathematics can introduce their own question profiles in a new edition.
Define the profile before measuring the implementation.

1. **Generated** requires an exact match to the public input, including types.
2. **Proposed** requires an answer or a proposed refutation.
3. **Certified** requires full [verification](../verify.py) in Lean and
   Nanoda. Positive results require fidelity, coverage, coherence, validity
   and joint release. Refutations require fidelity, coverage and a checked
   negation of the promise.
4. **Matched** additionally requires the expected feasibility and polarity.
   The runner compares exact counts, classifications and finite listing
   lengths where applicable. Witnesses and tied optima are checked against
   the original contract, so an arbitrary preferred answer cannot disqualify them.

Core and reverse-generation templates also run the [symbolic verifier](../symbolic.py).
All questions require the fidelity, coverage, resolution, verification and
joint coverage theorems. Reverse generation additionally requires the
`designed` theorem. These universal checks have their own denominator.

The JSON rows follow the order of `n` and the columns follow `roles`.
`answer` and `refuted` are matches. `input` and `search` indicate a declined
input or proposal. Only the `probe` tier tolerates those two outcomes.
`wrong-input`, `mismatch`, `timeout` and `unverified` fail the run at any tier.
A stage prefix identifies earlier failures. A failed verification batch
credits no certificates. Failed runs cannot refresh the register.

The [public resource limits](../README.md#finite-domains) apply, including
4,096 finite assignments per batch and 64 KiB per certificate. Verification
uses at most 32 concrete rows per batch and the existing 90-second limit per
replay subprocess. The CI job has a 15-minute budget. Timings depend on the
machine and are excluded from the reproducible snapshots.

## Updating the register

Run from the root of a built checkout.

```sh
python3 measure.py --write
git diff -- COVERAGE.md standard/results.json
python3 measure.py --check
```

Every invocation reruns the workload. Use `--json` for live results or no
arguments for Markdown. CI appends the live table to the job summary and
checks both tracked files byte for byte. A newly solved probe makes the
previous snapshot stale. Include the refreshed files in the same PR.

Change the catalog, question requirements, probes or expected results by
reviewing a new edition. Preserve family identifiers, explain changes in
scope and update the [edition tests](../tests/test_standard.py) explicitly.
A changed denominator starts a new baseline. Never edit earned levels by hand.
