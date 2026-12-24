# Problema reference

Commands, question types, exit codes and input limits.

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md)

## Commands

Every command reads JSON files and prints its report. `problema COMMAND --help` lists the options of one command.

| Command | What it does | Options |
| --- | --- | --- |
| `generate PROBLEM` | Produce a verified answer or a checked refutation | `--require-coverage` |
| `verify PROBLEM [BUNDLE]` | Check a submission against an independently supplied problem | `--only`, `--intent`, `--require-coverage`, `--emit` |
| `language FILE` | Print the controlled statement, or read one back to JSON | `--parse` |
| `cover PROBLEM` | Check which branches and named probes are reachable | `--probes`, `--require-all`, `--emit` |
| `compare LEFT RIGHT` | Certify an assignment on which two readings differ | `--emit` |
| `family TEMPLATE` | Certify every row of a grid, or prove a family for all integers | `--symbolic`, `--check`, `--emit`, `--require-coverage` |
| `manifest FILE` | Export a declaration without solving it | `--family`, `--series`, `--count`, `--start`, `--formula`, `--parts`, `--answer` |
| `synthesize FORMULA` | Construct and certify a problem from a counting formula | |
| `reformulate PROBLEM` | Compare certified solution strategies | `--runs`, `--baseline` |
| `compress REQUEST` | Prove shared continuation counts and recover optimal paths | `--check`, `--emit` |
| `history REQUEST` | Design histories, completions and exact step budgets | `--check`, `--emit` |
| `relate REQUEST` | Generate matched problems, exact boundaries and transfers | `--check`, `--emit` |
| `orbits REQUEST` | Synthesize inductive invariants, repetition proofs or delayed descents | `--check`, `--emit` |
| `dependencies REQUEST` | Reduce a recurrence to smaller instances of itself | `--next`, `--check`, `--emit` |
| `collatz REQUEST` | Certify a Collatz descent partition or a uniform exception bound | `--check`, `--emit` |
| `measure` | Replay the coverage standard | `--check`, `--write`, `--json`, `--summary` |

`--check FILE` replays an earlier report against the request before anything is released. `--emit FILE` writes the checked Lean source to a new path, and only on success. `--only` accepts `all`, `fidelity`, `coverage`, `coherence` or `validity`.

## Question types

The `ask` field decides what a correct answer is.

| `ask` | A correct answer is |
| --- | --- |
| `one` | Any solution |
| `unique` | The solution, with proof that there is no other |
| `all` | The complete list or a description of the whole set |
| `count` | How many solutions there are |
| `min`, `max` | A solution that attains the extreme value of the objective |
| `classify` | The size class of the solution set |
| `prove` | A proof that the claim holds for every assignment |

For a single integer or rational value, `prove-le` with a `bound` asks for a proof that no solution exceeds it.

## Judgments

A full check reports each of these separately. [What each one establishes](guide.md) is explained at the top of the guide.

| Judgment | Refuted when |
| --- | --- |
| Fidelity | The formal question and the wording disagree |
| Coverage | It reports `inhabited` with a witness, or `empty` with a proof that no assignment exists |
| Coherence | The question promises something false, such as uniqueness |
| Validity | The answer does not meet the question's condition |

## Exit codes

| Code | Meaning |
| --- | --- |
| `0` | Every requested check was verified |
| `2` | A refutation was proved |
| `1` | Verification did not complete, so the question stays open |

## Input limits

| Input | Limit |
| --- | --- |
| File size | 64 KiB |
| Integers in the source | Magnitude at most 10³⁰ |
| Expression | 63 nodes, depth 12 |
| Explicit set | 32 entries |
| Grid | 512 rows, eight parameters |

Families state their own limits beside each example in the [guide](guide.md#find-a-task). The [coverage register](coverage.md) records what lies beyond them.

## Rust API

The [library](../src/lib.rs) takes the same JSON objects as the commands. Read files with `read` or `parse_json`, which reject duplicate keys and oversized data. `generate` and `verify` return checked results, and `refuted()` tells an answer from a refutation. For families, `expand` returns questions only, `certify` checks a grid and `prove` proves the universal statement. The guide has a [complete program](guide.md#run).
