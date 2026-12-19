# Problema

Generate a mathematical question and its solutions from one specification. Check
the question's promises and each answer independently in Lean and Nanoda.

For the same public predicate $x^2=9$ over the integers, changing one field changes
what a correct result means.

| Ask | Question | Checked result |
|---|---|---|
| `one` | Give one root | Either −3 or 3 works |
| `all` | Give every root | {−3, 3} |
| `unique` | Give the unique root | The promise is false. Two roots witness the failure. |
| `max` | Give the largest root | 3, with proof that no larger root exists |

[Mathematical specification and proofs](SPECIFICATION.md) · [Lean core](Problema/Core.lean) · [Examples beyond the CLI](Problema/Examples.lean)

## Run

Use Python 3.10+ and the full [Lean 4.37.1 distribution](https://github.com/leanprover/lean4/releases/tag/v4.37.1)
on Linux or macOS. With elan installed, `lake build` selects the pinned version.
The Python code uses the standard library. Run from a clean, trusted checkout.

```sh
lake build
python3 generate.py examples/roots.json > roots-proof.json
python3 verify.py examples/roots.json roots-proof.json --emit Roots.lean
lake env lean Roots.lean
```

The certificate records a normal form, two proof rules and their witnesses.
The verifier compiles them to theorems about the **original** problem. It checks
the terms with Lean, exports the theorems and their dependencies, then invokes
the independent [Nanoda](https://github.com/ammkrn/nanoda_lib) type checker.
The optional Lean file is written only on success and must be a new path.

### Which axioms does a solution use?

Every generated certificate includes `provenance.lean` (version and Git commit)
and `provenance.axioms` (the transitive dependencies of each checked theorem).
For the question asking for **all** integer roots of $x^2=9$, the latter is

```json
{
  "coherent": [],
  "correct": ["Classical.choice", "Quot.sound", "propext"],
  "released": ["Classical.choice", "Quot.sound", "propext"]
}
```

Asking for all roots makes sense even when there are none. Its coherence proof
needs no axioms. The other two entries describe this proof of the answer and
the joint certificate. Another proof could use fewer axioms. A disproved
promise has a `refuted` entry. A disproved answer has an `incorrect` entry.

The verifier recomputes these lists and rejects any mismatch. The emitted Lean
file includes `#print axioms` for direct inspection. The [foundation proofs](Problema/Foundation.lean)
translate each of [Lean’s three standard mathematical axioms](https://lean-lang.org/doc/reference/latest/Axioms/)
to a Problema contract and back. The translations themselves use zero axioms.

### Check another answer

To try a different correct answer, swap the order of the two roots in the bundle.
To check a proof that the answer {3} omits a root, run

```sh
python3 verify.py examples/roots.json examples/missing.json
```

This prints `VERIFIED coherence / REFUTED validity` and exits with code 2.
For a single problem, exit 0 confirms the requested positive judgments, 2 reports
a proved refutation and 1 means unverified. A rejected proof does not establish
a false statement. Use `--only coherence` or `--only validity` to check a single
judgment independently. Only the default joint positive check certifies a release.

## Generate a family

```sh
python3 family.py examples/family.json > roots.jsonl
python3 family.py examples/intervals.json > intervals.jsonl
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

### Constraint grammar

| Form | Meaning at integer x |
|---|---|
| `["free"]` | Every x |
| `["le",a,b]` | a times x is at most b |
| `["and",p,q]` | Both constraints hold |
| `["move",k,p]` | p holds at x − k |
| `["reflect",p]` | p holds at −x |
| `["square",n]` | x² equals n. This form stands alone. |

Use `one`, `unique`, `all`, `min`, `max`, `count`, `classify`, or
`{"ask":"prove-le","bound":b}`. The last asks for proof that every solution is
at most b. The four classes are empty, singleton, bounded with several elements,
and unbounded. For `all`, use a finite `["set", ...]` or an inclusive
`["span",lo,hi]` with `null` for a missing endpoint. Duplicates have set semantics.

JSON input is bounded to 64 KiB per file, source integers of magnitude at most
10³⁰, 63 expression nodes, depth 12, 32 explicit set entries and 512 rows per grid
with at most eight parameters. These are interface limits. Lean definitions allow
other response types, domains and propositions. Add a new question by specifying
its promises and response condition before writing a generator. Never allow a
submitted JSON string to supply a Lean command.

## Reproduce the checks

```sh
lake build
lake env leanchecker -v Problema
python3 -m unittest discover -s tests -v
```

The suite independently rechecks the library, exercises 192 parameterized cases,
compares two interpretations at 131,000 points and attempts to pass invalid
certificates. It includes a fixture that Lean accepts from an undeclared trust
assumption and Nanoda rejects. The [limit proofs](Problema/Limits.lean) establish
why a general engine must be allowed to leave a question unresolved.
