# Problema

Generate a mathematical question and its solutions from one specification.
Every published solution requires three proofs, checked by Lean and Nanoda.

| Obligation | What it establishes |
|---|---|
| Fidelity | The solver's formal question agrees with a separate reading of the controlled statement. |
| Coherence | The question keeps its promises, such as existence or uniqueness. |
| Validity | The submitted answer meets the question's response condition. |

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

The roots certificate records the controlled wording, a normal form, proof rules and witnesses.
The verifier compiles them to theorems about the **original** problem. It checks
the terms with Lean, exports the theorems and their dependencies, then invokes
the independent [Nanoda](https://github.com/ammkrn/nanoda_lib) type checker.
The optional Lean file is written only on success and must be a new path.

### Check the meaning before solving

These commands print the question, recover its public JSON and check fidelity
without an answer. For an independent check, supply wording written or reviewed
separately with `--intent`. The same option works with a full submission.

```sh
python3 language.py examples/sum.json > sum.txt
python3 language.py --parse sum.txt
python3 verify.py examples/sum.json --only fidelity --intent sum.txt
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

For example, $x+y=10$ and $x=y$ each give **11** pairs in this square.
The following command proves that $(0,0)$ satisfies only the second rule.

```sh
python3 compare.py examples/sum.json examples/diagonal.json --emit Difference.lean
```

Compare questions with the same request and variable names and types. The
tool searches for a difference in the domain, rule, objective or claim.
Both translations and the distinguishing assignment must pass both kernels.
An inconclusive search gives no evidence of equivalence.

### Which axioms does a solution use?

Every generated certificate includes `provenance.lean` (version and Git commit)
and `provenance.axioms` (the transitive dependencies of each checked theorem).
For the question asking for **all** integer roots of $x^2=9$, the latter is

```json
{
  "faithful": [],
  "coherent": [],
  "correct": ["Classical.choice", "Quot.sound", "propext"],
  "released": ["Classical.choice", "Quot.sound", "propext"]
}
```

Asking for all roots makes sense even when there are none. The fidelity and
coherence proofs here need no axioms. The other two entries describe this proof of the answer and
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

This prints `VERIFIED fidelity / VERIFIED coherence / REFUTED validity` and exits with code 2.
For a single problem, exit 0 confirms the requested positive judgments, 2 reports
a proved refutation and 1 means unverified. A rejected proof does not establish
a false statement. Use `--only fidelity`, `--only coherence` or `--only validity`
to check one judgment. Only a joint positive check certifies a release.
The verifier reconstructs missing wording and provenance. Regenerate older
certificates that include a provenance report without `faithful`.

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
python3 generate.py examples/colors.json > colors-proof.json
python3 verify.py examples/colors.json colors-proof.json --emit Colors.lean
python3 generate.py examples/dispatch.json
python3 family.py examples/split.json > splits.jsonl
```

[Dispatch](examples/dispatch.json) minimizes cost over a vehicle label, a rush
flag and an integer trip count. [Splits](examples/split.json) uses the same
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

The CLI searches exhaustively. It accepts up to 12 variables and 4,096
candidate assignments, counting empty axes as size one for the work limit.
Each explicit domain and each table has at most 64 entries. Tables have 1–12
columns. Each expression has at most 127 nodes and depth 12. Labels contain
1–32 printable ASCII characters. Variable names are identifiers up to 32
characters. In templates `$name` denotes an integer parameter. Use `count`
when a full listing would exceed 256 answers or the 64 KiB certificate limit.
Resource limits and checker timeouts leave a case unverified.

## Single-variable integer constraints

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

The suite independently rechecks the library, exercises 192 integer cases,
checks every binary Boolean relation, compares two interpretations at 131,000
points and attempts to pass invalid certificates. [Fidelity tests](tests/test_fidelity.py)
deliberately change bounds, operators, coordinates, question roles, objectives,
claims and the final target. The suite includes a fixture that Lean accepts from an undeclared trust
assumption and Nanoda rejects. The [limit proofs](Problema/Limits.lean) establish
why a general engine must be allowed to leave a question unresolved.
