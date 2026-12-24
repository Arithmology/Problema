# Certified reformulation

A verification starts with the public question. The solver may change
coordinates only if it can recover every original solution exactly once.
That distinction matters for counting. A graph may have many topological
orders, and permuting identical letters can produce the same word.

## One schedule, eight questions

```sh
problema family examples/reformulation/roles.json --require-coverage
problema generate examples/reformulation/weighted.json
```

[Four days](roles.json) need two shifts per team. Choose the two days
assigned to A. Assign every remaining day to B. The reduced `count`
question in the certificate specifies the feasible set. The original
question still supplies its cost or claim.

| Question | Certified result |
| --- | --- |
| `one` | A works days 1 and 2, B works days 3 and 4 |
| `unique` | Refuted by the exact count |
| `all` | `{"image":["choose",4,2]}` with the inverse above |
| `count` | 6 |
| `min` | −2 |
| `max` | 7 |
| `classify` | Bounded, more than one |
| `prove` | Four assignments in every schedule. A separate three-assignment claim has a counterexample. |

The [64-day version](weighted.json) has 1,832,624,140,942,590,534 schedules.
On day $i$ (starting at zero), A costs $i$ and B costs $63-i$.
A works the first 32 days for a total schedule cost of **992**.
At a threshold of −1, each chosen option attains its adjusted minimum.
Changing `ask` to `max` reverses the schedule and gives **3,040**.
Both optima can be checked using 64 comparisons of adjusted costs.

## Five worked problems

These are exact counts of labeled objects. The first three files reproduce
the original [benchmark inputs](../../standard/benchmarks.json). Each still
exceeds the unchanged decision diagram budget. They also serve as regression
tests for the new route.

| Decision | Simpler question | Answer |
| --- | --- | ---: |
| [Sequence eight distinct jobs](eight-symbols.json) | Which slot gets the next job? | 40,320 |
| [Partially assign seven workers to seven jobs](larger-assignments.json) | Is the first worker idle or assigned? | 130,922 |
| [Design a cycle-free dependency graph on five tasks](larger-acyclic.json) | Which tasks have no incoming edges? | 29,281 |
| [Balance two shifts over 64 days](../balanced.json) | Which 32 days are on shift A? | 1,832,624,140,942,590,534 |
| [Run a pilot at 20 of 40 sites](choose.json) | Include the next site or skip it? | 137,846,528,820 |

### Sequencing

Place each job into a free slot. There are $8! = 40{,}320$ possibilities.
For indistinguishable copies, choose all positions for each label together.
With quotas $q_i$ on $n$ positions the answer is $n!/\prod_i q_i!$.
There are no hidden labels on repeated copies.

### Staffing

Let $M(m,n)$ be the partial matchings of $m$ workers and $n$ jobs, including
the empty matching. The first worker is either idle or takes one of $n$
jobs. The two cases cannot overlap.

$$M(m,n)=M(m-1,n)+nM(m-1,n-1),\qquad M(0,n)=M(m,0)=1.$$

Independently, picking $k$ workers, $k$ jobs and a pairing gives
$\sum_k \binom{7}{k}^2 k! = 130{,}922$. The row cap of one is implied by
matching. Tightening it to zero changes the feasible set and blocks this rule.

### Dependency networks

Every nonempty finite directed acyclic graph has a source. If $s$ given
vertices are sources, the remaining graph is acyclic and each of the
$s(n-s)$ outgoing edges can be chosen independently. Count the union over
possible sources by inclusion-exclusion, starting with $D(0)=1$.

$$D(n)=\sum_{s=1}^n(-1)^{s+1}\binom ns 2^{s(n-s)}D(n-s).$$

This gives $1,1,3,25,543,29281$ for zero through five vertices. The Lean
proof instead partitions graphs by their first source. The outdegree cap
of four follows from the absence of self-loops. Smaller caps may matter.

### Schedules and pilot sites

Choose the positions marked A. Filling the complement with B is the
inverse. This halves the schedule representation from 128 to 64 bits.
The schedule and the pilot now share one subset theorem. Partitioning
subsets by membership of the next item gives Pascal's recurrence.
The answers are $\binom{64}{32}$ and $\binom{40}{20}$ respectively.

## Two larger instances

These use the same proofs and the same CLI limits. Reproduce them from
the two formulas below.

```sh
printf '%s\n' '["interleave",[8,8,8,8]]' > deal.json
printf '%s\n' '["acyclic",11]' > tasks.json
problema synthesize deal.json
problema synthesize tasks.json
```

- **Deal 32 distinct cards to four named players.** Choose eight cards
  for each player in turn. Order within a hand is irrelevant. The answer
  is $32!/(8!)^4 = 99{,}561{,}092{,}450{,}391{,}000$.
- **Count possible dependency graphs on 11 labeled tasks.** A loop is
  already a cycle. Even after excluding loops there are $2^{110}$ possible
  edge sets. The source recurrence gives
  $D(11)=31{,}603{,}459{,}396{,}418{,}917{,}607{,}425$. The $2^{110}$ figure
  describes the search space. Elapsed times require a separate measurement.

## Generate a problem in reverse

The [design](product.json) starts with four independent choices. Balance
two shifts across eight days, match seven workers to seven jobs, choose a
five-task dependency graph and order six separate inspections. The four
decisions have no shared constraints. The engine builds a 126-bit problem,
recovers the product from it, and certifies

$$\binom84 M(7,7)D(5)6! = 193{,}209{,}764{,}932{,}800.$$

The schedule becomes a subset. The row bounds disappear by proof. Each
permutation becomes a list of unit quotas. These are counts of the original
choices, with no extra multiplicity from the encoding.

From the repository root, after [installation](../../README.md#install),
run the following commands. Use an exact JSON integer reader for large answers.

```sh
problema synthesize examples/reformulation/product.json > solution.json
jq '.problem' solution.json > problem.json
problema verify problem.json solution.json --emit Product.lean
problema generate examples/reformulation/larger-acyclic.json
problema reformulate examples/balanced.json --baseline --runs 3 > comparison.json
```

For a new design, use one of the following expressions or combine two or
more in a flat `["product",[...]]`. All dimensions and quotas are nonnegative
integers. The [existing input limits](../../docs/guide.md#finite-sets-and-relations)
still apply.

| Formula | Generated constraint |
| --- | --- |
| `["choose",n,k]` | Choose $k\leq n$ of $n$ members, using a binary schedule when it fits |
| `["interleave",[2,1,2]]` | Arrange a nonempty list of symbol quotas, using a permutation for all ones |
| `["matching",m,n]` | Partial bipartite matching with a redundant row bound when a row exists |
| `["acyclic",n]` | Directed acyclic graph with a redundant outdegree bound when a vertex exists |

## Reading a comparison

`generate` tries the smaller layout first. `reformulate` runs each applicable
specialized method and optionally the original diagram method on exactly
the same input. It accepts 1, 3, 5 or 7 runs per method. Each successful
run includes independent proof replay. Ties compare by cost. Different witnesses
and complete sets are checked against the same original question.
Any disagreement, changed certificate
on repetition, or verification error stops the comparison.

- `routes` records the steps, reduced question, formula and individual times
  in nanoseconds. `proposal_ns` includes validation and candidate construction.
  `total_ns` also includes proof generation, Lean and Nanoda. CLI startup,
  discovery of applicable routes, report formatting and disk output are excluded.
- `lean_bytes` counts UTF-8 bytes submitted for checking, including the import
  header. It excludes the shared library and export-only axiom print commands.
  `certificate_bytes` counts compact JSON including provenance.
- `fastest` is the complete certificate with lowest median total time among
  the methods that returned a result. A declined baseline records a search
  limit. It provides no timing ratio.
- The ordinary certificate contains the reduced question in
  `validity[1].reduced` or `refutation[1].reduced` when a counting rule was
  used. `provenance.axioms.counted` records the dependencies of the theorem
  checking both cardinalities. See the [proof contract](../../docs/specification.md#certified-counting-reformulations).
