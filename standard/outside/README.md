# Problems that nobody here wrote

[Coverage standard](../README.md) · [Results](results.jsonl) · [Sampler](sample.py) · [Translator](translate.py) · [Certification](../../src/standard/outside.rs) · [Comparison](compare.py)

Every check of the [coverage standard](../README.md) was written for Problema.
This page tries Problema on questions that were not: DeepMind's
[Mathematics Dataset](https://github.com/google-deepmind/mathematics_dataset),
a generator of school mathematics worded in English, from arithmetic and
algebra to probability.

**Of 1,420 questions, Problema can state 1,208 (85%) and certifies an answer
to 1,172 (83%).** 1,171 of these answers equal the published one and none
differs from it. The remaining question has no single answer, which Problema
proves. For 314 of the 1,172, the answer is joined from several certificates
by a last step that is [not proved](#what-a-certificate-covers-here).

## Result

| | Training | Extrapolation | All | Share |
| --- | ---: | ---: | ---: | ---: |
| Asked | 1,120 | 300 | 1,420 | 100% |
| Stated in Problema's language | 912 | 296 | 1,208 | 85.1% |
| Certified by Lean and Nanoda | 892 | 280 | 1,172 | 82.5% |
| Equal to the published answer | 891 | 280 | 1,171 | 82.5% |
| Different from it | 0 | 0 | 0 | 0% |
| Proved to have no single answer | 1 | 0 | 1 | 0.1% |

Of the 71 modules, 44 are certified completely and seven not at all. The
[last section](#every-module) lists them.

- **Second opinion.** Nietslov solves 871 of the 1,172 certified questions on
  its own, each with the same result. It leaves 278 open, among them every
  linear system and every distribution, and 23 cannot be exported to it.
- **Wider sample.** While the translator was being developed, 7,100 other
  questions went through Problema without proofs. The picture is the same:
  6,051 stated (85.2%), 5,905 answered, none different from the published answer
  and five without a single answer.
- **What this does not show.** The set is school mathematics, and the sample
  draws evenly from its modules. A share of these questions is not a share of
  mathematics. The translated questions use ten forms: exact values,
  distributions, linear systems, polynomials, their roots and derivatives,
  integer systems, divisors, finite domains and finite sets. Nothing here
  tests the others, such as logic, graphs, recurrences or differential
  equations. The translation is part of the test and
  [not part of the proof](#what-a-certificate-covers-here).

## What is missing

248 questions have no certificate. 212 of them cannot be stated, 35 exceed a
limit, and one proof ran out of time.

| Missing | Questions | Detail |
| --- | ---: | --- |
| Primes | 80 | Whether a number is prime, and which primes divide it. No form asks either. The [register](../../docs/coverage.md) did not list the gap until this test found it, and edition 23 lists it under integer divisibility. The numbers have up to 12 digits. |
| One question inside another | 55 | The question uses the solution of a system (37), a derivative (16) or an exponent that must be computed first (2). No form takes the certified answer of another question as its input, and exponents must be written out. |
| Roots and factors of polynomials | 48 | 24 ask for a factorization. All of them split into linear factors, so the rational roots with their multiplicities would be enough, and 14 fit the present root search. The other 24 exceed that search: 22 need more than 256 trial divisors and 2 more than 1,024 evaluation terms. These 2 pass once the common factor of the coefficients is cancelled. |
| Square roots | 20 | 11 divide by a root and 8 need a square factor taken out of one, which the [radicals form](../../docs/guide.md#exact-quadratic-radicals) does not do. The form would do for the last one, but the translator has no rule for it. |
| Fractional powers of a variable | 20 | No form simplifies them. |
| Derivatives in several variables | 13 | The register lists them as missing. |
| Larger expressions | 11 | Eight questions outgrow the limits on size or depth, five of them because every definition is put in place of its name. Three nearest roots lie beyond the 4,096 candidates of a finite question. |
| Faster proofs | 1 | Lean accepts the proof for two equations in three unknown integers after 36 seconds of processor time. On the busy laptop that took longer than the 90 seconds allowed. |

## Badly posed questions

One question has no single answer. It rounds 12.5 to a whole number, and 12 and
13 are equally near. The set expects 13, because it rounds halves away from
zero without saying so. All five in the wider sample are of this kind.

Another 79 questions have a single answer only under a reading that their
wording leaves open. The readings were [fixed beforehand](#unclear-wording).

| Wording | Questions |
| --- | ---: |
| The next or general term of a listed sequence, without a rule | 40 |
| The “common denominator” of two fractions, without “least” | 23 |
| The unknown of an equation that has several roots | 9 |
| The minutes “between” two clock times on either side of midnight | 7 |

## What it showed about Problema

- Finite questions with ten to twelve variables never certified, although the
  guide promises twelve. This came up while the translator was written and is
  [fixed](../../CHANGELOG.md).
- The answers to 314 of the 1,172 certified questions are joined from several
  certificates. [That last step](#what-a-certificate-covers-here) is not proved.
- The 23 questions that cannot be exported are integer systems whose unknowns
  have no finite range. Problema certifies them, but it writes such a system as
  a [manifest](../../docs/guide.md#manifest) only in simple cases, such as one
  equation in two unknowns.

## Method

- **Set.** The generator at commit
  [427f450](https://github.com/google-deepmind/mathematics_dataset/tree/427f45075f84b8b9774950196ad63867ca20ffb3),
  Apache-2.0, used without changes. All 56 modules of its training split and
  all 15 of its extrapolation split take part.
- **Sample.** 20 questions from every module, 1,420 in all, with seed 20261224.
  A pilot of this size took 18 minutes on a busy laptop, which set the number.
- **Translation.** [One script](translate.py) turns the wording into Problema's
  JSON. It has a rule for each phrase and no exceptions for single questions.
  A rule reads notation, puts a definition in place of its name, collects like
  terms and clears denominators. It leaves the arithmetic uncomputed and
  applies no theorem. If no rule fits, or Problema has no form for the
  question, it counts as not stated. The script reads the wordings from a file
  that holds no published answer.
- **Certification.** Each question goes through the engine as it is. Lean
  checks the proof and Nanoda replays it. Some questions need several
  certificates, and all of them must pass.
- **Comparison.** [Another script](compare.py) opens the published answers
  afterwards. Every disagreement and every refuted promise is then inspected by
  hand.
- **Second opinion.** The same questions go to
  [Nietslov](https://github.com/Porismo/Nietslov) as
  [manifests](../../docs/guide.md#manifest), in the build that CI pins. It
  solves them on its own.
- **Corrections.** The translator was developed on other seeds: 11 and 12 with
  1,420 questions each, and 13 with 7,100 questions that were solved without
  proofs. A first start of the full run was stopped while it was still drawing
  its questions, to correct the reason given for some questions that cannot be
  stated. Nothing was changed after the run on this page. An error found later
  is a reason for a new run with a new seed.

### Unclear wording

Some wordings leave something open. These readings are fixed beforehand, and
the results mark the questions they decide.

| Wording | Reading |
| --- | --- |
| What is “next in” a sequence, without a rule | The polynomial of least degree through the listed terms |
| A “common denominator”, without “least” | The least one |
| Minutes “between” two clock times | From the first to the next occurrence of the second |
| “What is x” for an equation with several roots | All rational roots |
| Rounding a number halfway between two multiples | No rule is added, so the promise of one answer is refuted |
| The “closest” of numbers that tie | No single answer |

### What a certificate covers here

A certificate covers the JSON question and its answer. It does not cover the
step from the wording to the JSON, which the comparison tests instead.

Some answers are put together from several certificates, and the last step
happens in the comparison script. A polynomial takes one certificate for each
coefficient, a sorted list one for each rank, a long numeral one for each group
of digits, and the closest number one for each candidate. A probability of
drawing a given number of each letter is the quotient of two certified counts.
If the values to compare come from a system of equations, the sign of their
certified difference decides. The script also reads a digit, a clock time or a
unit from a certified number.

## Every module

Each module contributes 20 questions. Every certified answer equals the
published one, except for the refuted question in
`train/numbers__round_number_composed`.

| Module | Stated | Certified | Not covered |
| --- | ---: | ---: | --- |
| `train/algebra__linear_1d_composed` | 16 | 16 | 3 system inside a question, 1 derivative inside a question |
| `train/algebra__linear_2d_composed` | 13 | 13 | 6 system inside a question, 1 derivative inside a question |
| `train/algebra__polynomial_roots` | 10 | 2 | 10 factoring a polynomial, 4 root divisor search exceeds 256 trials, 2 root divisor search too large, 2 root evaluation exceeds 1024 terms |
| `train/algebra__polynomial_roots_composed` | 7 | 7 | 10 factoring a polynomial, 1 derivative inside a question, 1 system inside a question, 1 computed exponent |
| `train/arithmetic__nearest_integer_root` | 20 | 17 | 3 interval too large |
| `train/arithmetic__simplify_surd` | 0 | 0 | 20 square roots |
| `train/calculus__differentiate` | 7 | 7 | 13 partial derivative |
| `train/calculus__differentiate_composed` | 18 | 18 | 2 system inside a question |
| `train/comparison__closest_composed` | 18 | 18 | 2 system inside a question |
| `train/comparison__pair_composed` | 18 | 17 | 1 system inside a question, 1 derivative inside a question, 1 rational expression too large |
| `train/comparison__sort_composed` | 16 | 16 | 3 system inside a question, 1 derivative inside a question |
| `train/numbers__div_remainder_composed` | 14 | 14 | 4 system inside a question, 2 derivative inside a question |
| `train/numbers__gcd_composed` | 14 | 14 | 6 system inside a question |
| `train/numbers__is_factor_composed` | 19 | 19 | 1 system inside a question |
| `train/numbers__is_prime` | 0 | 0 | 20 primality |
| `train/numbers__is_prime_composed` | 0 | 0 | 20 primality |
| `train/numbers__lcm_composed` | 17 | 16 | 3 system inside a question, 1 lean timed out |
| `train/numbers__list_prime_factors` | 0 | 0 | 20 prime factors |
| `train/numbers__list_prime_factors_composed` | 0 | 0 | 20 prime factors |
| `train/numbers__place_value_composed` | 19 | 17 | 2 finite expression too large, 1 system inside a question |
| `train/numbers__round_number_composed` | 19 | 18 | 1 finite expression too large, 1 derivative inside a question |
| `train/polynomials__add` | 16 | 16 | 2 system inside a question, 2 derivative inside a question |
| `train/polynomials__compose` | 12 | 12 | 6 derivative inside a question, 2 system inside a question |
| `train/polynomials__evaluate_composed` | 19 | 18 | 1 computed exponent, 1 rational expression too large |
| `train/polynomials__expand` | 20 | 17 | 3 polynomial expression too large |
| `train/polynomials__simplify_power` | 0 | 0 | 20 fractional powers |
| `extrapolate/algebra__polynomial_roots_big` | 16 | 0 | 8 root divisor search exceeds 256 trials, 8 root divisor search too large, 4 factoring a polynomial |

All 20 questions are certified in these modules of the training split:
`algebra__linear_1d`, `algebra__linear_2d`, `algebra__sequence_next_term`,
`algebra__sequence_nth_term`, `arithmetic__add_or_sub`,
`arithmetic__add_or_sub_in_base`, `arithmetic__add_sub_multiple`,
`arithmetic__div`, `arithmetic__mixed`, `arithmetic__mul`,
`arithmetic__mul_div_multiple`, `comparison__closest`,
`comparison__kth_biggest`, `comparison__kth_biggest_composed`,
`comparison__pair`, `comparison__sort`, `measurement__conversion`,
`measurement__time`, `numbers__base_conversion`, `numbers__div_remainder`,
`numbers__gcd`, `numbers__is_factor`, `numbers__lcm`, `numbers__place_value`,
`numbers__round_number`, `polynomials__coefficient_named`,
`polynomials__collect`, `polynomials__evaluate`,
`probability__swr_p_level_set`, `probability__swr_p_sequence`.

And in these of the extrapolation split:
`arithmetic__add_or_sub_big`, `arithmetic__add_sub_multiple_longer`,
`arithmetic__div_big`, `arithmetic__mixed_longer`, `arithmetic__mul_big`,
`arithmetic__mul_div_multiple_longer`, `comparison__closest_more`,
`comparison__kth_biggest_more`, `comparison__sort_more`,
`measurement__conversion`, `numbers__place_value_big`,
`numbers__round_number_big`, `probability__swr_p_level_set_more_samples`,
`probability__swr_p_sequence_more_samples`.

[results.jsonl](results.jsonl) has one line for each question: its identifier,
a hash of its wording, the statements that Problema received, the status with
the answer or the reason, and how Nietslov's answers compare. The wording
itself stays in the generator.

## Reproduce

You need the [toolchain](../../README.md#install) of this repository, Python
3.9 and a build of Nietslov at the revision that
[CI pins](../../.github/workflows/check.yml). The run is not part of CI.

```sh
export OUTSIDE="$PWD/target/outside" NIETSLOV=/path/to/nietslov
git clone https://github.com/google-deepmind/mathematics_dataset "$OUTSIDE/generator"
git -C "$OUTSIDE/generator" checkout 427f45075f84b8b9774950196ad63867ca20ffb3
python3.9 -m venv "$OUTSIDE/venv"
"$OUTSIDE/venv/bin/pip" install absl-py==2.3.1 numpy==1.26.4 six==1.17.0 sympy==1.14.0

cd standard/outside
PYTHONHASHSEED=0 "$OUTSIDE/venv/bin/python" sample.py "$OUTSIDE/generator" 20261224 20 "$OUTSIDE"
python3 translate.py "$OUTSIDE/questions.jsonl" > "$OUTSIDE/stated.jsonl"
cargo test --locked --lib outside -- --ignored
python3 compare.py "$OUTSIDE"
```

The last command prints the counts for every module and writes
`target/outside/results.jsonl`. Drawing the questions took five minutes and the
certificates 19, on a busy laptop. The sampler gives the generator's entities a
repeatable order and seeds SymPy's own random numbers, so the same seed draws
the same questions.

The statements can be certified again without the generator. Copy
`results.jsonl` to `$OUTSIDE/stated.jsonl` and run only the `cargo test` line.
