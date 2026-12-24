# Problems that nobody here wrote

[Coverage standard](../README.md) · [Sampler](sample.py) · [Translator](translate.py) · [Certification](../../src/standard/outside.rs) · [Comparison](compare.py)

Every check of the [coverage standard](../README.md) was written for Problema.
This page tries it on questions that were not: DeepMind's
[Mathematics Dataset](https://github.com/google-deepmind/mathematics_dataset),
a generator of school mathematics worded in English, from arithmetic and
algebra to probability. How many of its questions can Problema state? How many
can it solve and certify? Where does it disagree with the published answers?

There is no full run yet. This page fixes the method before the first one.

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
  proofs. If the full run shows an error in the translator, the run is repeated
  with a new seed and this page says so.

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
certified difference decides.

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

The last command prints the table of this page and writes
`target/outside/results.jsonl`. The sampler gives the generator's entities a repeatable
order and seeds SymPy's own random numbers, so the same seed draws the same
questions.
