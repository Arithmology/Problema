# Problema

Problema turns one specification into a family of mathematical questions whose answers and refutations are checked by Lean and Nanoda, for mathematicians and developers who need to know that a list of solutions is complete.

## Why Problema?

A solver can find a root of $x^2 = 9$. If you ask for **every** root, you also need evidence that none is missing. If you ask for **the unique** root, the question itself makes a false promise. Problema is for people who publish, grade or generate mathematical questions and have to stand behind both the question and the answer.

A computer algebra system returns an answer and asks you to trust it. Problema proves three things separately: that the formal question says what the wording says (Lean reads the JSON and the English text itself), that the givens can hold, and that the answer is right. It repeats those proofs over a grid of inputs, or once for every integer value of a parameter.

**What it leaves out.** Problema does not read free-form prose or solve arbitrary Lean goals. It targets [66 families of problems](docs/coverage.md). The register states which part of a family is proved for every input and [which pieces are missing](docs/coverage.md#targets-and-proofs). A failed search leaves the question open.

## Demonstration

[This problem](examples/roots.json) asks for every integer root of $x^2 = 9$. [This submission](examples/missing.json) lists only 3.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/demonstration-night.svg">
  <img src="docs/figures/demonstration-paper.svg" width="480" alt="The parabola y = x² meets the line y = 9 above x = −3 and x = 3.">
</picture>

```console
$ problema verify examples/roots.json examples/missing.json
VERIFIED fidelity / VERIFIED coverage inhabited / VERIFIED coherence / REFUTED validity
```

The question is sound and the answer is incomplete. Exit code `2` means the refutation itself was proved, with −3 as the counterexample.

## Status

- **Version.** 0.1.0, pre-release.
- **Maturity.** Actively developed. The [coverage register](docs/coverage.md) states what is proved and where the limits are.
- **Outside test.** Of 1,420 questions from DeepMind's Mathematics Dataset, Problema [can state 85% and certifies 83%](standard/outside/README.md), a quarter of those by joining several certificates in a last step that is not proved. No certified answer differs from the published one.
- **Platforms.** Linux and macOS, with Rust 1.100.0 and Lean 4.37.1. [CI](https://github.com/Porismo/Problema/actions/workflows/check.yml) runs on Ubuntu 24.04.
- **Maintainer.** [Mikko Kotila](https://github.com/mikkokotila), as part of [Porismo](https://github.com/Porismo).
- **Changes.** See the [changelog](CHANGELOG.md).

## Install

You need Git, a C linker, [rustup](https://rustup.rs/) and [elan](https://github.com/leanprover/elan#installation). The checkout pins both toolchains.

```sh
git clone https://github.com/Porismo/Problema.git
cd Problema
lake build
cargo build --locked
export PATH="$PWD/target/debug:$PATH"
```

Run Problema from this checkout. The binary uses the Lean modules built in it, so rebuild if you move it.

## Quickstart

Generate a certificate for both roots, then check it against the original problem.

```sh
problema generate examples/roots.json > roots-proof.json
problema verify examples/roots.json roots-proof.json
```

Both commands report the same result, and the `answer` field in `roots-proof.json` is `["set", -3, 3]`.

```text
VERIFIED fidelity / VERIFIED coverage inhabited / VERIFIED coherence + validity
```

## Usage

Change `ask` in a problem file to request `one`, `unique`, `all`, `count`, `min`, `max`, `classify` or `prove`.

| To | Run |
| --- | --- |
| Read the question before solving it | `problema language examples/roots.json` |
| Check whether the givens can hold | `problema cover examples/roots.json` |
| Check every problem in a grid | `problema family examples/split.json` |
| Prove the family for every integer parameter | `problema family examples/split.json --symbolic` |
| Find where two questions differ | `problema compare examples/sum.json examples/diagonal.json` |

The guide has [a worked example for each of 74 tasks](docs/guide.md#find-a-task), from finite sums to differential equations.

**Full documentation:** [Guide](docs/guide.md) · [Reference](docs/reference.md) · [All pages](docs/README.md)

## Help

- **Questions.** Ask in [GitHub Issues](https://github.com/Porismo/Problema/issues).
- **Bugs.** [Open an issue](https://github.com/Porismo/Problema/issues/new) with a minimal input, the command and its output.
- **Security.** [Write to the maintainer privately](https://mikkokotila.com/contact/). Keep sensitive details out of public issues.

## Contributing

Contributions are welcome. Small examples of a wrong or missing result are the most useful start. The [contribution guide](CONTRIBUTING.md) covers the checks to run before you open a pull request.

## License

[MIT License](LICENSE) © 2026 Mikko Kotila.

## Citation

If you use Problema in your research, please cite it. Both forms mirror [CITATION.cff](CITATION.cff), which also feeds **Cite this repository** on GitHub. There is no DOI yet.

Kotila, M. (2026). Problema (Version 0.1.0) [Computer software]. https://github.com/Porismo/Problema

```bibtex
@software{Kotila_Problema_2026,
  author = {Kotila, Mikko},
  license = {MIT},
  month = dec,
  title = {{Problema}},
  url = {https://github.com/Porismo/Problema},
  version = {0.1.0},
  year = {2026}
}
```
