"""Non-vacuity, reachability and proofs over arbitrary integer parameters."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cover import audit
from family import expand
from generate import propose
from symbolic import prove
from syntax import read
from templates import instantiate
from verify import check_cases, verify


class Coverage(unittest.TestCase):
    def test_independent_observation(self):
        positive = dict(where=["square", 4], ask="prove-le", bound=2)
        vacuous = dict(positive, where=["square", 2])
        negative = dict(positive, where=["square", 9])
        count = dict(domains={"x": []}, where=True, ask="count")
        no_max = dict(where=["free"], ask="max")
        rows = check_cases([(p, propose(p)) for p in (positive, vacuous, negative, count, no_max)])
        self.assertEqual(
            [r["coverage"]["status"] for r, _ in rows],
            ["inhabited", "empty", "inhabited", "empty", "inhabited"],
        )
        self.assertEqual(["vacuous" in s for _, s in rows], [False, True, False, False, False])
        self.assertIs(rows[1][0]["answer"], True)
        self.assertEqual(rows[3][0]["answer"], 0)
        self.assertEqual(rows[4][0]["refutation"], ["improve"])
        self.assertEqual(rows[4][0]["coverage"]["witness"], 0)
        for row, _ in rows:
            self.assertIn("coverage", row["provenance"]["axioms"])
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "Check.lean"
            with self.assertRaisesRegex(ValueError, "coverage required"):
                check_cases(
                    [(p, propose(p)) for p in (positive, vacuous)], emit=out, require_coverage=True
                )
            self.assertFalse(out.exists())
        [(only, _)] = check_cases([(positive, {"problem": positive})], "coverage")
        self.assertEqual(set(only["provenance"]["axioms"]), {"faithful", "coverage"})
        self.assertNotIn("answer", only)
        self.assertIn(
            "inhabited",
            verify(
                positive, dict(only, coverage={"status": "inhabited", "witness": 2}), "coverage"
            ),
        )

    def test_reject_forged_evidence(self):
        finite = dict(domains={"x": [True]}, where=True, ask="count")
        p = dict(where=["square", 4], ask="all")
        for task, coverage in [
            (p, {"status": "empty"}),
            (p, {"status": "inhabited", "witness": 3}),
            (finite, {"status": "empty"}),
            (finite, {"status": "inhabited", "witness": {"x": False}}),
        ]:
            with self.subTest(coverage=coverage), self.assertRaisesRegex(RuntimeError, "error"):
                verify(task, dict(propose(task), coverage=coverage))
        with self.assertRaisesRegex(ValueError, "wrong coordinate type"):
            verify(
                finite, dict(propose(finite), coverage={"status": "inhabited", "witness": {"x": 1}})
            )
        [(row, _)] = check_cases([(p, propose(p))])
        row["provenance"]["axioms"]["coverage"] = ["invented"]
        with self.assertRaisesRegex(ValueError, "provenance"):
            verify(p, row, "coverage")

    def test_guards(self):
        a, b = ["var", "a"], ["var", "b"]
        p = dict(
            domains={"a": [True, False], "b": [True, False]},
            where=["implies", a, b],
            ask="prove",
            claim=["if", a, ["implies", b, True], True],
        )
        observed = audit(p, {"forbidden": ["and", a, ["not", b]]})
        empty = {k for k, v in observed.items() if v["coverage"]["status"] == "empty"}
        self.assertEqual(empty, {"/claim/2/1=false", "probe/forbidden"})
        self.assertEqual(observed["/claim/2/1=true"]["coverage"]["witness"], {"a": True, "b": True})
        with self.assertRaisesRegex(ValueError, "coverage required"):
            audit(p, require_all=True)
        for x in observed.values():
            self.assertEqual(set(x["provenance"]["axioms"]), {"coverage", "faithful"})
        self.assertEqual(
            audit(dict(domains={}, where=True, ask="all"))["feasible"]["coverage"]["witness"], {}
        )

    def test_strict_cli_is_atomic(self):
        proc = subprocess.run(
            [sys.executable, "family.py", "examples/family.json", "--require-coverage"],
            text=True,
            capture_output=True,
        )
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(proc.stdout, "")
        self.assertIn("coverage required", proc.stderr)


class Families(unittest.TestCase):
    def test_all_operators_and_unseen_parameters(self):
        examples = {
            "family": [
                ("Family3.evaluate 49", "(some (-7), some (some 2))"),
                ("Family7.evaluate 47", "(none, some ())"),
                ("Family7.evaluate 49", "(some (-7), none)"),
            ],
            "intervals": [
                ("Family3.evaluate 1 (10^30) 4", f"(some 3, some (some {10**30 + 2}))"),
                ("Family3.evaluate (-2) 12 4", "(some 3, some none)"),
                ("Family6.evaluate 0 (-1) 4", "(none, some (Problema.Ask.Shape.empty))"),
            ],
            "split": [
                ("Family3.evaluate 17", "(some (0, 17), some (some 18))"),
                ("Family5.evaluate 17", "(some (0, 17), some (8, 9))"),
                ("Family7.evaluate (-1)", "(none, some ())"),
            ],
        }
        for name, cases in examples.items():
            f = read(f"examples/{name}.json")
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / "Family.lean"
                with (
                    patch("family.expand", side_effect=AssertionError),
                    patch("family.propose", side_effect=AssertionError),
                ):
                    report = prove(f, out)
                self.assertEqual(report["parameters"], sorted(f["parameters"]))
                self.assertEqual(report["scope"], "all integers")
                self.assertEqual(
                    set(report["provenance"]["axioms"]),
                    {
                        f"Family{i}.{t}"
                        for i in range(8)
                        for t in ("faithful", "coverage", "resolved", "verified", "covered")
                    }
                    | (set() if name == "split" else {"Family7.criterion"}),
                )
                # Evaluate only after the universal proofs have passed both kernels.
                source = out.read_text().split("#print")[0]
                for call, _ in cases:
                    source += f"#eval (({call}).support.value, ({call}).answer.value)\n"
                result = subprocess.check_output(
                    ["lake", "env", "lean", "--stdin"], text=True, input=source, timeout=30
                )
                self.assertEqual(result.splitlines(), [answer for _, answer in cases])

    def test_new_template_and_replay(self):
        f = dict(
            parameters={"b": [4096], "k": [0]},
            domains={"x": {"range": ["$k", "$b"]}, "flag": [False, True]},
            where=["table", [["var", "x"], ["var", "flag"]], [["$b", True]]],
            questions=[{"ask": "min", "cost": ["if", ["var", "flag"], "$k", "$b"]}],
        )
        with self.assertRaisesRegex(ValueError, "interval too large"):
            expand(f)
        with tempfile.TemporaryDirectory() as tmp:
            report = prove(f)
            self.assertIn("Family0.verified", report["provenance"]["axioms"])
            # Changing the sample points cannot change a theorem over all integers.
            self.assertEqual(
                prove(dict(f, parameters={"k": [7], "b": [4]}), expected=report), report
            )
            out = Path(tmp) / "Forgery.lean"
            report["provenance"]["axioms"]["Family0.covered"] = ["made_up"]
            with self.assertRaisesRegex(ValueError, "certificate mismatch"):
                prove(f, emit=out, expected=report)
            self.assertFalse(out.exists())

    def test_mutated_parameter_binding(self):
        f = dict(
            parameters={"a": [1], "b": [1]}, where=["le", "$a", "$b"], questions=[{"ask": "count"}]
        )

        def swapped(t, binding, used):
            return instantiate(t, dict(a=binding["b"], b=binding["a"]), used)

        with patch("symbolic.instantiate", side_effect=swapped):
            with self.assertRaisesRegex(RuntimeError, "reference.*rule"):
                prove(f)

    def test_symbolic_cli(self):
        with tempfile.TemporaryDirectory() as tmp:
            args = [sys.executable, "family.py", "examples/family.json", "--symbolic"]
            report = Path(tmp) / "proof.json"
            text = subprocess.check_output(args, text=True)
            report.write_text(text)
            self.assertEqual(json.loads(text), read(report))
            self.assertEqual(subprocess.check_output([*args, "--check", report], text=True), text)
            report.write_text("null")
            proc = subprocess.run([*args, "--check", report], text=True, capture_output=True)
            self.assertEqual(proc.returncode, 1)
            self.assertFalse(proc.stdout)

    def test_reject_partial_or_unbound_templates(self):
        for f in [
            dict(parameters={"x": [1]}, where=["square", "$y"], questions=[{"ask": "all"}]),
            dict(parameters={"x": [1]}, where=["square", 1], questions=[{"ask": "count"}]),
            dict(
                parameters={"x": [1]}, domains={"v": ["$x"]}, where=True, questions=[{"ask": "one"}]
            ),
            dict(
                parameters={"x": [1]},
                domains={},
                where=True,
                questions=[{"ask": "max", "cost": ["mod", 1, "$x"]}],
            ),
        ]:
            with self.subTest(f=f), self.assertRaises(ValueError):
                prove(f)
