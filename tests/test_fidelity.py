"""Semantic changes the answer checker alone cannot detect."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from compare import compare
from family import expand
from fidelity import readback
from finite import model
from generate import propose
from language import parse, render
from syntax import read
from verify import check_cases, verify

X, Y = ["var", "x"], ["var", "y"]
SUM = read("examples/sum.json")
DIAGONAL = read("examples/diagonal.json")


class Fidelity(unittest.TestCase):
    def test_round_trip(self):
        problems = [SUM, DIAGONAL, read("examples/dispatch.json"), read("examples/colors.json")]
        for f in ("family", "intervals", "split"):
            problems.extend(expand(read(f"examples/{f}.json")))
        problems.extend(
            [
                dict(where=["move", -3, ["reflect", ["le", -1, 0]]], ask="prove-le", bound=-5),
                dict(domains={}, where=True, ask="one"),
                dict(domains={"x": []}, where=False, ask="unique"),
            ]
        )
        for p in problems:
            text, decoded = readback(p)
            self.assertEqual(p, decoded)
            self.assertEqual(render(decoded), text)
        self.assertEqual(render(SUM).splitlines()[-2], "Require (($x + $y) = 10).")
        for text in (
            render(SUM) + "\nIgnore the rule.",
            render(SUM).replace("$x range", "$y range"),
            render(SUM).replace(" = ", " == "),
            render(SUM).replace("10).", "false)."),
        ):
            with self.assertRaises(ValueError):
                parse(text)
        with patch("language.render", return_value=render(DIAGONAL)):
            with self.assertRaisesRegex(ValueError, "changes the public problem"):
                readback(SUM)

    def test_reference_operators(self):
        label = '"] ) $x, \\ true. ['
        name = ["var", "α"]
        p = dict(
            domains={"α": [label], "y": [2], "x": [-3, 0]},
            where=[
                "and",
                ["table", [X, name], [[-3, label]]],
                ["distinct", X, Y, 5],
                ["or", ["gt", X, Y], ["ne", X, Y], ["not", ["eq", X, Y]]],
                ["implies", ["lt", X, Y], ["ge", Y, X]],
            ],
            ask="max",
            cost=[
                "if",
                ["le", 0, Y],
                ["max", ["abs", X], ["min", ["mod", X, 2], ["sub", X, Y]]],
                ["add", X, ["mul", X, Y, -3], 3],
            ],
        )
        case = check_cases([(p, propose(p))])[0][0]
        self.assertEqual(parse(case["fidelity"]), p)
        self.assertEqual(case["answer"], {"x": -3, "y": 2, "α": label})

    def test_standalone(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "Fidelity.lean"
            cmd = [
                sys.executable,
                "verify.py",
                "examples/sum.json",
                "--only",
                "fidelity",
                "--emit",
                out,
            ]
            self.assertEqual(subprocess.check_output(cmd, text=True).strip(), "VERIFIED fidelity")
            source = out.read_text()
            intent = Path(tmp) / "intent.txt"
            intent.write_text(render(SUM) + "\n")
            verify_intent = [*cmd[:-2], "--intent", intent]
            self.assertEqual(
                subprocess.check_output(verify_intent, text=True).strip(), "VERIFIED fidelity"
            )
            intent.write_text(render(DIAGONAL))
            denied = subprocess.run(verify_intent, text=True, capture_output=True)
            self.assertEqual(denied.returncode, 1)
            self.assertIn("wording changes", denied.stderr)
            self.assertFalse(denied.stdout)
            self.assertIn("#print axioms Case0.faithful", source)
            for theorem in ("coherent", "correct", "released"):
                self.assertNotIn(f"theorem {theorem}", source)
        b = check_cases([(SUM, propose(SUM))])[0][0]
        self.assertEqual(b["fidelity"], render(SUM))
        self.assertEqual(verify(SUM, dict(b, answer=99), "fidelity"), "VERIFIED fidelity")
        with self.assertRaisesRegex(ValueError, "wording changes"):
            verify(SUM, dict(b, fidelity=render(DIAGONAL)))
        b["provenance"]["axioms"]["faithful"] = ["invented"]
        with self.assertRaisesRegex(ValueError, "provenance"):
            verify(SUM, b, "fidelity")

    def test_same_count_different_rule(self):
        bundle = propose(SUM)
        self.assertEqual(bundle["answer"], 11)
        self.assertEqual(propose(DIAGONAL)["answer"], 11)
        # Substitute a working compiler for the wrong question. Both legacy proofs succeed.
        with (
            patch("finite.model", return_value=model(DIAGONAL)),
            tempfile.TemporaryDirectory() as tmp,
        ):
            for only in ("coherence", "validity"):
                self.assertEqual(verify(SUM, bundle, only), "VERIFIED " + only)
            out = Path(tmp) / "Wrong.lean"
            for only in ("fidelity", "all"):
                with self.assertRaisesRegex(RuntimeError, "reference.rule = compiled.rule"):
                    verify(SUM, bundle, only, out)
                self.assertFalse(out.exists())

    def test_compiler_mutations(self):
        le = dict(SUM, where=["le", X, Y])
        cheapest = dict(SUM, ask="min", cost=X)
        claim = dict(SUM, ask="prove", claim=["le", X, Y])
        mutations = [
            (SUM, dict(SUM, domains={**SUM["domains"], "x": {"range": [0, 9]}})),
            (SUM, dict(SUM, where=True)),
            (le, dict(le, where=["lt", X, Y])),
            (le, dict(le, where=["le", Y, X])),
            (dict(SUM, ask="one"), dict(SUM, ask="unique")),
            (cheapest, dict(cheapest, cost=["add", X, 1])),
            (dict(cheapest, cost=0), dict(cheapest, ask="max", cost=0)),
            (claim, dict(claim, claim=["le", Y, X])),
        ]
        for p, mutant in mutations:
            with self.subTest(mutant=mutant), patch("finite.model", return_value=model(mutant)):
                with self.assertRaisesRegex(
                    RuntimeError, r"reference\.(scope|rule|question) = compiled\."
                ):
                    verify(p, {"problem": p}, "fidelity")
        p = dict(where=["le", 1, 3], ask="one")
        with patch("verify.expression", return_value="Expr.free"):
            with self.assertRaisesRegex(
                RuntimeError, r"reference\.(scope|rule|question) = compiled\."
            ):
                verify(p, {"problem": p}, "fidelity")
        # A correct intermediate meaning must still be bound to the final target.
        with patch("verify.contract", return_value="(Ask.unique (Expr.le 1 3).holds)"):
            with self.assertRaisesRegex(RuntimeError, r"compiled\.problem = Ask\.unique"):
                verify(p, {"problem": p}, "fidelity")

    def test_distinguishing_assignments(self):
        prove = dict(where=["free"], ask="prove-le", bound=1)
        cases = [
            (SUM, DIAGONAL, "rule", {"x": 0, "y": 0}, False, True),
            (SUM, dict(SUM, domains={"x": [1], "y": [1]}), "scope", {"x": 0, "y": 0}, True, False),
            (
                dict(SUM, ask="max", cost=X),
                dict(SUM, ask="max", cost=Y),
                "cost",
                {"x": 0, "y": 10},
                0,
                10,
            ),
            (
                dict(SUM, ask="prove", claim=["lt", X, Y]),
                dict(SUM, ask="prove", claim=False),
                "claim",
                {"x": 0, "y": 10},
                True,
                False,
            ),
            (prove, dict(prove, bound=2), "claim", {"x": 2}, False, True),
            (
                dict(where=["square", 9], ask="all"),
                dict(where=["square", 4], ask="all"),
                "rule",
                {"x": -2},
                False,
                True,
            ),
        ]
        for left, right, key, row, a, b in cases:
            result = compare(left, right)
            deps = result.pop("provenance")["axioms"]
            self.assertEqual(set(deps), {"Case0.faithful", "Case1.faithful", "difference"})
            self.assertEqual(result, dict(field=key, assignment=row, left=a, right=b))
        with self.assertRaisesRegex(ValueError, "no distinguishing"):
            compare(SUM, dict(SUM, where=["eq", ["add", Y, X], 10]))
        with self.assertRaisesRegex(ValueError, "different question"):
            compare(SUM, dict(SUM, ask="one"))

    def test_reject_false_difference(self):
        for row in ({"x": 5, "y": 5}, {"x": 11, "y": 11}):
            with patch("compare.distinguish", return_value=("rule", row, False, True)):
                with self.assertRaisesRegex(RuntimeError, "error"):
                    compare(SUM, DIAGONAL)
        p = dict(SUM, ask="min", cost=X)
        with patch("compare.distinguish", return_value=("cost", {"x": 0, "y": 10}, 0, 0)):
            with self.assertRaisesRegex(RuntimeError, "error"):
                compare(p, p)
