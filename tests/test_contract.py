"""Reproducible attacks on the specification, evidence and publication boundary."""

from collections import Counter
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from family import certify, expand
from generate import norm, propose
from replay import check, independent
from syntax import problem, read, QUERIES
from verify import declarations, verify


def task(e, q, **kwargs):
    return {"where": e, "ask": q, **kwargs}


def holds(e, x):
    # Direct interpretation, without calling normalization, search or Lean translation.
    match e:
        case ["free"]:
            return True
        case ["le", a, b]:
            return a * x <= b
        case ["and", p, q]:
            return holds(p, x) and holds(q, x)
        case ["move", k, p]:
            return holds(p, x - k)
        case ["reflect", p]:
            return holds(p, -x)
    raise AssertionError(e)


class Contract(unittest.TestCase):
    def test_external_replay(self):
        names = []
        for f in sorted(Path("Problema").glob("*.lean")):
            stack = []
            for line in f.read_text().splitlines():
                if line.startswith("namespace "):
                    stack.append(line.split()[1])
                elif line.startswith("end "):
                    stack.pop()
                elif line.startswith("theorem "):
                    names.append(".".join([*stack, line.split()[1]]))
            self.assertFalse(stack)
        self.assertEqual(len(names), 37)
        print(f"\n{len(names)} library theorems. {independent('Problema', names)}")

    def test_external_rejects_extra_axiom(self):
        # This fixed negative fixture has a valid Lean derivation from an illicit premise.
        source = (
            "axiom extra : False\nnamespace Case0\ntheorem forged : False := extra\nend Case0\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"(?i)axiom"):
            check(source)

    def test_grids(self):
        roots = expand(read("examples/family.json"))
        bands = expand(read("examples/intervals.json"))
        self.assertEqual((len(roots), len(bands)), (32, 96))
        rows = certify(roots + bands)
        self.assertEqual(
            Counter(r["problem"]["ask"] for r in rows), Counter({k: 16 for k in QUERIES})
        )
        self.assertEqual(sum("refutation" in r for r in rows), 48)
        self.assertEqual(rows[26]["answer"], ["set", -3, 3])
        self.assertEqual(rows[25]["refutation"], ["two", -3, 3])
        self.assertEqual(rows[18]["answer"], ["set"])
        self.assertEqual(rows[9]["answer"], 0)

    def test_arithmetic_boundaries(self):
        m = 10**30
        exprs = [
            ["free"],
            ["le", 1, -9],
            ["le", -1, 3],
            ["square", m],
            ["square", m - 1],
            ["and", ["le", 1, m], ["le", -1, m]],
            ["move", m, ["le", -1, -m]],
            ["and", ["le", 1, -3], ["le", -1, 3]],
        ]
        rows = certify(
            [
                task(e, q, **({"bound": 0} if q == "prove-le" else {}))
                for e in exprs
                for q in QUERIES
            ]
        )
        self.assertEqual(len(rows), 64)
        self.assertEqual(rows[5 * 8 + 6]["answer"], 2 * m + 1)

    def test_direct_oracle(self):
        rng = random.Random(7821)

        def expr(depth):
            if depth == 0:
                return ["le", rng.randint(-5, 5), rng.randint(-20, 20)]
            op = rng.randrange(3)
            if op == 0:
                return ["move", rng.randint(-10, 10), expr(depth - 1)]
            if op == 1:
                return ["reflect", expr(depth - 1)]
            return ["and", expr(depth - 1), expr(depth - 1)]

        for _ in range(1000):
            e = expr(4)
            lo, hi = norm(e)
            for x in range(-65, 66):
                self.assertEqual(holds(e, x), (lo is None or x >= lo) and (hi is None or x <= hi))

    def test_alternatives_and_separate_judgments(self):
        p = task(["square", 9], "one")
        b = propose(p)
        self.assertEqual(b["answer"], -3)
        self.assertIn("VERIFIED", verify(p, dict(b, answer=3)))
        self.assertIn("VERIFIED", verify(p, dict(b, answer=4), "coherence"))
        self.assertIn("VERIFIED", verify(p, dict(b, coherence=["exists", 4]), "validity"))
        p = task(["square", 9], "all")
        b = propose(p)
        self.assertIn("VERIFIED", verify(p, dict(b, answer=["set", 3, -3, 3])))
        self.assertIn("REFUTED validity", verify(p, read("examples/missing.json")))

    def test_kernel_attacks(self):
        cases = [
            (task(["square", 9], "all"), {"answer": ["set", 3]}),
            (task(["square", 9], "all"), {"answer": ["set", 3, -3, 4]}),
            (task(["square", 9], "all"), {"normal": 4}),
            (task(["square", 9], "one"), {"coherence": ["exists", 1]}),
            (task(["square", 9], "unique"), {"refutation": ["two", 3, 3]}),
            (task(["square", 0], "unique"), {"answer": -1}),
            (task(["square", 9], "max"), {"answer": -3}),
            (task(["le", -1, 1], "count"), {"validity": ["ray", 0, -1]}),
            (task(["le", 1, 7], "all"), {"normal": [None, 8], "answer": ["span", None, 8]}),
            (task(["le", 1, 7], "classify"), {"validity": ["escape", 0, 1]}),
            (task(["le", 1, 7], "prove-le", bound=4), {"refutation": ["counterexample", 0]}),
            (task(["square", 2], "count"), {"answer": 1}),
            (task(["square", 9], "all"), {"counterexample": 3, "answer": ["set", 3]}),
        ]
        for p, change in cases:
            with self.subTest(p=p, change=change):
                b = dict(propose(p), **change)
                if "counterexample" in b:
                    del b["validity"]
                with self.assertRaisesRegex(RuntimeError, r"error"):
                    verify(p, b)

    def test_wire_attacks(self):
        p = task(["square", 9], "one")
        b = propose(p)
        for edit in (
            {"problem": task(["square", 4], "one")},
            {"answer": True},
            {"validity": ["member", 0]},
            {"extra": 0},
            {"normal": 3.0},
            {"answer": "0)\naxiom bad : False"},
            {"coherence": ["total"]},
        ):
            with self.subTest(change=edit), self.assertRaises(ValueError):
                declarations(p, dict(b, **edit))
        for bad in (
            task(["free"], "other"),
            task(["le", True, 4], "one"),
            task(["square", 1.0], "unique"),
            task(["free"], "min", normal=1),
        ):
            with self.assertRaises(ValueError):
                problem(bad)
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "input"
            f.write_text('{"ask":"one","ask":"all"}')
            with self.assertRaisesRegex(ValueError, "duplicate"):
                read(f)
        for grid in ({"x": [1]}, {"n": [True]}, {"n": list(range(513))}):
            with self.assertRaises(ValueError):
                expand(
                    {"parameters": grid, "where": ["square", "$n"], "questions": [{"ask": "one"}]}
                )

    def test_no_release_on_failure(self):
        with patch("replay.run", side_effect=RuntimeError("kernel offline")):
            with self.assertRaises(RuntimeError):
                certify([task(["free"], "all")])
        with tempfile.TemporaryDirectory() as d:
            cmd = [sys.executable, "generate.py", "examples/roots.json"]
            output = subprocess.check_output(cmd, text=True, stderr=subprocess.PIPE)
            b = json.loads(output)
            f = Path(d) / "bundle.json"
            f.write_text(output)
            replay = Path(d) / "Derivation.lean"
            cmd = [
                sys.executable,
                "verify.py",
                "examples/roots.json",
                str(f),
                "--emit",
                str(replay),
            ]
            self.assertIn("VERIFIED", subprocess.check_output(cmd, text=True))
            self.assertIn("theorem released", replay.read_text())
            refuted = subprocess.run(
                cmd[:3] + ["examples/missing.json"], text=True, capture_output=True
            )
            self.assertEqual(refuted.returncode, 2)
            self.assertIn("REFUTED validity", refuted.stdout)
            b["answer"] = ["set", 3]
            f.write_text(json.dumps(b))
            bad = subprocess.run(cmd[:-2], text=True, capture_output=True)
            self.assertNotEqual(bad.returncode, 0)
            self.assertEqual(bad.stdout, "")
            self.assertIn("unverified", bad.stderr)
