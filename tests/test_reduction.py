"""Cross-check integer elimination against enumeration and both proof kernels."""

from itertools import product
from pathlib import Path
import random
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from compare import compare
from cover import audit
import design
import eliminate
from family import expand
from generate import propose
import language
from search import evaluate
from symbolic import prove
from syntax import problem, read
from verify import check_cases, verify

X, Y, Z = (["var", name] for name in "xyz")


def equation(a, b, n):
    return ["eq", ["add", ["mul", a, X], ["mul", b, Y]], n]


class Elimination(unittest.TestCase):
    def test_signed_systems_against_brute_force(self):
        rng = random.Random(42)
        rows = [dict(x=x, y=y) for x, y in product(range(-4, 5), repeat=2)]
        for _ in range(300):
            a, b, c, d = (rng.randint(-5, 5) for _ in range(4))
            if a == b == 0:
                a = 1
            terms = [equation(a, b, rng.randint(-10, 10))]
            if rng.randrange(3) == 0:
                terms.append(equation(c, d, rng.randint(-8, 8)))
            if rng.randrange(2):
                terms.append(["eq", ["mod", ["sub", X, Y], rng.randint(1, 6)], rng.randint(-1, 5)])
            terms += [["lt", -5, X], ["le", X, 4], ["ge", Y, -4], ["gt", 5, Y]]
            p = dict(integers=["y", "x"], where=["and", *terms], ask="all")
            with self.subTest(p=p):
                good = [row for row in rows if evaluate(p["where"], row)]
                answer = propose(p)["answer"]
                actual = [
                    {v: answer["origin"][v] + i * answer["step"][v] for v in "xy"}
                    for i in range(answer["lower"], answer["upper"] + 1)
                ]
                self.assertCountEqual(actual, good)
                self.assertEqual(propose(dict(p, ask="count"))["answer"], len(good))
                cost = ["add", ["mul", c, X], ["mul", d, Y]]
                for ask, choose in [("min", min), ("max", max)]:
                    result = propose(dict(p, ask=ask, cost=cost))
                    if good:
                        self.assertIn(result["answer"], good)
                        self.assertEqual(
                            evaluate(cost, result["answer"]),
                            choose(evaluate(cost, row) for row in good),
                        )
                    else:
                        self.assertIn("refutation", result)

    def test_all_questions_and_negative_outcomes(self):
        f = read("examples/packs.json")
        f["questions"].extend([dict(ask=q) for q in ["one", "unique", "classify"]])
        f["questions"].extend([dict(ask="max", cost=X), dict(ask="prove", claim=["lt", X, 3])])
        pairs = [(p, propose(p)) for p in expand(f)]
        cases = check_cases(pairs)
        self.assertEqual(len(cases), 24)
        self.assertIn("vacuous", cases[7][1])
        self.assertEqual(cases[12][0]["answer"], dict(x=2, y=1))
        self.assertEqual(cases[16][0]["answer"], 166667)
        self.assertEqual(cases[17][0]["answer"], dict(x=2, y=333332))
        self.assertIn("released", cases[18][0]["provenance"]["axioms"])
        self.assertEqual(cases[21][0]["answer"], "boundedMany")
        self.assertEqual(cases[22][0]["answer"], dict(x=500000, y=0))
        for i in (1, 3, 4, 6, 20, 23):
            self.assertIn("REFUTED coherence", cases[i][1])
        for p, _ in pairs:
            self.assertEqual(language.parse(language.render(p)), p)

    def test_gcd_remainders_and_degenerate_lines(self):
        def task(e, q="count", **kwargs):
            return dict(integers=["x", "y"], where=e, ask=q, **kwargs)

        eq = equation(-4, 6, 8)
        cases = [
            (task(equation(-4, 6, 7)), 0),
            (task(eq), "infinite"),
            (task(eq, "classify"), "unbounded"),
            (task(eq, "max", cost=X), None),
            (task(["and", eq, ["eq", X, 1]], "unique"), dict(x=1, y=2)),
            (task(["and", eq, ["eq", X, 1], ["eq", Y, 3]]), 0),
            (task(["and", eq, ["eq", ["mod", X, 3], 3]]), 0),
            (task(["and", eq, ["eq", ["mod", X, 3], 1]]), "infinite"),
            (task(["and", eq, ["ge", X, 0]], "min", cost=X), dict(x=1, y=2)),
            (task(eq, "prove", claim=["eq", X, 1]), None),
            (task(eq, "prove", claim=["and", eq, ["lt", X, ["add", X, 1]]]), True),
        ]
        pairs = [(p, propose(p)) for p, _ in cases]
        tie = task(eq, "max", cost=eq[1])
        pairs.append((tie, dict(propose(tie), answer=dict(x=1, y=2))))
        checked = check_cases(pairs)
        for (row, _), (_, expected) in zip(checked, cases):
            self.assertEqual(row.get("answer"), expected)

    def test_separate_judgments(self):
        count, minimum, _ = expand(read("examples/packs.json"))[-3:]
        unique = dict(count, ask="unique")
        candidate = dict(
            problem=unique, coherence=["reduce"], answer=dict(x=2, y=333332), validity=["member"]
        )
        self.assertIn("VERIFIED validity", verify(unique, candidate, "validity"))
        self.assertIn("REFUTED coherence", verify(unique, propose(unique), "coherence"))
        self.assertIn("VERIFIED coherence", verify(count, propose(count), "coherence"))
        checked = check_cases([(minimum, propose(minimum))])[0][0]
        self.assertIn("VERIFIED validity", verify(minimum, checked, "validity"))
        self.assertIn("VERIFIED coverage", verify(minimum, checked, "coverage"))

    def test_tampering(self):
        count, minimum, all_rows = expand(read("examples/packs.json"))[-3:]
        for p, change in [
            (count, dict(answer=166668)),
            (minimum, dict(answer=dict(x=500000, y=0))),
            (count, dict(coverage=dict(status="empty"))),
        ]:
            with self.assertRaises(RuntimeError):
                verify(p, dict(propose(p), **change))
        bad = propose(all_rows)
        bad["answer"]["step"]["x"] = 0
        with self.assertRaises(RuntimeError):
            verify(all_rows, bad)
        with self.assertRaises(ValueError):
            verify(count, dict(propose(count), answer=True))
        with self.assertRaises(ValueError):
            verify(count, dict(propose(count), fidelity=language.render(all_rows)))
        with self.assertRaises(ValueError):
            verify(count, dict(propose(count), coverage=None), "coverage")
        # A defect in the reduction itself must fail even with matching search output.
        broken = eliminate.eliminate(count)
        broken.step["x"] *= 2
        with patch("eliminate.eliminate", return_value=broken), self.assertRaises(RuntimeError):
            verify(count, propose(count))

    def test_scope_and_diagnostics(self):
        p = expand(read("examples/packs.json"))[-3]
        rows = audit(p, {"odd": ["eq", ["mod", Y, 2], 1], "zero": ["eq", X, 0]})
        for key in ("probe/odd", "probe/zero"):
            self.assertEqual(rows[key]["coverage"]["status"], "empty")
        self.assertEqual(compare(p, dict(p, where=equation(2, 3, 1000001)))["field"], "rule")
        for bad in [
            dict(p, integers=["x", "x"]),
            dict(p, integers=["x", "bad variable"]),
            dict(p, where=["eq", ["mul", X, Y], 1]),
            dict(p, where=["le", X, Y]),
            dict(p, where=["eq", ["mod", X, 0], Y]),
            dict(p, domains={}),
        ]:
            with self.assertRaises(ValueError):
                propose(bad)
        with self.assertRaises(ValueError):
            problem(dict(p, integers=[]))


class Symbolic(unittest.TestCase):
    def test_symbolic_reductions_and_derived_family(self):
        for name, calls, expected in [
            (
                "packs",
                [(0, 1), (0, 1000000), (1, 1000000), (1, -1)],
                ["some (some 0)", "some (some 166667)", "some (2, 333332)", "none"],
            ),
            (
                "design",
                [(0, 1000000), (1, 5), (2, -3)],
                ["some (some 1000001)", "some (16, -22, -11)", "some ()"],
            ),
        ]:
            f = read(f"examples/{name}.json")
            with tempfile.TemporaryDirectory() as temp:
                path = Path(temp) / "Family.lean"
                report = prove(f, emit=path)
                if name == "design":
                    self.assertIn("Family1.designed", report["provenance"]["axioms"])
                source = path.read_text().split("#print")[0]
                self.assertNotIn("Domain.interval", source)
                for i, n in calls:
                    source += f"#eval (Family{i}.evaluate ({n})).answer.value\n"
                out = subprocess.check_output(
                    ["lake", "env", "lean", "--stdin"], text=True, input=source
                )
                self.assertEqual(out.splitlines(), expected)

    def test_composed_system(self):
        f = dict(
            integers=["x", "y", "z"],
            parameters={"n": [-1, 4, 108]},
            where=[
                "and",
                equation(4, 6, "$n"),
                ["eq", Z, ["sub", X, Y]],
                ["eq", ["mod", Z, 5], 2],
                ["ge", X, 0],
                ["ge", Y, 0],
            ],
            questions=[dict(ask="count"), dict(ask="min", cost=Z)],
        )
        self.assertIn("Family1.verified", prove(f)["provenance"]["axioms"])
        rows = check_cases([(p, propose(p)) for p in expand(f)])
        self.assertEqual(rows[4][0]["answer"], 10)
        self.assertEqual(rows[5][0]["answer"], dict(x=0, y=18, z=-18))

    def test_generated_equivalence_is_mandatory(self):
        f = read("examples/design.json")
        f["questions"] = [dict(ask="max", cost=X)]
        derive = design.derive

        def wrong_objective(*args):
            p, forward, inverse = derive(*args)
            return dict(p, cost=Z), forward, inverse

        with patch("design.derive", side_effect=wrong_objective), self.assertRaises(RuntimeError):
            prove(f)
        for step in (["define", "x", 1], ["shift", "x", X], ["reflect", "missing", 0]):
            with self.assertRaises(ValueError):
                expand(dict(f, steps=[step]))
