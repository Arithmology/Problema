"""Finite models checked against independent expectations and hostile submissions."""

from itertools import permutations, product
from pathlib import Path
import tempfile
import unittest

from family import certify, expand
from generate import propose
from syntax import problem, read
from verify import check_cases, declarations, verify

X, Y = ["var", "x"], ["var", "y"]


def task(domains, where=True, ask="count", **extra):
    return dict(domains=domains, where=where, ask=ask, **extra)


class Finite(unittest.TestCase):
    def test_every_binary_boolean_relation(self):
        bits = [False, True]
        pairs = list(product(bits, repeat=2))
        tables = [
            [list(pair) for i, pair in enumerate(pairs) if mask & (1 << i)] for mask in range(16)
        ]
        rows = certify(
            [task({"y": bits, "x": bits}, ["table", [X, Y], table], "all") for table in tables]
        )
        for result, table in zip(rows, tables):
            self.assertEqual(result["answer"], [{"x": x, "y": y} for x, y in table])

    def test_search_bounds(self):
        bits = {f"b{i}": [False, True] for i in range(12)}
        large, wide, full = certify(
            [
                task({"x": {"range": [1, 4096]}}, True, "max", cost=X),
                task(bits, ["or", ["var", "b0"], ["var", "b1"]]),
                task({"x": {"range": [1, 256]}}, True, "all"),
            ]
        )
        self.assertEqual(large["answer"], {"x": 4096})
        self.assertEqual(wide["answer"], 3072)
        self.assertEqual(len(full["answer"]), 256)

    def test_examples(self):
        questions = expand(read("examples/split.json"))
        self.assertEqual(len(questions), 24)
        rows = certify(questions)
        for i, n in enumerate((0, 5, 10)):
            one, unique, full, count, low, high, shape, claim = rows[8 * i : 8 * i + 8]
            self.assertEqual(one["answer"], {"x": 0, "y": n})
            self.assertEqual("refutation" in unique, n > 0)
            self.assertEqual(full["answer"], [{"x": x, "y": n - x} for x in range(n + 1)])
            self.assertEqual(count["answer"], n + 1)
            self.assertEqual(low["answer"], {"x": n // 2, "y": n - n // 2})
            self.assertEqual(high["answer"], low["answer"])
            self.assertEqual(shape["answer"], "boundedMany" if n else "singleton")
            self.assertEqual("refutation" in claim, n > 0)
            if n:
                _, bad = claim["refutation"]
                self.assertGreater(bad["x"], bad["y"])
            for row in (full, count, shape):
                self.assertEqual(row["provenance"]["axioms"]["coherent"], [])
        for row in rows:
            expected = (
                {"coverage", "faithful", "refuted"}
                if "refutation" in row
                else {"coverage", "faithful", "correct", "coherent", "released"}
            )
            self.assertEqual(set(row["provenance"]["axioms"]), expected)

    def test_composition(self):
        colors = read("examples/colors.json")
        routes = read("examples/dispatch.json")
        mixed = task(
            {"y": [-1, 0, 1], "x": {"range": [-4, 4]}},
            [
                "and",
                ["or", ["lt", X, 0], ["not", ["gt", X, 2]]],
                ["ne", X, Y],
                ["eq", ["mod", X, 3], 2],
                ["le", ["abs", ["sub", X, Y]], ["min", 5, 3]],
            ],
            "all",
        )
        p = task({"x": [True, False]}, ["table", [X], []])
        count, paint, route, pairs, empty = certify(
            [colors, dict(colors, ask="all"), routes, mixed, p]
        )
        self.assertEqual(count["answer"], 6)
        self.assertEqual(
            paint["answer"], [dict(zip("abc", xs)) for xs in permutations(colors["domains"]["a"])]
        )
        self.assertEqual(route["answer"], {"van": "small", "rush": True, "trips": 3})
        self.assertEqual(
            pairs["answer"],
            [
                {"x": x, "y": y}
                for x in range(-4, 3)
                for y in range(-1, 2)
                if x != y and x % 3 == 2 and abs(x - y) <= 3
            ],
        )
        self.assertEqual(empty["answer"], 0)

    def test_empty_domains_and_empty_product(self):
        qs = [
            ("one", {}),
            ("unique", {}),
            ("all", {}),
            ("count", {}),
            ("classify", {}),
            ("min", {"cost": 0}),
            ("max", {"cost": 0}),
            ("prove", {"claim": False}),
        ]
        rows = certify(
            [
                task(d, True, q, **fields)
                for d in ({"x": []}, {"x": {"range": [2, 1]}}, {})
                for q, fields in qs
            ]
        )
        for start in [0, 8]:
            group = rows[start : start + 8]
            for i in [0, 1, 5, 6]:
                self.assertEqual(group[i]["refutation"], ["empty"])
            self.assertEqual([group[i]["answer"] for i in [2, 3, 4, 7]], [[], 0, "empty", True])
        self.assertEqual(rows[17]["answer"], {})
        self.assertEqual(rows[18]["answer"], [{}])
        self.assertEqual(rows[19]["answer"], 1)
        self.assertEqual(rows[-1]["refutation"], ["counterexample", {}])

    def test_independent_judgments(self):
        d = {"x": [1, 2]}
        p = task(d, True, "min", cost=3)
        [b] = certify([p])
        self.assertIn("VERIFIED", verify(p, dict(b, answer={"x": 2})))
        self.assertIn("VERIFIED", verify(p, dict(b, answer={"x": 3}), "coherence"))
        self.assertIn("VERIFIED", verify(p, dict(b, coherence=["optimum", {"x": 3}]), "validity"))
        full = task(d, True, "all")
        a, c = {"x": 1}, {"x": 2}
        good = dict(propose(full), answer=[c, a, a])
        bad = dict(problem=full, coherence=["total"], answer=[c], counterexample=a)
        results = check_cases([(full, good), (full, bad)])
        self.assertIn("VERIFIED", results[0][1])
        self.assertIn("REFUTED validity", results[1][1])
        self.assertEqual(
            set(results[1][0]["provenance"]["axioms"]),
            {"coverage", "faithful", "coherent", "incorrect"},
        )

    def test_lean_rejects_false_claims(self):
        d = {"x": [0, 1]}
        zero = {"x": 0}
        for p, change in (
            (task(d), {"answer": 1}),
            (task(d, True, "all"), {"answer": [zero]}),
            (task(d, True, "all"), {"answer": [zero, {"x": 1}, {"x": 2}]}),
            (task(d, True, "one"), {"answer": {"x": 2}}),
            (task(d, True, "max", cost=X), {"answer": zero}),
            (task(d, True, "unique"), {"refutation": ["two", zero, zero]}),
            (task(d, True, "prove", claim=["eq", X, 0]), {"refutation": ["counterexample", zero]}),
        ):
            with self.subTest(p=p, change=change), self.assertRaisesRegex(RuntimeError, "error"):
                verify(p, dict(propose(p), **change))
        p = task(d, True, "one")
        with self.assertRaisesRegex(RuntimeError, "error"):
            verify(p, {"problem": p, "refutation": ["empty"]})

    def test_grammar_and_limits(self):
        d = {"x": [1, 2]}
        for p in (
            task({"x": [True, 1]}),
            task({"x": [1, 1]}),
            task({"x": {"range": [0, 4096]}}),
            task({"x": [0, 1], "y": {"range": [1, 2049]}}),
            task(d, ["eq", X, True]),
            task(d, ["eq", Y, 1]),
            task(d, ["table", [X], [[False]]]),
            task(d, ["table", [X], [[1, 2]]]),
            task(d, ["if", True, 1, False]),
            task(d, ["lt", ["mod", X, 0], 1]),
            task(d, ["and", True, X]),
            task(d, ["unknown", X]),
            task(d, True, "min"),
            task(d, True, "max", cost=True),
            task(d, True, "prove", claim=1),
        ):
            with self.subTest(p=p), self.assertRaises(ValueError):
                problem(p)
        with self.assertRaises(ValueError):
            propose(task({"x": {"range": [1, 257]}}, True, "all"))
        p = task(d, True, "one")
        for change in (
            {"answer": {"x": True}},
            {"answer": {}},
            {"answer": {"x": 1, "y": 0}},
            {"problem": task({"x": [True, 2]}, True, "one")},
            {"normal": []},
        ):
            with self.subTest(change=change), self.assertRaises(ValueError):
                declarations(p, dict(propose(p), **change))

    def test_safe_labels_and_provenance(self):
        label = '" ) axiom bad : False --'
        p = task({"x": [label, "other"]}, ["eq", X, label], "unique")
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "Check.lean"
            [(checked, _)] = check_cases([(p, propose(p))], emit=out)
            self.assertEqual(checked["answer"], {"x": label})
            self.assertNotIn("axiom bad", out.read_text())
            self.assertIn("#print axioms Case0.released", out.read_text())
            checked["provenance"]["axioms"]["correct"] = ["bogus"]
            with self.assertRaisesRegex(ValueError, "provenance"):
                verify(p, checked)
