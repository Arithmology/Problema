"""Tests of the grading rules. CI separately runs the real workload through both kernels."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from measure import machine, publish
from standard.assess import measure, outcome, public_questions, roles, validate
from standard.proofs import CONTRACTS, discharge
from standard.report import build, maturity, qualified, render, tally
from syntax import read


def digest(data):
    text = json.dumps(data, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


class ProofGate(unittest.TestCase):
    def test_only_measured_families_can_advance(self):
        levels = dict.fromkeys(CONTRACTS, 3)
        levels.update({"integer-lines": 2, "graph-colorings": 3, "finite-sets": None})
        observed = {}

        def receipt(source, names):
            observed["source"] = source
            return {"axioms": dict.fromkeys(names, [])}

        with patch("standard.proofs.check", side_effect=receipt):
            earned, proofs = discharge(levels)
        self.assertEqual(len(proofs["axioms"]), 8)
        self.assertEqual(earned["integer-bands"], 5)
        self.assertEqual(earned["integer-lines"], 2)
        self.assertEqual(earned["graph-colorings"], 3)
        self.assertIsNone(earned["finite-sets"])
        self.assertEqual(levels["integer-bands"], 3)
        self.assertIn("∀ X : Type, Complete (Products.reference", observed["source"])
        self.assertIn("∀ n m : Nat, Composable (Lines.reference", observed["source"])

    def test_missing_proof_rejects_the_run(self):
        def incomplete(_, names):
            return {"axioms": dict.fromkeys(names[:-1], [])}

        with patch("standard.proofs.check", side_effect=incomplete):
            with self.assertRaisesRegex(ValueError, "incomplete coverage proof"):
                discharge(dict.fromkeys(CONTRACTS, 3))
        with patch("standard.proofs.check", side_effect=RuntimeError("kernel rejected proof")):
            with self.assertRaisesRegex(RuntimeError, "kernel rejected"):
                discharge(dict.fromkeys(CONTRACTS, 3))


class Standard(unittest.TestCase):
    def setUp(self):
        # The real dual-kernel gate runs in measure.py. Unit tests isolate the benchmark grade.
        mock = patch("standard.report.discharge", side_effect=lambda levels: (levels, {}))
        mock.start()
        self.addCleanup(mock.stop)
        self.catalog = read("standard/catalog.json")
        self.suites = read("standard/benchmarks.json")
        self.suite = {s["id"]: s for s in self.suites}
        # Synthetic outcomes for grading tests only, never read by the CLI.
        self.runs = {
            s["id"]: {
                "proof": "verified" if s["tier"] == "core" or "steps" in s["template"] else None,
                "rows": [
                    ["refuted" if q in e["refute"] else "answer" for q in roles(s)]
                    for e in s["expect"]
                ],
            }
            for s in self.suites
        }

    def report(self):
        return build(self.catalog, self.suites, self.runs)

    def test_edition_one_scope(self):
        # Changing the denominator, workload or expectations requires an explicit review.
        validate(self.catalog, self.suites)
        self.assertEqual(self.catalog["edition"], 1)
        self.assertEqual(
            digest(self.catalog), "211b7e47f519d7c7d8bf13a97b91dae7e219dcd93c0c76c5c1c67e9bd352dc2a"
        )
        self.assertEqual(
            digest(self.suites), "429559b7a0c8b4c9bd1aa9e012dfb5a2523c06ab13cdd1e11e1dd46c84fba058"
        )
        self.assertEqual(len(self.report()["levels"]), 66)
        self.assertEqual(self.report()["operational"]["attempts"], 156)

    def test_repeated_values_do_not_buy_breadth(self):
        tests = self.report()["benchmarks"]
        self.assertEqual(tests["roots"]["form"], tests["large-square"]["form"])
        self.assertEqual(tests["bounds"]["form"], tests["wide"]["form"])
        self.assertNotEqual(tests["bounds"]["form"], tests["translated"]["form"])
        self.runs["roots"]["tier"] = "probe"
        with self.assertRaisesRegex(ValueError, "unexpected evidence"):
            self.report()

    def test_invalid_workloads(self):
        s = self.suite["bounds"]
        for bad in (
            [s, s],
            [s, dict(s, id="renamed")],
            [dict(s, family="unknown")],
            [dict(s, expect=[])],
            [dict(s, expect=[dict(count=True, refute=[])] * 3)],
            [dict(s, template=dict(s["template"], parameters={"n": [1, 1, 1]}))],
            [dict(s, template=dict(s["template"], questions=s["template"]["questions"][:-1]))],
        ):
            with self.assertRaises(ValueError):
                validate(self.catalog, bad)

    def test_cumulative_levels(self):
        tests = self.report()["benchmarks"]
        core, edge, scale = (tests[k] for k in ("roots", "neighbors", "large-square"))
        self.assertIsNone(maturity([]))
        self.assertEqual(maturity([dict(scale, rows=[["search"]])]), 0)
        self.assertEqual(maturity([scale] * 100), 1)
        self.assertEqual(maturity([core, edge]), 2)
        self.assertEqual(maturity([core, edge, scale]), 3)
        # One universal proof and any number of examples never establish completeness.
        self.assertEqual(maturity([core, edge, scale] * 100), 3)
        core["proof"] = "timeout"
        self.assertEqual(maturity([core, edge, scale]), 1)
        self.assertFalse(qualified(core))

    def test_no_vacuous_promotion(self):
        tests = self.report()["benchmarks"]
        core = tests["roots"]
        self.assertEqual(
            maturity([dict(core, rows=core["rows"][:1], expect=core["expect"][:1])]), 0
        )
        core["rows"][2][-1] = "answer"
        self.assertEqual(maturity([core, tests["neighbors"], tests["large-square"]]), 2)

    def test_missing_evidence(self):
        self.runs["derive"]["proof"] = None
        with self.assertRaisesRegex(ValueError, "missing parameter proof"):
            self.report()
        self.runs["derive"]["proof"] = "verified"
        self.runs["bounds"]["rows"].pop()
        with self.assertRaisesRegex(ValueError, "incomplete observations"):
            self.report()

    def test_independent_inputs(self):
        suite = self.suite["wide"]
        wrong = public_questions(suite, 1)
        with (
            patch("standard.assess.expand", return_value=wrong),
            patch("standard.assess.propose") as solver,
        ):
            self.assertEqual(measure(suite)["rows"], [["wrong-input"]])
            solver.assert_not_called()
        p = public_questions(suite, 10**30)[0]
        self.assertEqual(p["where"][2][2], 10**30)

    def test_recognize_only_complete_evidence(self):
        p = {"ask": "count"}
        receipts = {
            name: [] for name in ("faithful", "coverage", "coherent", "correct", "released")
        }
        b = dict(
            problem=p, coverage={"status": "inhabited"}, answer=1, provenance={"axioms": receipts}
        )
        e = dict(count=1, refute=[])
        self.assertEqual(outcome(b, p, "count", e), "answer")
        self.assertEqual(outcome(dict(b, answer=True), p, "count", e), "mismatch")
        self.assertEqual(outcome(dict(b, coverage={"status": "empty"}), p, "count", e), "mismatch")
        del receipts["released"]
        self.assertEqual(outcome(b, p, "count", e), "unverified")
        b["provenance"]["axioms"] = {name: [] for name in ("faithful", "coverage", "refuted")}
        b.pop("answer")
        b["refutation"] = ["two"]
        self.assertEqual(outcome(b, p, "unique", dict(count=2, refute=["unique"])), "refuted")
        self.assertEqual(outcome(b, p, "unique", e), "mismatch")

    def test_failed_checks_stay_in_denominator(self):
        s = self.suite["coloring"]
        for func, error, status, generated, proposed in [
            ("expand", ValueError(), "input", 0, 0),
            ("propose", ValueError(), "search", 1, 0),
            ("propose", TimeoutError(), "search-timeout", 1, 0),
            ("check_cases", RuntimeError("lean timed out"), "timeout", 1, 1),
            ("check_cases", ValueError(), "unverified", 1, 1),
        ]:
            with patch("standard.assess." + func, side_effect=error):
                r = measure(s)
            self.assertEqual(r["rows"], [[status]])
            self.assertEqual(qualified(dict(r, tier="probe")), status in ("input", "search"))
            self.assertFalse(qualified(dict(r, tier="scale")))
            self.assertEqual(
                tally([r]),
                dict(
                    attempts=1,
                    generated=generated,
                    proposed=proposed,
                    certified=0,
                    matched=0,
                    refutations=0,
                ),
            )

    def test_snapshots_and_failure(self):
        report = self.report()
        table = render(self.catalog, self.suites, report)
        self.assertEqual(json.loads(machine(report)), report)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "standard").mkdir()
            for filename in ("COVERAGE.md", "standard/results.json"):
                publish(report, table, mode="write", root=root)
                publish(report, table, mode="check", root=root)
                (root / filename).write_text("stale")
                with self.assertRaisesRegex(ValueError, "stale"):
                    publish(report, table, mode="check", root=root)
            report["benchmarks"]["coloring"]["rows"] = [["mismatch"]]
            with self.assertRaisesRegex(ValueError, "coloring"):
                publish(report, table, mode="write", root=root)
            self.assertEqual((root / "standard/results.json").read_text(), "stale")
