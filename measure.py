"""Replay the mathematical coverage standard and regenerate or check its register."""

import argparse
import json
from pathlib import Path
import sys

from standard.assess import measure, validate
from standard.report import build, qualified, render
from syntax import read

ROOT = Path(__file__).resolve().parent


def machine(report):
    """Keep the per-template rows together for readable, deterministic diffs."""
    lines = ["{"]
    for key in ("edition", "levels", "operational", "proofs"):
        value = json.dumps(report[key], indent=2).replace("\n", "\n  ")
        lines.append(f'  "{key}": {value},')
    lines.append('  "benchmarks": {')
    entries = [
        f"    {json.dumps(name)}: {json.dumps(data)}" for name, data in report["benchmarks"].items()
    ]
    lines.extend([",\n".join(entries), "  }", "}"])
    return "\n".join(lines) + "\n"


def publish(report, table, *, mode, root=ROOT):
    data = machine(report)
    if mode == "json":
        print(data, end="")
    elif mode == "show":
        print(table, end="")
    failed = [name for name, r in report["benchmarks"].items() if not qualified(r)]
    if failed:
        raise ValueError(f"unverified or unexpected results in {', '.join(failed)}")
    if mode in ("write", "check"):
        for path, content in (
            (root / "COVERAGE.md", table),
            (root / "standard/results.json", data),
        ):
            if mode == "write":
                path.write_bytes(content.encode())
            elif not path.exists() or path.read_bytes() != content.encode():
                raise ValueError(
                    f"stale {path.name}, run python3 measure.py --write and review the diff"
                )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument(
        "--check",
        action="store_const",
        dest="mode",
        const="check",
        help="fail if either checked-in table is stale",
    )
    modes.add_argument(
        "--write",
        action="store_const",
        dest="mode",
        const="write",
        help="refresh COVERAGE.md and standard/results.json",
    )
    modes.add_argument(
        "--json",
        action="store_const",
        dest="mode",
        const="json",
        help="print live machine-readable results",
    )
    parser.add_argument(
        "--summary", type=Path, help="append the live Markdown report to a CI summary"
    )
    parser.set_defaults(mode="show")
    args = parser.parse_args()
    catalog = read(ROOT / "standard/catalog.json")
    suites = read(ROOT / "standard/benchmarks.json")
    validate(catalog, suites)
    runs = {}
    for s in suites:
        result = measure(s)
        runs[s["id"]] = result
        print(s["id"], json.dumps(result, separators=(",", ":")), file=sys.stderr, flush=True)
    report = build(catalog, suites, runs)
    table = render(catalog, suites, report)
    if args.summary:
        with args.summary.open("a", encoding="utf-8") as file:
            file.write(table)
    publish(report, table, mode=args.mode)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, RuntimeError, RecursionError) as err:
        sys.exit(f"coverage check failed: {err}")
