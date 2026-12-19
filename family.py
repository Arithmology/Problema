"""Prove a template for all integer parameters or generate its concrete grid."""

from itertools import product
import argparse
import json
import sys

from design import derive
from finite import MAX_STATES, dimensions, volume
from generate import propose
from syntax import Parameter, problem, read, require
from templates import instantiate, templates
from symbolic import prove
from verify import check_cases


def expand(f):
    params, questions = templates(f)
    if "steps" in f:
        symbolic = {name: Parameter(i) for i, name in enumerate(sorted(params))}
        questions = [derive(q, f["steps"], symbolic)[0] for q in questions]
    used, rows = set(), []
    for values in product(*params.values()):
        binding = dict(zip(params, values))
        for query in questions:
            rows.append(problem(instantiate(query, binding, used)))
    require(used == params.keys(), "unused parameter")
    return rows


def certify(problems, *, require_coverage=False):
    """Nothing leaves the batch until every claim in it passes both kernels."""
    rows, batch, work = [], [], 0
    for p in problems:
        size = volume(dimensions(p["domains"])) if "domains" in p else 1
        if len(batch) == 32 or work + size > MAX_STATES:
            rows.extend(
                bundle for bundle, _ in check_cases(batch, require_coverage=require_coverage)
            )
            batch, work = [], 0
        batch.append((p, propose(p)))
        work += size
    if batch:
        rows.extend(bundle for bundle, _ in check_cases(batch, require_coverage=require_coverage))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("template")
    parser.add_argument(
        "--symbolic",
        action="store_true",
        help="verify for all integers instead of expanding a grid",
    )
    parser.add_argument("--check", help="replay an existing symbolic report before proceeding")
    parser.add_argument("--emit", help="write a new Lean file in symbolic mode")
    parser.add_argument(
        "--require-coverage", action="store_true", help="require a witness in every grid row"
    )
    args = parser.parse_args()
    require(not args.emit or args.symbolic, "--emit requires --symbolic")
    require(
        not args.symbolic or not args.require_coverage, "strict coverage applies to concrete rows"
    )
    template = read(args.template)
    if args.symbolic or args.check or (type(template) is dict and "steps" in template):
        expected = read(args.check) if args.check else None
        require(not args.check or type(expected) is dict, "invalid family certificate")
        report = prove(template, emit=args.emit, expected=expected)
        if args.symbolic:
            print(json.dumps(report, separators=(",", ":")))
            return
    rows = certify(expand(template), require_coverage=args.require_coverage)
    for row in rows:
        print(json.dumps(row, separators=(",", ":")))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, RecursionError) as err:
        sys.exit(f"unverified: {err}")
