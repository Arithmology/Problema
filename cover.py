"""Audit feasibility, finite conditional branches and user-specified Boolean probes."""

import argparse
import json
import sys

from syntax import problem, read, require
from verify import check_cases


def branches(e, path, guards=()):
    """Collect both outcomes of if/implication under the enclosing branch guards."""
    if type(e) is not list:
        return
    op, *args = e
    if op == "table":
        for i, col in enumerate(args[0]):
            yield from branches(col, f"{path}/1/{i}", guards)
    elif op in ("if", "implies"):
        condition = args[0]
        yield from branches(condition, path + "/1", guards)
        for value in (True, False):
            context = (*guards, condition if value else ["not", condition])
            yield f"{path}/1={str(value).lower()}", context
            index = 1 if value else 2
            if index < len(args):
                yield from branches(args[index], f"{path}/{index + 1}", context)
    else:
        for index, arg in enumerate(args, 1):
            yield from branches(arg, f"{path}/{index}", guards)


def audit(p, probes=None, *, emit=None, require_all=False):
    """Each extra question explicitly includes the original rule in its assumptions."""
    problem(p)
    cases = {"feasible": p}
    if probes is None:
        probes = {}
    require(type(probes) is dict, "expected a map of Boolean probes")
    named = "domains" in p or "integers" in p
    require(named or not probes, "named probes require named variables")
    if named:
        for key in ("where", "claim", "cost"):
            if key in p:
                for name, guards in branches(p[key], "/" + key):
                    cases[name] = dict(p, where=["and", p["where"], *guards])
        for name, expr in probes.items():
            require(name.isidentifier() and len(name) <= 32, "invalid probe name")
            cases["probe/" + name] = dict(p, where=["and", p["where"], expr])
    require(len(cases) <= 65, "at most 64 branch outcomes and probes")
    checked = check_cases(
        [(q, {"problem": q}) for q in cases.values()],
        only="coverage",
        emit=emit,
        require_coverage=require_all,
    )
    return {name: bundle for name, (bundle, _) in zip(cases, checked)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument("--probes", help="JSON map from names to Boolean conditions")
    parser.add_argument("--emit", help="write all checked Lean proofs to a new file")
    parser.add_argument(
        "--require-all", action="store_true", help="require a witness for every condition"
    )
    args = parser.parse_args()
    probes = read(args.probes) if args.probes else {}
    require(type(probes) is dict, "invalid probes")
    print(
        json.dumps(
            audit(read(args.problem), probes, emit=args.emit, require_all=args.require_all),
            separators=(",", ":"),
        )
    )


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, RecursionError) as err:
        sys.exit(f"unverified: {err}")
