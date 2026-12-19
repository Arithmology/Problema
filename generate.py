"""Untrusted search. The CLI never publishes an unchecked proposal."""

import argparse
import json
from itertools import product
import sys

import eliminate
from finite import MAX_ANSWERS, dimensions
from syntax import problem, read, require
from search import evaluate, norm, observation


def finite_proposal(p):
    axes = dimensions(p["domains"])
    q = p["ask"]
    rows = (dict(zip(axes, xs)) for xs in product(*axes.values()))
    good = [row for row in rows if evaluate(p["where"], row)]

    result = {"problem": p, "coverage": observation(good[0] if good else None)}

    def issue(a, proof, coherence=None):
        return {**result, "coherence": coherence or ["total"], "answer": a, "validity": proof}

    def refute(*args):
        return {**result, "refutation": list(args)}

    if q in ("one", "unique", "min", "max") and not good:
        return refute("empty")
    if q == "one":
        return issue(good[0], ["member"], ["exists", good[0]])
    if q == "unique":
        if len(good) > 1:
            return refute("two", *good[:2])
        return issue(good[0], ["member"], ["unique"])
    if q == "count":
        return issue(len(good), ["count"])
    if q == "all":
        require(len(good) <= MAX_ANSWERS, "too many assignments to list")
        return issue(good, ["extensional"])
    if q == "classify":
        if not good:
            return issue("empty", ["empty"])
        if len(good) == 1:
            return issue("singleton", ["unique"])
        return issue("boundedMany", ["two", *good[:2]])
    if q in ("min", "max"):
        best = min if q == "min" else max
        x = best(good, key=lambda row: evaluate(p["cost"], row))
        return issue(x, ["optimal"], ["optimum", x])
    for row in good:
        if not evaluate(p["claim"], row):
            return refute("counterexample", row)
    return issue(True, ["universal"], ["universal"])


def propose(p):
    """Return a conjectured proof or a conjectured refutation of coherence."""
    problem(p)
    if "integers" in p:
        line = eliminate.eliminate(p)
        result = {"problem": p, "coverage": observation(eliminate.support(line))}
        value = eliminate.solve(p, line)
        if value is None:
            return {**result, "refutation": ["reduce"]}
        code = ["reduce"]
        if p["ask"] in ("one", "unique"):
            code = ["member"]
        elif p["ask"] in ("min", "max"):
            code = ["optimal", value]
        elif p["ask"] == "all":
            code = ["image"]
        return {**result, "coherence": ["reduce"], "answer": value, "validity": code}
    if "domains" in p:
        return finite_proposal(p)
    q, e = p["ask"], p["where"]
    cert = norm(e)
    nonlinear = e[0] == "square"
    if nonlinear:
        xs = sorted({-cert, cert}) if cert * cert == e[1] else []
        lo, hi = (xs[0], xs[-1]) if xs else (1, 0)
    else:
        lo, hi = cert
    infinite = lo is None or hi is None
    empty = not infinite and lo > hi
    first = lo if lo is not None else (hi if hi is not None else 0)
    other = (
        hi
        if hi is not None and hi != first
        else first + (-1 if lo is None and hi is not None else 1)
    )
    result = {"problem": p, "normal": cert, "coverage": observation(None if empty else first)}

    def refute(*args):
        return {**result, "refutation": list(args)}

    def issue(a, proof, coherence=None):
        return {**result, "coherence": coherence or ["total"], "answer": a, "validity": proof}

    if q in ("one", "unique", "min", "max") and empty:
        return refute("empty")
    if q == "one":
        return issue(first, ["member"], ["exists", first])
    if q == "unique":
        if infinite or lo != hi:
            return refute("two", first, other)
        return issue(lo, ["member"], ["unique", lo])
    if q in ("min", "max"):
        a = lo if q == "min" else hi
        if a is None:
            return refute("improve")
        return issue(a, ["optimal"], ["optimum", a])
    if q == "all":
        return issue(
            ["set", *xs] if nonlinear else (["set"] if empty else ["span", lo, hi]), ["extensional"]
        )
    if q == "classify":
        if infinite:
            return issue("unbounded", ["escape", first, 1 if hi is None else -1])
        if empty:
            return issue("empty", ["empty"])
        if lo == hi:
            return issue("singleton", ["unique", lo])
        return issue("boundedMany", ["bounded", lo, hi])
    if q == "count":
        if infinite:
            return issue("infinite", ["ray", first, 1 if hi is None else -1])
        if empty:
            return issue(0, ["enumerate", 0])
        if nonlinear and lo != hi:
            return issue(2, ["pair", lo, hi])
        return issue(hi - lo + 1, ["enumerate", lo])
    if q == "prove-le":
        b = p["bound"]
        if hi is None:
            return refute("counterexample", max(first, b + 1))
        if not empty and hi > b:
            return refute("counterexample", hi)
        return issue(True, ["upper"], ["upper"])
    raise ValueError("unhandled question")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument(
        "--require-coverage", action="store_true", help="require a feasible assignment"
    )
    args = parser.parse_args()
    from verify import check_cases

    p = problem(read(args.problem))
    [(checked, status)] = check_cases([(p, propose(p))], require_coverage=args.require_coverage)
    print(
        json.dumps(checked, separators=(",", ":"))
        if "domains" in p or "integers" in p
        else json.dumps(checked, indent=2)
    )
    print(status, file=sys.stderr)
    if "refutation" in checked:
        sys.exit(2)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, RecursionError) as err:
        sys.exit(f"unverified: {err}")
