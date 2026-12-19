"""Untrusted search. The CLI never publishes an unchecked proposal."""

import argparse
import json
import math
import sys

from syntax import problem, read


def norm(e):
    match e:
        case ["free"]:
            return [None, None]
        case ["le", a, b]:
            if a > 0:
                return [None, b // a]
            if a < 0:
                return [-(b // -a), None]
            return [None, None] if b >= 0 else [1, 0]
        case ["and", p, q]:
            return [
                f((i for i in pair if i is not None), default=None)
                for f, pair in zip((max, min), zip(norm(p), norm(q)))
            ]
        case ["move", k, p]:
            return [None if x is None else x + k for x in norm(p)]
        case ["reflect", p]:
            return [None if x is None else -x for x in reversed(norm(p))]
        case ["square", n]:
            return math.isqrt(max(n, 0))
    raise ValueError("invalid predicate")


def propose(p):
    """Return a conjectured proof or a conjectured refutation of coherence."""
    problem(p)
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
    result = {"problem": p, "normal": cert}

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
    args = parser.parse_args()
    from verify import check_cases

    p = problem(read(args.problem))
    [(checked, status)] = check_cases([(p, propose(p))])
    print(json.dumps(checked, indent=2))
    print(status, file=sys.stderr)
    if "refutation" in checked:
        sys.exit(2)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, RecursionError) as err:
        sys.exit(f"unverified: {err}")
