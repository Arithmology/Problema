"""Untrusted search. The CLI never publishes an unchecked proposal."""

import argparse
import json
from itertools import product
import math
import operator
import sys

from finite import MAX_ANSWERS, dimensions
from syntax import problem, read, require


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


def evaluate(e, row):
    """Direct interpretation on Python values, independent of the Lean proof."""
    if type(e) is not list:
        return e
    op, *args = e
    if op == "var":
        return row[args[0]]
    if op == "table":
        columns, allowed = args
        return [evaluate(x, row) for x in columns] in allowed
    xs = [evaluate(x, row) for x in args]
    match op:
        case "if":
            return xs[1] if xs[0] else xs[2]
        case "and":
            return all(xs)
        case "or":
            return any(xs)
        case "not":
            return not xs[0]
        case "implies":
            return not xs[0] or xs[1]
        case "distinct":
            return len(xs) == len(set(xs))
        case "add":
            return sum(xs)
        case "mul":
            return math.prod(xs)
        case "abs":
            return abs(xs[0])
    return {
        "eq": operator.eq,
        "ne": operator.ne,
        "gt": operator.gt,
        "ge": operator.ge,
        "lt": operator.lt,
        "le": operator.le,
        "sub": operator.sub,
        "mod": operator.mod,
        "min": min,
        "max": max,
    }[op](*xs)


def finite_proposal(p):
    axes = dimensions(p["domains"])
    q = p["ask"]
    rows = (dict(zip(axes, xs)) for xs in product(*axes.values()))
    good = [row for row in rows if evaluate(p["where"], row)]

    def issue(a, proof, coherence=None):
        return {"problem": p, "coherence": coherence or ["total"], "answer": a, "validity": proof}

    def refute(*args):
        return {"problem": p, "refutation": list(args)}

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
    print(
        json.dumps(checked, separators=(",", ":"))
        if "domains" in p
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
