"""Untrusted search for values. Every proposed observation is rechecked in Lean."""

from itertools import product
import math
import operator

import eliminate
from finite import dimensions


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


def observation(x):
    return {"status": "empty"} if x is None else {"status": "inhabited", "witness": x}


def support(p):
    """Propose coverage without solving the question or using a submitted answer."""
    e = p["where"]
    if "integers" in p:
        return observation(eliminate.support(eliminate.eliminate(p)))
    if "domains" in p:
        axes = dimensions(p["domains"])
        for xs in product(*axes.values()):
            row = dict(zip(axes, xs))
            if evaluate(e, row):
                return observation(row)
        return observation(None)
    if e[0] == "square":
        k = norm(e)
        return observation(-k if k * k == e[1] else None)
    lo, hi = norm(e)
    if lo is None:
        return observation(hi if hi is not None else 0)
    return observation(lo if hi is None or lo <= hi else None)
