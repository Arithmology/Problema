"""Untrusted integer elimination. A proposed affine line must pass three Lean proofs.

A form is a sparse linear combination. Strings are coordinates, None is the unit,
Parameters are bound integers, and integer keys name earlier parameter quotients.
All variable changes use integer coefficients. Division only affects the origin.
"""

from dataclasses import dataclass
from functools import reduce

from syntax import Parameter, integer, require


def add(a, b):
    result = a.copy()
    for x, v in b.items():
        result[x] = result.get(x, 0) + v
        if not result[x]:
            del result[x]
    return result


def scale(n, a):
    result = {x: n * v for x, v in a.items()} if n else {}
    require(
        all(v.bit_length() <= 512 for v in result.values()), "elimination coefficients too large"
    )
    return result


def sub(a, b):
    return add(a, scale(-1, b))


def substitute(a, mapping):
    return reduce(add, (scale(v, mapping.get(x, {x: 1})) for x, v in a.items()), {})


def affine(e):
    if type(e) is Parameter:
        return {e: 1}
    if type(e) is int:
        return scale(integer(e), {None: 1})
    match e:
        case ["var", x]:
            return {x: 1}
        case ["add", *args]:
            return reduce(add, map(affine, args))
        case ["sub", a, b]:
            return sub(affine(a), affine(b))
        case ["mul", *args]:
            value = {None: 1}
            for term in map(affine, args):
                if term.keys() <= {None}:
                    value = scale(term.get(None, 0), value)
                else:
                    require(value.keys() <= {None}, "expected fixed integer multipliers")
                    value = scale(value.get(None, 0), term)
            return value
    raise ValueError("expected an affine integer term")


def bounds(e):
    """Yield affine forms constrained to be at most zero."""
    match e:
        case ["and", *children]:
            for child in children:
                yield from bounds(child)
        case ["eq", a, b]:
            f = sub(affine(a), affine(b))
            yield f
            yield scale(-1, f)
        case ["le" | "lt" | "ge" | "gt" as op, a, b]:
            f = sub(affine(a), affine(b))
            if op in ("ge", "gt"):
                f = scale(-1, f)
            yield add(f, {None: 1}) if op in ("lt", "gt") else f
        case True:
            return
        case False:
            yield {None: 1}
        case _:
            raise ValueError("expected a conjunction of linear comparisons")


def constraints(e, variables, equations, cuts):
    match e:
        case ["and", *children]:
            for child in children:
                constraints(child, variables, equations, cuts)
        case ["eq", a, b]:
            if type(b) is list and b[0] == "mod":
                a, b = b, a
            if type(a) is list and a[0] == "mod":
                _, term, m = a
                # A canonical remainder determines the hidden quotient uniquely.
                aux = f"@{len(variables)}"
                variables.append(aux)
                equations.append(add(sub(affine(term), affine(b)), {aux: -m}))
                cuts.extend(bounds(["and", ["le", 0, b], ["lt", b, m]]))
            else:
                equations.append(sub(affine(a), affine(b)))
        case _:
            cuts.extend(bounds(e))


def bezout(a, b):
    """Return g,u,v with a*u + b*v = g > 0."""
    x, y, s, t = 1, 0, 0, 1
    while b:
        d, r = divmod(a, b)
        a, b, x, y, s, t = b, r, s, t, x - d * s, y - d * t
    return (a, x, y) if a > 0 else (-a, -x, -y)


@dataclass
class Line:
    origin: dict
    step: dict
    cuts: list
    quotients: list

    def restrict(self, form):
        rest = substitute(form, self.origin)
        slope = sum(form.get(x, 0) * v for x, v in self.step.items())
        return slope, scale(-1, rest)

    def interval(self, extra=()):
        """Concrete endpoints only. Unbounded sides are None."""
        lo = hi = None
        for a, rhs in [*self.cuts, *extra]:
            b = constant(rhs)
            if a > 0:
                hi = b // a if hi is None else min(hi, b // a)
            elif a < 0:
                lo = -(b // -a) if lo is None else max(lo, -(b // -a))
            elif b < 0:
                lo = 1 if lo is None else max(lo, 1)
                hi = 0 if hi is None else min(hi, 0)
        return lo, hi

    def point(self, k):
        return {x: constant(f) + self.step[x] * k for x, f in self.origin.items()}


def constant(f):
    require(f.keys() <= {None}, "unbound form")
    return f.get(None, 0)


def eliminate(p):
    names = sorted(p["integers"])
    free, eqs, cuts, quotients = names.copy(), [], [], []
    constraints(p["where"], free, eqs, cuts)
    require(len(free) <= 24, "too many quotient variables")
    rows = {x: {x: 1} for x in free}
    for equation in eqs:
        row = substitute(equation, rows)
        active = [x for x in free if x in row]
        if not active:
            continue
        pivot, *others = active
        a = row[pivot]
        for x in others:
            # This change of basis has determinant one. It zeros column x.
            b = row[x]
            g, u, v = bezout(a, b)
            change = {
                pivot: add(scale(u, {pivot: 1}), {x: -b // g}),
                x: add(scale(v, {pivot: 1}), {x: a // g}),
            }
            rows = {y: substitute(f, change) for y, f in rows.items()}
            a = g
        rhs = scale(-1 if a > 0 else 1, {x: v for x, v in row.items() if x not in free})
        g = abs(a)
        if rhs.keys() <= {None}:
            value = scale(constant(rhs) // g, {None: 1})
        elif g == 1:
            value = rhs
        else:
            value = {len(quotients): 1}
            quotients.append((rhs, g))
        rows = {y: substitute(f, {pivot: value}) for y, f in rows.items()}
        free.remove(pivot)
    require(len(free) <= 1, "more than one free integer after elimination")
    axis = free[0] if free else ""
    step = {x: rows[x].get(axis, 0) for x in names}
    origin = {x: {y: v for y, v in rows[x].items() if y != axis} for x in names}
    line = Line(origin, step, [], quotients)
    # Retain every residual equation, including divisibility and consistency guards.
    for eq in eqs:
        residual = substitute(eq, rows)
        if residual:
            require(axis not in residual, "failed to eliminate equation")
            line.cuts.extend([(0, residual), (0, scale(-1, residual))])
    for f in cuts:
        line.cuts.append(line.restrict(f))
    if not free:
        line.cuts.extend([(1, {}), (-1, {})])
    return line


def first(lo, hi):
    if lo is not None and hi is not None and hi < lo:
        return None
    return lo if lo is not None else hi if hi is not None else 0


def support(line):
    k = first(*line.interval())
    return None if k is None else line.point(k)


def solve(p, line):
    """Propose values without ever iterating through the integer interval."""
    lo, hi = line.interval()
    hit = support(line)
    q = p["ask"]
    if q == "all":
        return {"origin": line.point(0), "step": line.step, "lower": lo, "upper": hi}
    if q == "count":
        return "infinite" if lo is None or hi is None else max(0, hi - lo + 1)
    if q == "prove":
        for f in bounds(p["claim"]):
            a, b = line.restrict(f)
            violation = (-a, sub({None: -1}, b))
            if first(*line.interval([violation])) is not None:
                return None
        return True
    if q == "classify":
        if hit is None:
            return "empty"
        if lo is None or hi is None:
            return "unbounded"
        return "singleton" if lo == hi else "boundedMany"
    if q == "unique":
        return hit if lo is not None and lo == hi else None
    if q == "one" or hit is None:
        return hit
    a, _ = line.restrict(affine(p["cost"]))
    if a == 0:
        return hit
    k = lo if (a > 0) == (q == "min") else hi
    return None if k is None else line.point(k)
