"""Translate the decoded wording independently of both solver backends.

All inputs have passed the public grammar. This module never uses a solver,
a submitted witness, the primary expression compiler or its domain expansion.
"""

import json
from functools import reduce

import language
from syntax import Parameter, require


def readback(p, supplied=None):
    text = language.render(p) if supplied is None else supplied
    ref = language.parse(text)
    require(
        json.dumps(ref, sort_keys=True) == json.dumps(p, sort_keys=True),
        "fidelity wording changes the public problem",
    )
    return text, ref


def literal(x):
    if type(x) is Parameter:
        return x.term()
    if type(x) is bool:
        return "Bool.true" if x else "Bool.false"
    if type(x) is int:
        return f"(Int.ofNat {x})" if x >= 0 else f"(Int.negSucc {-x - 1})"
    # The grammar restricts labels to printable ASCII.
    return '"' + "".join("\\x%02x" % b for b in x.encode("ascii")) + '"'


def tuple_term(parts):
    if len(parts) == 1:
        return parts[0]
    return "(" + ", ".join(parts) + ")"


def term(e, names):
    if type(e) is not list:
        return literal(e)
    op, *args = e
    if op == "var":
        return names[args[0]]
    if op == "table":
        columns, rows = args
        key = tuple_term([term(x, names) for x in columns])
        entries = [tuple_term([literal(x) for x in row]) for row in rows]
        return f"(decide ({key} ∈ [{', '.join(entries)}]))"
    xs = [term(x, names) for x in args]
    first = xs[0]
    if op == "distinct":
        return f"(decide (List.Nodup [{', '.join(xs)}]))"
    if op == "abs":
        return f"(Int.ofNat (Int.natAbs {first}))"
    if op == "not":
        return f"(Bool.not {first})"
    if op == "if":
        return f"(if {first} = true then {xs[1]} else {xs[2]})"
    if op == "implies":
        return f"(Bool.or (Bool.not {first}) {xs[1]})"
    folds = {
        "and": "Bool.and",
        "or": "Bool.or",
        "mul": "Int.mul",
        "add": "Int.add",
        "sub": "Int.sub",
        "mod": "Int.emod",
    }
    if op in folds:
        return reduce(lambda a, b: f"({folds[op]} {a} {b})", xs)
    a, b = xs
    if op in ("min", "max"):
        left, right = ("_a", "_b") if op == "min" else ("_b", "_a")
        return f"(let _a := {a}; let _b := {b}; if _a ≤ _b then {left} else {right})"
    if op in ("gt", "ge"):
        a, b = b, a
    rel = {"eq": "=", "ne": "≠", "le": "≤", "lt": "<", "gt": "<", "ge": "≤"}[op]
    return f"(decide ({a} {rel} {b}))"


def integer_rule(e, x):
    match e:
        case ["free"]:
            return "True"
        case ["square", n]:
            return f"(Int.mul {x} {x} = {literal(n)})"
        case ["le", a, b]:
            return f"(Int.mul {literal(a)} {x} ≤ {literal(b)})"
        case ["and", l, r]:
            return f"({integer_rule(l, x)} ∧ {integer_rule(r, x)})"
        case ["move", k, sub]:
            return integer_rule(sub, f"(Int.sub {x} {literal(k)})")
        case ["reflect", sub]:
            return integer_rule(sub, f"(Int.neg {x})")
    raise ValueError("invalid integer meaning")


def reference(p):
    """Pattern-bind named coordinates. The primary translation uses tuple projections."""
    q = p["ask"]
    if "domains" in p or "integers" in p:
        names, types, domains = {}, [], []
        for i, name in enumerate(sorted(p.get("domains", p.get("integers")))):
            v = names[name] = f"_v{i}"
            if "integers" in p:
                types.append("Int")
                continue
            d = p["domains"][name]
            if type(d) is list:
                t = type(d[0]) if d else int
                types.append({bool: "Bool", int: "Int", str: "String"}[t])
                domains.append(f"({v} ∈ [{', '.join(map(literal, d))}])")
            else:
                lo, hi = d["range"]
                types.append("Int")
                domains.append(f"({v} ≥ {literal(lo)} ∧ {v} ≤ {literal(hi)})")
        row = " × ".join(types) or "Unit"
        bind = (
            f"fun _r => let {tuple_term(list(names.values()))} := _r; " if names else "fun _r => "
        )
        scope = f"(some ({bind}{' ∧ '.join(domains) or '_r ∈ [()]'}))"
        if "integers" in p:
            scope = "none"
        rule = f"({bind}{term(p['where'], names)} = true)"
        if q in ("min", "max"):
            ask = f"(.{q} ({bind}{term(p['cost'], names)}))"
        elif q == "prove":
            ask = f"(.prove ({bind}{term(p['claim'], names)} = true))"
        elif q == "classify" and "integers" in p:
            ask = ".classifySize"
        else:
            ask = "." + q
    else:
        row, scope = "Int", "none"
        rule = f"(fun _x => {integer_rule(p['where'], '_x')})"
        if q == "prove-le":
            ask = f"(.prove (fun x => {literal(p['bound'])} ≥ x))"
        elif q in ("min", "max"):
            ask = f"(.{q} (fun x => x))"
        else:
            ask = ".classifyInt" if q == "classify" else "." + q
    return f"def reference := Meaning.mk (X := {row}) {scope} {rule} {ask}\n"
