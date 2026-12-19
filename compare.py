"""Find a distinguishing assignment for two readings of the same question."""

import argparse
from itertools import chain, product
import json
from pathlib import Path
import sys

import eliminate
from fidelity import literal, tuple_term
from finite import dimensions, kind
from generate import evaluate, norm
from replay import check
from syntax import problem, read, require
from verify import HEADER, declarations


def finite_rows(left, right):
    a, b = dimensions(left["domains"]), dimensions(right["domains"])
    require(
        a.keys() == b.keys() and all(kind(a[k]) is kind(b[k]) for k in a),
        "different variable names or types",
    )
    for xs in chain(product(*a.values()), product(*b.values())):
        yield dict(zip(a, xs))


def integer_rows(left, right):
    # Constant truth between consecutive endpoints. Probe both sides of each.
    cuts = {0}
    for p in (left, right):
        e = p["where"]
        if e[0] == "square":
            root = norm(e)
            cuts.update((root, -root))
        else:
            cuts.update(x for x in norm(e) if x is not None)
        if "bound" in p:
            cuts.add(p["bound"])
    return (
        {"x": x}
        for x in sorted({c + i for c in cuts for i in (-1, 0, 1)}, key=lambda n: (abs(n), n))
    )


def system_rows(left, right):
    """Probe attainable endpoints, adjacent indices and claim boundaries."""
    require(set(left["integers"]) == set(right["integers"]), "different variable names")
    for p in (left, right):
        line = eliminate.eliminate(p)
        lo, hi = line.interval()
        cuts = {0, lo, hi} - {None}
        if "claim" in p:
            for form in eliminate.bounds(p["claim"]):
                a, b = line.restrict(form)
                if a:
                    cuts.add(eliminate.constant(b) // a)
        for k in sorted({i + d for i in cuts for d in (-1, 0, 1)}):
            if (lo is None or lo <= k) and (hi is None or k <= hi):
                yield line.point(k)


def observe(p):
    if "domains" in p or "integers" in p:
        axes = dimensions(p["domains"]) if "domains" in p else {}

        def values(row):
            if not all(row[k] in d for k, d in axes.items()):
                return {"scope": False}
            result = {"scope": True, "rule": evaluate(p["where"], row)}
            if result["rule"]:
                for key in ("cost", "claim"):
                    if key in p:
                        result[key] = evaluate(p[key], row)
            return result
    else:
        test = norm(p["where"])

        def values(row):
            x = row["x"]
            if p["where"][0] == "square":
                ok = x * x == p["where"][1]
            else:
                lo, hi = test
                ok = (lo is None or lo <= x) and (hi is None or hi >= x)
            result = {"rule": ok}
            if ok and "bound" in p:
                result["claim"] = x <= p["bound"]
            return result

    return values


def distinguish(left, right):
    problem(left)
    problem(right)
    require(left["ask"] == right["ask"], "different question types")
    require(("domains" in left) == ("domains" in right), "different domain languages")
    require(("integers" in left) == ("integers" in right), "different domain languages")
    rows = finite_rows if "domains" in left else system_rows if "integers" in left else integer_rows
    a, b = observe(left), observe(right)
    for row in rows(left, right):
        x, y = a(row), b(row)
        for key in x:
            if x[key] != y[key]:
                return key, row, x[key], y[key]
    raise ValueError("no distinguishing assignment found")


def compare(left, right, emit=None):
    """Only publish a proposed difference after checking the exact row in both kernels."""
    key, row, a, b = distinguish(left, right)
    axes = (
        dimensions(left["domains"])
        if "domains" in left
        else {x: range(1) for x in sorted(left.get("integers", ["x"]))}
    )
    require(row.keys() == axes.keys() and all(type(row[k]) is kind(d) for k, d in axes.items()))
    point = tuple_term([literal(row[k]) for k in axes])
    source, targets = HEADER, []
    for i, p in enumerate((left, right)):
        code, _, names = declarations(p, {"problem": p}, "fidelity", i)
        source += code
        targets.extend(names)
    goals = []
    unfold = ["Case0.reference", "Case1.reference"]
    if key == "cost":
        require(type(a) is int and type(b) is int)
        goals.append(f"{literal(a)} ≠ {literal(b)}")
        unfold.append("Question.costs")
    else:
        require(type(a) is bool and type(b) is bool and a != b)
    if key in ("cost", "claim"):
        unfold.append("Meaning.feasible")
    if key == "claim":
        unfold.append("Question.asserts")
    if key == "scope" or (key == "rule" and "domains" in left):
        unfold.append("Meaning.inScope")
    for i, value in enumerate((a, b)):
        ref = f"Case{i}.reference"
        if key in ("claim", "cost"):
            goals.append(f"{ref}.feasible {point}")
        if key == "cost":
            goals.append(f"{ref}.question.costs {point} {literal(value)}")
            continue
        if key == "rule":
            if "domains" in left:
                goals.append(f"{ref}.inScope {point}")
            prop = f"{ref}.rule {point}"
        elif key == "scope":
            prop = f"{ref}.inScope {point}"
        else:
            require(key == "claim")
            prop = f"{ref}.question.asserts {point}"
        goals.append(f"({prop})" if value else f"¬ ({prop})")
    source += "theorem difference : " + " ∧ ".join(goals) + " := by\n"
    source += f"  dsimp only [{', '.join(unfold)}] <;> decide\n"
    report = check(source, [*targets, "difference"])
    if emit:
        with Path(emit).open("x", encoding="utf8") as file:
            file.write(source)
    return dict(field=key, assignment=row, left=a, right=b, provenance=report)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("left")
    cli.add_argument("right")
    cli.add_argument("--emit")
    args = cli.parse_args()
    try:
        print(json.dumps(compare(read(args.left), read(args.right), args.emit), indent=2))
    except (ValueError, OSError, RuntimeError, RecursionError) as err:
        sys.exit(f"inconclusive: {err}")
