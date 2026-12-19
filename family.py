"""Finite parameter grids over public problem templates."""

from itertools import product
import argparse
import json
import sys

from generate import propose
from replay import check
from syntax import integer, keys, problem, read, require
from verify import HEADER, declarations


def expand(f):
    keys(f, "parameters", "where", "questions")
    params, questions = f["parameters"], f["questions"]
    require(type(params) is dict and len(params) <= 8)
    require(type(questions) is list and questions)
    size = len(questions)
    for var, domain in params.items():
        require(var.isidentifier() and type(domain) is list and domain)
        for n in domain:
            integer(n)
        size *= len(domain)
    require(size <= 512, "at most 512 instantiations per grid")
    used = set()

    def fill(t):
        if type(t) is list:
            return [fill(x) for x in t]
        if type(t) is str and t.startswith("$"):
            name = t[1:]
            require(name in params, f"unbound parameter {name}")
            used.add(name)
            return binding[name]
        return t

    rows = []
    for values in product(*params.values()):
        binding = dict(zip(params, values))
        for query in questions:
            require(type(query) is dict and "where" not in query)
            p = {"where": fill(f["where"]), **{k: fill(v) for k, v in query.items()}}
            rows.append(problem(p))
    require(used == params.keys(), "unused parameter")
    return rows


def certify(problems):
    """Nothing leaves the batch until every claim in it passes both kernels."""
    rows = []
    for start in range(0, len(problems), 32):
        source = HEADER
        for i, p in enumerate(problems[start : start + 32], start):
            bundle = propose(p)
            body, _ = declarations(p, bundle, index=i)
            source += body
            rows.append(bundle)
        check(source)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("template")
    args = parser.parse_args()
    rows = certify(expand(read(args.template)))
    for row in rows:
        print(json.dumps(row, separators=(",", ":")))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, RecursionError) as err:
        sys.exit(f"unverified: {err}")
