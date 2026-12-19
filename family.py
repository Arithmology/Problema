"""Finite parameter grids over public problem templates."""

from itertools import product
import argparse
import json
import sys

from finite import MAX_STATES, dimensions, volume
from generate import propose
from syntax import integer, keys, problem, read, require
from verify import check_cases


def expand(f):
    require(type(f) is dict)
    shared = ("where", "domains") if "domains" in f else ("where",)
    keys(f, "parameters", "questions", *shared)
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
        if type(t) is dict:
            return {k: fill(v) for k, v in t.items()}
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
            require(type(query) is dict and "where" not in query and "domains" not in query)
            p = {**{k: fill(f[k]) for k in shared}, **fill(query)}
            rows.append(problem(p))
    require(used == params.keys(), "unused parameter")
    return rows


def certify(problems):
    """Nothing leaves the batch until every claim in it passes both kernels."""
    rows, batch, work = [], [], 0
    for p in problems:
        size = volume(dimensions(p["domains"])) if "domains" in p else 1
        if len(batch) == 32 or work + size > MAX_STATES:
            rows.extend(bundle for bundle, _ in check_cases(batch))
            batch, work = [], 0
        batch.append((p, propose(p)))
        work += size
    if batch:
        rows.extend(bundle for bundle, _ in check_cases(batch))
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
