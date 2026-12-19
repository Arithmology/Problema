"""Reversible, controlled mathematical wording for concrete public questions."""

import argparse
import json
from pathlib import Path
import re
import sys

from syntax import MAX_BYTES, problem, read, require

INFIX = {
    "eq": "=",
    "ne": "!=",
    "lt": "<",
    "gt": ">",
    "le": "<=",
    "ge": ">=",
    "add": "+",
    "sub": "-",
    "mul": "*",
    "mod": "mod",
    "and": "and",
    "or": "or",
    "implies": "implies",
}
QUESTIONS = {
    "one": "Find one solution.",
    "unique": "Find the unique solution.",
    "all": "Find every solution.",
    "count": "Count the solutions.",
    "classify": "Classify the solution set.",
}
X = ["var", "x"]


def integer_rule(e):
    match e:
        case ["free"]:
            return True
        case ["le", a, b]:
            return ["le", ["mul", a, X], b]
        case ["square", n]:
            return ["eq", ["mul", X, X], n]
        case ["and", a, b]:
            return ["and", integer_rule(a), integer_rule(b)]
        case ["move", k, a]:
            return ["shift", k, integer_rule(a)]
        case ["reflect", a]:
            return ["reflect", integer_rule(a)]
    raise ValueError("unknown integer rule")


def show(e):
    if type(e) is not list:
        return json.dumps(e)
    op, *args = e
    if op == "var":
        return "$" + args[0]
    if op == "table":
        return "allowed([" + ", ".join(map(show, args[0])) + "], " + json.dumps(args[1]) + ")"
    if op in INFIX:
        return "(" + f" {INFIX[op]} ".join(map(show, args)) + ")"
    return op + "(" + ", ".join(map(show, args)) + ")"


def render(p):
    q = p["ask"]
    if "integers" in p:
        lines = ["Choose an integer assignment."]
        lines.extend(f"Let ${name} be any integer." for name in p["integers"])
        rule = p["where"]
    elif "domains" in p:
        lines = ["Choose a named assignment."]
        for name, d in sorted(p["domains"].items()):
            values = json.dumps(d) if type(d) is list else f"{d['range'][0]}..{d['range'][1]}"
            lines.append(f"Let ${name} range over {values}.")
        rule = p["where"]
    else:
        lines = ["Let $x be any integer."]
        rule = integer_rule(p["where"])
    lines.append(f"Require {show(rule)}.")
    if q in ("min", "max"):
        op = "Minimize" if q == "min" else "Maximize"
        lines.append(f"{op} {show(p.get('cost', X))} over the solutions.")
    elif q in ("prove", "prove-le"):
        claim = p["claim"] if q == "prove" else ["le", X, p["bound"]]
        lines.append(f"Prove {show(claim)} for every solution.")
    else:
        lines.append(QUESTIONS[q])
    return "\n".join(lines)


# Decode the printed grammar separately. Never evaluate text as Python or Lean.
TOKEN = re.compile(
    r'\s*("(?:[^"\\]|\\.)*"|\$[^\s,()\[\]]+|-?[0-9]+|[a-z]+|[!=<>]=|[=<>+*(),\[\]-])'
)
OPERATORS = {
    "=": "eq",
    "!=": "ne",
    "<": "lt",
    ">": "gt",
    "<=": "le",
    ">=": "ge",
    "+": "add",
    "-": "sub",
    "*": "mul",
    "mod": "mod",
    "and": "and",
    "or": "or",
    "implies": "implies",
}


def parse_expr(text):
    tokens = []
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        require(m, "invalid expression token")
        tokens.append(m[1])
        pos = m.end()
    tokens.reverse()

    def take(expected=None):
        require(tokens, "incomplete expression")
        value = tokens.pop()
        require(expected is None or value == expected, "unexpected expression token")
        return value

    def expr(depth):
        require(depth <= 26, "wording too deep")  # Tables add a list level per operator.
        first = take()
        if first.startswith("$"):
            return ["var", first[1:]]
        if first[0] in '"-0123456789' or first in ("true", "false"):
            return json.loads(first)
        if first == "(":
            left = expr(depth + 1)
            op = take()
            require(op in OPERATORS)
            args = [left, expr(depth + 1)]
            while tokens and tokens[-1] == op:
                take()
                args.append(expr(depth + 1))
            take(")")
            return [OPERATORS[op], *args]
        if first == "[":
            args, end = [], "]"
        else:
            require(
                first
                in ("allowed", "distinct", "not", "if", "abs", "min", "max", "shift", "reflect")
            )
            args, end = ["table" if first == "allowed" else first], ")"
            take("(")
        if tokens and tokens[-1] != end:
            args.append(expr(depth + 1))
            while tokens and tokens[-1] == ",":
                take()
                args.append(expr(depth + 1))
        take(end)
        return args

    result = expr(1)
    require(not tokens, "extra expression tokens")
    return result


def decode_integer(e):
    match e:
        case True:
            return ["free"]
        case ["eq", ["mul", ["var", "x"], ["var", "x"]], n]:
            return ["square", n]
        case ["le", ["mul", a, ["var", "x"]], b]:
            return ["le", a, b]
        case ["and", a, b]:
            return ["and", decode_integer(a), decode_integer(b)]
        case ["shift", k, a]:
            return ["move", k, decode_integer(a)]
        case ["reflect", a]:
            return ["reflect", decode_integer(a)]
    raise ValueError("invalid single-variable constraint")


def parse(text, *, template=False):
    require(type(text) is str and len(text) <= 4 * MAX_BYTES, "invalid wording")
    lines = text.split("\n")
    require(len(lines) >= 3, "missing question")
    start, *domains, rule, question = lines
    p = {}
    if start == "Choose an integer assignment.":
        p["integers"] = []
        for line in domains:
            m = re.fullmatch(r"Let \$(\S+) be any integer\.", line)
            require(m, "invalid integer variable")
            p["integers"].append(m[1])
    elif start == "Choose a named assignment.":
        p["domains"] = {}
        for line in domains:
            m = re.fullmatch(r"Let \$(\S+) range over (.+)\.", line)
            require(m and m[1] not in p["domains"], "invalid or repeated variable")
            bounds = re.fullmatch(r"(-?\d+)\.\.(-?\d+)", m[2])
            if template:
                bounds = re.fullmatch(r"(-?\d+|\$\S+)\.\.(-?\d+|\$\S+)", m[2])
            if bounds:
                values = {"range": [v if v.startswith("$") else int(v) for v in bounds.groups()]}
            else:
                values = json.loads(m[2])
            p["domains"][m[1]] = values
    else:
        require(start == "Let $x be any integer." and not domains)
    require(rule.startswith("Require ") and rule.endswith("."))
    e = parse_expr(rule[8:-1])
    named = "domains" in p or "integers" in p
    p["where"] = e if named else decode_integer(e)
    opt = re.fullmatch(r"(Minimize|Maximize) (.+) over the solutions\.", question)
    proof = re.fullmatch(r"Prove (.+) for every solution\.", question)
    if opt:
        p["ask"] = "min" if opt[1] == "Minimize" else "max"
        cost = parse_expr(opt[2])
        if named:
            p["cost"] = cost
        else:
            require(cost == X)
    elif proof:
        claim = parse_expr(proof[1])
        if named:
            p.update(ask="prove", claim=claim)
        else:
            require(type(claim) is list and len(claim) == 3 and claim[:2] == ["le", X])
            p.update(ask="prove-le", bound=claim[2])
    else:
        p["ask"] = {
            "Find one solution.": "one",
            "Find the unique solution.": "unique",
            "Find every solution.": "all",
            "Count the solutions.": "count",
            "Classify the solution set.": "classify",
        }.get(question)
    if not template:
        problem(p)
    require(render(p) == text, "noncanonical wording")
    return p


def read_wording(path):
    with Path(path).open(encoding="utf8") as f:
        return f.read(4 * MAX_BYTES + 2).removesuffix("\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("file")
    cli.add_argument("--parse", action="store_true")
    args = cli.parse_args()
    try:
        if args.parse:
            print(json.dumps(parse(read_wording(args.file))))
        else:
            print(render(problem(read(args.file))))
    except (ValueError, OSError, RecursionError) as err:
        sys.exit(f"unverified: {err}")
