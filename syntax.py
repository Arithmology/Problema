"""Public data grammar. Only validated integers and fixed tokens can reach Lean."""

from dataclasses import dataclass
import json
from pathlib import Path

MAX_BYTES = 65536
MAX_INTEGER = 10**30
QUERIES = ("one", "unique", "all", "min", "max", "classify", "count", "prove-le")


def require(ok, message="malformed evidence"):
    if not ok:
        raise ValueError(message)


def keys(obj, *names):
    require(type(obj) is dict and obj.keys() == set(names), f"expected fields {names}")


@dataclass(frozen=True)
class Parameter:
    """An internal bound integer. JSON cannot construct a parameter object."""

    index: int

    def term(self):
        require(type(self.index) is int and 0 <= self.index < 8)
        return f"_p{self.index}"


def integer(x):
    if type(x) is Parameter:
        return x
    require(type(x) is int and abs(x) <= MAX_INTEGER, "expected integer within ±10^30")
    return x


def read(path):
    def unique(items):
        require(len(items) == len(dict(items)), "duplicate JSON key")
        return dict(items)

    with Path(path).open("rb") as f:
        data = f.read(MAX_BYTES + 1)
    require(len(data) <= MAX_BYTES, "input exceeds 64 KiB")
    return json.loads(data.decode("utf8"), object_pairs_hook=unique)


def problem(p, *, symbolic=False):
    require(type(p) is dict and "ask" in p, "expected a question")
    if "integers" in p:
        from systems import model

        model(p)
        return p
    if "domains" in p:
        from finite import model

        model(p, symbolic=symbolic)
        return p
    require(p["ask"] in QUERIES, "unknown question")
    if p["ask"] == "prove-le":
        keys(p, "ask", "where", "bound")
        integer(p["bound"])
    else:
        keys(p, "ask", "where")
    nodes = 0

    def visit(e, depth):
        nonlocal nodes
        nodes += 1
        require(depth <= 12 and nodes <= 63, "constraint too large")
        match e:
            case ["free"]:
                return
            case ["le", a, b]:
                integer(a)
                integer(b)
            case ["and", l, r]:
                visit(l, depth + 1)
                visit(r, depth + 1)
            case ["move", k, sub]:
                integer(k)
                visit(sub, depth + 1)
            case ["reflect", sub]:
                visit(sub, depth + 1)
            case _:
                raise ValueError("invalid integer expression")

    match p["where"]:
        case ["square", n]:
            integer(n)
        case e:
            visit(e, 1)
    return p


def number(x):
    """Internal bounds can sum up to 63 source constants, plus one witness."""
    if type(x) is Parameter:
        return x.term()
    require(type(x) is int and abs(x) <= 64 * MAX_INTEGER, "invalid proof integer")
    return f"({x} : Int)"


def answer(query, a):
    """Translate a candidate to a closed, typed mathematical object."""
    if query in ("one", "unique", "min", "max"):
        return number(a)
    if query == "all":
        match a:
            case ["span", l, h]:
                lower = "True" if l is None else f"{number(l)} ≤ _x"
                upper = "True" if h is None else f"_x ≤ {number(h)}"
                return f"(fun _x : Int => {lower} ∧ {upper})"
            case ["set", *xs] if len(xs) <= 32:
                body = " ∨ ".join([f"_x = {number(x)}" for x in xs] + ["False"])
                return f"(fun _x : Int => {body})"
    if query == "classify" and a in ("empty", "singleton", "boundedMany", "unbounded"):
        return f"Ask.Shape.{a}"
    if query == "count":
        if a == "infinite":
            return "(none : Option Nat)"
        require(type(a) is int and 0 <= a <= 128 * MAX_INTEGER + 1)
        return f"(some {a} : Option Nat)"
    if query == "prove-le" and a is True:
        return "()"
    raise ValueError("wrong answer type")
