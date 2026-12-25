#!/usr/bin/env python3
"""Put the wording of a question into Problema's JSON.

    python3 translate.py questions.jsonl > stated.jsonl

There is one rule per phrase. A rule reads notation, puts a definition in
place of its name, collects like terms and clears denominators. It leaves the
arithmetic uncomputed and applies no theorem, so whatever an answer rests on is
asked of Problema. A question that no rule fits or that Problema has no form
for is recorded as a gap with its reason. The input holds identifiers and
wordings only, never a published answer.
"""
import ast
import json
import re
import sys


class Gap(Exception):
    """Why a question cannot be stated."""


# Notation

# The set writes "fourteeen" and "fourty".
ORDINALS = ("zeroth first second third fourth fifth sixth seventh eighth ninth tenth eleventh "
            "twelth thirteenth fourteenth fifteenth sixteenth seventeenth eighteenth nineteenth twentieth").split()
WORDS = {w: n for n, w in enumerate(
    ("zero one two three four five six seven eight nine ten eleven twelve thirteen fourteeen "
     "fifteen sixteen seventeen eighteen nineteen").split())}
WORDS.update({w: 10 * n for n, w in enumerate("twenty thirty fourty fifty sixty seventy eighty ninety".split(), 2)})
SCALES = {"hundred": 100, "thousand": 1000, "million": 10**6, "billion": 10**9, "trillion": 10**12}
PARTS = {"half": 2, "halves": 2, "quarter": 4, "quarters": 4}
PARTS.update({w + s: n for n, w in enumerate(ORDINALS) for s in ("", "s") if n > 2})


def numeral(text):
    """`-0.31` is -31/100, as written."""
    whole, _, places = text.partition(".")
    return ["div", int(whole + places), 10 ** len(places)] if places else int(whole)


def words(text):
    """`twenty-seven quarters`, `one hundred thousand` or a numeral."""
    if re.fullmatch(r"-?[\d.]+(/\d+)?", text):
        return expression(text)
    total = group = 0
    *rest, last = re.split(r"[- ]", text)
    if last not in PARTS:
        rest.append(last)
    for word in rest:
        if word in WORDS:
            group += WORDS[word]
        elif word == "hundred":
            group *= 100
        elif word in SCALES:
            total, group = total + group * SCALES[word], 0
        elif word != "and":
            raise Gap("wording")
    return ["div", total + group, PARTS[last]] if last in PARTS else total + group


OPERATORS = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.Div: "div", ast.Pow: "pow"}


def expression(text):
    """Python's grammar gives the notation its usual precedence."""
    text = text.strip()

    def walk(e):
        if isinstance(e, ast.Constant):
            return numeral(ast.get_source_segment(text, e))
        if isinstance(e, ast.Name):
            return ["var", e.id]
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
            return negative(walk(e.operand))
        if isinstance(e, ast.BinOp) and type(e.op) in OPERATORS:
            return [OPERATORS[type(e.op)], walk(e.left), walk(e.right)]
        if isinstance(e, ast.Call) and len(e.args) == 1:
            return ["call", e.func.id, walk(e.args[0])]
        raise Gap("wording")
    try:
        return walk(ast.parse(text, mode="eval").body)
    except (SyntaxError, ValueError, AttributeError):
        raise Gap("wording") from None


# Expressions are nested lists, already in Problema's notation except for
# `var`, `pow`, `call` and `diff`, which the functions below remove.

def head(e):
    return e[0] if isinstance(e, list) else None


def negative(e):
    return -e if isinstance(e, int) else e[1] if e[0] == "neg" else ["neg", e]


def times(a, b):
    return b if a == 1 else a if b == 1 else ["mul", a, b]


def balanced(op, items):
    """A long sum or product as a flat tree, since Problema limits the depth."""
    if len(items) == 1:
        return items[0]
    half = len(items) // 2
    return [op, balanced(op, items[:half]), balanced(op, items[half:])]


def total(terms):
    """A sum in which the negated terms are subtracted together."""
    plus = [x for x in terms if head(x) != "neg"]
    minus = [x[1] for x in terms if head(x) == "neg"]
    if plus and minus:
        return ["sub", balanced("add", plus), balanced("add", minus)]
    return balanced("add", plus) if plus else negative(balanced("add", minus))


def free(e):
    """The names an expression mentions."""
    if not isinstance(e, list):
        return set()
    if e[0] == "var":
        return {e[1]}
    if e[0] == "diff":
        return free(e[4])
    return set().union(*map(free, e[1:]))


def substitute(e, name, value):
    if not isinstance(e, list):
        return e
    if e[0] == "var":
        return value if e[1] == name else e
    if e[0] == "diff":
        return [*e[:4], substitute(e[4], name, value)]
    return [e[0], *(substitute(x, name, value) for x in e[1:])]


def exponent(e):
    if not isinstance(e, int):
        raise Gap("computed exponent")
    return e


def exponents(e):
    """Problema takes literal exponents only, so look for others first."""
    if isinstance(e, list):
        if e[0] == "pow":
            exponent(e[2])
        for x in e[1:]:
            exponents(x)
    return e


def term(e):
    """A closed rational term of Problema."""
    if isinstance(e, int):
        return e
    op, *args = e
    if op == "var":
        raise Gap("system inside a question")
    if op == "diff":
        raise Gap("derivative inside a question")
    if op == "call":
        raise Gap("wording")
    if op == "pow":
        k = exponent(args[1])
        power = balanced("mul", [term(args[0])] * abs(k)) if k else 1
        return ["div", 1, power] if k < 0 else power
    if op in ("add", "sub") and len(terms := signed(e)) > 3:
        return total([term(x) for x in terms])
    return [op, *map(term, args)]


def signed(e, sign=1):
    """The terms of a sum with their signs."""
    if head(e) in ("add", "sub"):
        return signed(e[1], sign) + signed(e[2], sign if e[0] == "add" else -sign)
    return [e if sign > 0 else negative(e)]


def collect(e, names):
    """Coefficients of a polynomial in `names` by exponents, uncomputed."""
    if not free(e) & set(names):
        return {(0,) * len(names): [e]}
    op, *args = e
    if op == "var":
        return {tuple(int(n == args[0]) for n in names): [1]}
    if op in ("add", "sub", "neg"):
        out = {}
        for sign, x in zip((1, 1 if op == "add" else -1) if op != "neg" else (-1,), args):
            for key, terms in collect(x, names).items():
                out.setdefault(key, []).extend(terms if sign > 0 else map(negative, terms))
        return out
    if op == "div" and not free(args[1]) & set(names):
        return {key: [["div", total(terms), args[1]]] for key, terms in collect(args[0], names).items()}
    if op == "pow":
        args = [args[0]] * exponent(args[1])
    elif op != "mul":
        raise Gap("derivative inside a question" if op == "diff"
                  else "system inside a question")
    out = {(0,) * len(names): [1]}
    for x in args:
        factor, product = collect(x, names), {}
        for k, a in out.items():
            for l, b in factor.items():
                product.setdefault(tuple(i + j for i, j in zip(k, l)), []).append(times(total(a), total(b)))
        out = product
    return out


def coefficients(e, name):
    """c0, c1, … of a polynomial in one name."""
    found = collect(e, [name])
    return [total(found.get((k,), [0])) for k in range(max(found)[0] + 1)]


def clear(e):
    """Write a closed expression as N/D without division and with D > 0."""
    if isinstance(e, int):
        return e, 1
    op, *args = e
    if op == "pow":
        k = exponent(args[1])
        n, d = clear(args[0])
        return (balanced("mul", [n] * k), balanced("mul", [d] * k) if d != 1 else 1) if k else (1, 1)
    if op in ("var", "diff", "call"):
        term(e)
    (a, b), *more = map(clear, args)
    if op == "neg":
        return negative(a), b
    (c, d), = more
    if op == "mul":
        return times(a, c), times(b, d)
    if op == "div":
        if isinstance(c, int) and c:
            return times(a if c > 0 else negative(a), d), times(b, abs(c))
        return times(times(a, d), c), times(b, ["mul", c, c])
    return ([op, a, c], b) if b == d else ([op, times(a, d), times(c, b)], times(b, d))


def plain(e):
    """The integer families know no negation."""
    if not isinstance(e, list):
        return e
    return ["sub", 0, plain(e[1])] if e[0] == "neg" else [e[0], *map(plain, e[1:])]


def whole(terms):
    """Scale closed terms by one positive factor to make them integers."""
    pairs = [[plain(term(x)) for x in clear(e)] for e in terms]
    denominators = [d for i, (_, d) in enumerate(pairs) if d != 1 and d not in [p[1] for p in pairs[:i]]]
    scale = balanced("mul", denominators) if denominators else 1
    return [times(n, balanced("mul", rest) if (rest := [x for x in denominators if x != d]) else 1)
            for n, d in pairs], scale


# Definitions

class Scope:
    """What the sentences before the question define."""

    def __init__(self):
        self.names = {}      # name: expression
        self.functions = {}  # name: (parameter, expression)
        self.systems = []    # (unknowns, expressions that equal zero)
        self.roots = {}      # name: polynomial that equals zero

    def expand(self, e):
        if not isinstance(e, list):
            return e
        if e[0] == "var":
            return self.names.get(e[1], e)
        if e[0] == "call" and e[1] in self.functions:
            parameter, body = self.functions[e[1]]
            return substitute(body, parameter, self.expand(e[2]))
        return [e[0], *map(self.expand, e[1:])]

    def read(self, text):
        return exponents(self.expand(expression(text)))

    def derivative(self, order, text, name=None):
        """Orders add up if the argument is itself a derivative."""
        e = self.read(text)
        names = free(e)
        if any(names & set(unknowns) for unknowns, _ in self.systems):
            raise Gap("system inside a question")
        if len(names) > 1:
            raise Gap("partial derivative")
        name = name or (names.pop() if names else "x")
        if head(e) == "diff" and e[4] == ["var", name]:
            return ["diff", order + e[1], *e[2:]]
        return ["diff", order, name, e, ["var", name]]

    def define(self, sentence):
        if m := re.fullmatch(r"Let (\w)\((\w)\) be the (\w+) derivative of (.+)\.", sentence):
            self.functions[m[1]] = m[2], self.derivative(ORDINALS.index(m[3]), m[4], m[2])
        elif (m := re.fullmatch(r"Let (\w)\((\w)\) = (.+)\.", sentence)) and m[1] not in self.functions:
            self.functions[m[1]] = m[2], self.read(m[3])
        elif m := re.fullmatch(r"Let (\w) (?:be|=) ([^=]+)\.", sentence):
            self.names[m[1]] = self.read(m[2])
        elif m := re.fullmatch(r"(?:Let|Suppose) (.+=.+)\.", sentence):
            self.suppose(m[1])
        else:
            raise Gap("wording")

    def suppose(self, text, quotient=True):
        """One unknown equals a quotient. Two stay a system."""
        zeros = [["sub", *map(self.read, side)] for side in (e.split("=") for e in text.split(", "))]
        known = {n for names, _ in self.systems for n in names}
        names = sorted(set().union(*map(free, zeros)) - known)
        if len(names) == 1 and len(zeros) == 1:
            name, zero = names[0], zeros[0]
            if head(zero[1]) == "diff":
                self.roots[name] = zero[1] if zero[2] == 0 else term(zero[1])
                return
            row = coefficients(zero, name)
            if len(row) > 2:
                self.roots[name] = row
                return
            if quotient:
                self.names[name] = ["div", negative(row[0]), row[1]]
                return
        self.systems.append((names, zeros))

    def unknowns(self, *terms):
        """The unknowns that the terms depend on, and their equations."""
        wanted, rows = set().union(*map(free, terms)), []
        for names, zeros in reversed(self.systems):
            if wanted & set(names):
                wanted |= set().union(*map(free, zeros))
                rows += zeros
        return sorted(wanted), rows


def affine(e, names):
    """Constant and coefficients. A product of unknowns has no place here."""
    found = collect(e, names)
    if any(sum(key) > 1 for key in found):
        raise Gap("system inside a question")
    unit = [tuple(int(i == j) for i in range(len(names))) for j in range(-1, len(names))]
    return [total(found.get(key, [0])) for key in unit]


# Layouts

def ask(where, question="unique", **more):
    """A question. With `each`, one for every value put in place of $each."""
    return {"where": where, "ask": question, **more}


def number(scope, e):
    """The value of an expression, by itself or as one more unknown."""
    if head(e) == "diff":
        _, order, name, body, at = e
        return ask(["derivatives", ["values", *map(term, coefficients(body, name))], ["differentiate", order, term(at)]])
    names, rows = scope.unknowns(e)
    if not names:
        return ask(["values", term(e)])
    rows = [affine(row, names) for row in rows]
    if head(e) == "var":
        query, extra = names.index(e[1]), []
    else:
        query, extra = len(names), [0]
        constant, *slopes = affine(e, names)
        rows = [[*row, 0] for row in rows] + [[negative(constant), *map(negative, slopes), 1]]
    equations = [["equation", *map(term, [negative(row[0]), *row[1:]])] for row in rows]
    return ask(["linsolve", len(names) + len(extra), ["equations", *equations], ["solution", query]])


def integers(scope, terms, build, question="unique"):
    """Integer unknowns. `build` gets the scaled terms and their scale."""
    names, rows = scope.unknowns(*terms)
    flat = [c for e in terms for c in affine(e, names)]
    scaled, scale = whole(flat)
    size = len(names) + 1

    def line(row):
        parts = [["mul", c, ["var", n]] for c, n in zip(row[1:], names) if c != 0]
        parts += [row[0]] if row[0] != 0 or not parts else []
        return ["add", *parts] if len(parts) > 1 else parts[0]
    new, tests, more = build(*(line(scaled[i:i + size]) for i in range(0, len(scaled), size)), scale)
    tests = [["eq", line(whole(affine(row, names))[0]), 0] for row in rows] + tests
    return {"integers": [*names, *new], "where": ["and", *tests], "ask": question, **more}


def var(name):
    return ["var", name]


def remainder(scope, p, y):
    if free(y):
        raise Gap("system inside a question")

    def build(p, y, scale):
        return ["quotient", "rest"], [
            ["eq", p, ["add", ["mul", y, var("quotient")], times(scale, var("rest"))]],
            ["ge", var("rest"), 0], ["lt", times(scale, var("rest")), y]], {}
    return integers(scope, [p, y], build)


def polynomial(e, name, *powers):
    """One question per coefficient, up to the degree as written."""
    def walk(e):
        if name not in free(e):
            return term(e), 0
        op, *args = e
        if op == "var":
            return ["monomial", 1], 1
        if op == "pow":
            p, d = walk(args[0])
            return ["pow", p, exponent(args[1])], d * args[1]
        if op == "div" and name not in free(args[1]):
            p, d = walk(args[0])
            return ["mul", ["div", 1, term(args[1])], p], d
        if op in ("add", "sub") and len(terms := signed(e)) > 3:
            parts = [walk(x) for x in terms]
            return total([p for p, _ in parts]), max(d for _, d in parts)
        if op not in ("add", "sub", "neg", "mul"):
            term(e)
        parts = [walk(x) for x in args]
        degree = sum if op == "mul" else max
        return [op, *(p for p, _ in parts)], degree(d for _, d in parts)
    p, degree = walk(e)
    return ask(["polynomial", 1, p, ["coefficient", "$each"]], each=list(powers or range(degree + 1)))


def digits(value, base, length, signs):
    """Digits of |value| in groups small enough to search."""
    size = next(k for k in range(9, 0, -1) if base ** k <= 1024)
    parts = []
    for low in range(0, length, size):
        names = [f"d{k}" for k in range(low, min(low + size, length))]
        shown = [times(base ** (low + k), var(n)) for k, n in enumerate(names)]
        left = ["sub", ["abs", value] if signs else value, ["add", *shown] if len(shown) > 1 else shown[0]]
        test = ["lt", ["mod", left, base ** (low + len(names))], base ** low]
        domains = {n: {"range": [0, base - 1]} for n in names}
        if signs and not low:
            domains["negative"] = [True, False]
            test = ["and", test, ["eq", var("negative"), ["lt", value, 0]]]
        parts.append({"domains": domains, "where": test, "ask": "unique"})
    return parts


def ranked(items, ranks):
    """The k-th smallest of n numbers is their k/n quantile."""
    atoms = [["atom", 1, term(x)] for x in items]
    return ask(["distribution", ["mixture", *atoms], ["quantile", ["div", "$each", len(items)]]], each=ranks)


# Questions

RULES = []


def rule(pattern):
    def keep(function):
        RULES.append((re.compile(pattern), function))
        return function
    return keep


def out(kind, *parts, **read):
    return {"kind": kind, "parts": list(parts), **read}


GAPS = {r"Factor .+": "factoring a polynomial",
        r"(?:What are|List) the prime factors of .+": "prime factors",
        r"Is .+ (?:prime|composite|a prime number|a composite number)": "primality",
        r"Simplify .+ assuming \w is positive": "fractional powers",
        r"Simplify .*sqrt.*": "square roots"}
ASK = r"(?:What is|What are|Calculate|Give|Determine|Find|Evaluate|Work out|List|Simplify) "
EQUATION = r"(.+=.+)"


@rule(rf"Solve {EQUATION} for (\w)")
def solve(scope, equations, name):
    scope.suppose(equations, quotient=False)
    return roots(scope, name)


@rule(rf"Solve {EQUATION}|What is \w in {EQUATION}|(?:Find|Determine) \w(?: such that|, given that| so that) {EQUATION}")
def solution(scope, *equations):
    scope.suppose(next(filter(None, equations)))
    return roots(scope, next(iter(scope.roots), None))


def roots(scope, name):
    if name not in scope.roots:
        return out("number", number(scope, scope.expand(var(name))))
    row = scope.roots[name]
    if row[0] == "diff":
        if row[1] != 1:
            raise Gap("derivative inside a question")
        where = ["derivatives", ["values", *map(term, coefficients(row[3], row[2]))], ["stationary"]]
    else:
        where = ["polyroots", ["rational", ["values", *map(term, row)]]]
    return out("roots", ask(where, "all"))


@rule(r"What (?:is next in|comes next:|is the next term in) (.+)|What is the (\w)'th term of (.+)")
def sequence(scope, shown, name, listed):
    """The rule is not stated. Take the polynomial of least degree."""
    terms = [numeral(x) for x in (shown or listed).split(", ")]
    n = len(terms)
    rows = [["equation", t, *((i + 1) ** k for k in range(n))] for i, t in enumerate(terms)]
    if name:
        return out("polynomial", ask(["linsolve", n, ["equations", *rows], ["solution", "$each"]], each=list(range(n))),
                   name=name, note="rule of a sequence")
    rows = [[*row, 0] for row in rows] + [["equation", 0, *((n + 1) ** k for k in range(n)), -1]]
    return out("number", ask(["linsolve", n + 1, ["equations", *rows], ["solution", n]]), note="rule of a sequence")


@rule(r"In base (\d+), what is (-?\w+) (\+|-) (-?\w+)")
def base_sum(scope, base, p, sign, q):
    base = int(base)
    value = ["add" if sign == "+" else "sub", spelled(p, base), spelled(q, base)]
    return out("digits", *digits(value, base, max(len(p), len(q)) + 1, True), base=base)


@rule(r"(?:What is |Convert )?(-?\w+) \(base (\d+)\) (?:to|in) base (\d+)")
def base_change(scope, shown, base, target):
    base, target = int(base), int(target)
    length = next(k for k in range(1, 200) if target ** k >= base ** len(shown.lstrip("-")))
    return out("digits", *digits(spelled(shown, base), target, length, shown[0] == "-"), base=target)


def spelled(text, base):
    """A numeral in another base as its uncomputed sum."""
    sign, text = (-1, text[1:]) if text[0] == "-" else (1, text)
    parts = [times(sign * int(c, base), base ** k) for k, c in enumerate(reversed(text)) if c != "0"]
    return ["add", *parts] if len(parts) > 1 else parts[0] if parts else 0


@rule(r"What is (\d+) to the power of 1/(\d+), to the nearest integer"
      r"|What is the (\w+) root of (\d+) to the nearest integer")
def root(scope, value, k, name, other):
    """The least n whose next midpoint n + 1/2 exceeds the root."""
    value, k = int(value or other), int(k) if k else {"square": 2, "cube": 3}.get(name) or ORDINALS.index(name)
    last = 2 ** -(-value.bit_length() // k)
    power = ["mul", *[["add", ["mul", 2, var("n")], 1]] * k]
    return out("number", {"domains": {"n": {"range": [1, last]}}, "where": ["gt", power, ["mul", 2 ** k, value]],
                          "ask": "min", "cost": var("n")}, axis="n")


@rule(r"(?:What is|Find) the (\w+) derivative of (.+?)(?: wrt (\w))?|Differentiate (.+?)(?: with respect to (\w)| wrt (\w))?"
      r"|What is the derivative of (.+?)(?: wrt (\w))?")
def derivative(scope, nth, a, x, b, y, z, c, w):
    _, order, name, body, at = scope.derivative(ORDINALS.index(nth) if nth else 1, a or b or c, x or y or z or w)
    row = ["values", *map(term, coefficients(body, name))]
    top = max(len(row) - 2 - order, 0)
    orders = list(range(order, order + top + 1))
    return out("derivative", ask(["derivatives", row, ["differentiate", "$each", 0]], each=orders), name=at[1])


RELATIONS = {
    "less than": "lt", "smaller than": "lt", "<": "lt", "greater than": "gt", "bigger than": "gt", ">": "gt",
    "at most as big as": "le", "at most": "le", "less than or equal to": "le", "<=": "le",
    "at least as big as": "ge", "at least": "ge", "greater than or equal to": "ge", ">=": "ge",
    "equal to": "eq", "=": "eq", "equal": "eq", "the same value": "eq", "not equal to": "ne", "!=": "ne",
    "unequal": "ne", "nonequal": "ne", "non-equal": "ne", "different values": "ne"}
WORDED = "|".join(sorted(map(re.escape, RELATIONS), key=len, reverse=True))
OPPOSITE = {"lt": "ge", "ge": "lt", "le": "gt", "gt": "le", "eq": "ne", "ne": "eq"}


@rule(rf"(?:Is|Does) (.+?) ({WORDED}) (.+)|(?:Are|Do) (.+) and (.+?)(?: have)? ({WORDED})")
def pair(scope, a, phrase, b, c, d, phrase2):
    a, b, relation = scope.read(a or c), scope.read(b or d), RELATIONS[phrase or phrase2]
    if scope.unknowns(a, b)[0]:
        return out("relation", number(scope, ["sub", a, b]), relation=relation)
    a, b = term(a), term(b)
    return out("truth", ask(["values", ["when", [relation, a, b], 1], ["when", [OPPOSITE[relation], a, b], 0]]))


@rule(r"Which is (bigger|greater|smaller): (.+) or (.+)")
def which(scope, word, a, b):
    texts, relation = [a, b], "lt" if word == "smaller" else "gt"
    a, b = scope.read(a), scope.read(b)
    if scope.unknowns(a, b)[0]:
        return out("either", number(scope, ["sub", a, b]), relation=relation, items=texts)
    a, b = term(a), term(b)
    return out("choice", ask(["values", ["when", [relation, a, b], 1], ["when", [relation, b, a], 2]]), items=texts)


LISTED = r"(?: in (.+)|\?  \(a\) (.+))"


def listed(scope, shown, lettered):
    texts = shown.split(", ") if shown else re.split(r"  \(\w\) ", lettered)
    return texts, [scope.read(x) for x in texts], bool(lettered)


def values(scope, texts, items):
    """What the names in a list stand for."""
    names = [i for i, x in enumerate(texts) if re.search(r"[a-z]", x)]
    return names, [number(scope, items[i]) for i in names]


@rule(rf"(?:What|Which) is the (?:(\w+) )?(biggest|smallest) value{LISTED}")
def kth(scope, nth, end, shown, lettered):
    texts, items, letters = listed(scope, shown, lettered)
    k = ORDINALS.index(nth) if nth else 1
    names, shown = values(scope, texts, items)
    part = ranked(items, [k if end == "smallest" else len(items) + 1 - k])
    return out("ranked", part, *shown, items=texts, letters=letters, named=names)


@rule(r"(?:Sort|Put(?! together)) (.+?)(?: in (ascending|increasing|descending|decreasing) order)?")
def sort(scope, shown, direction):
    texts = shown.split(", ")
    items = [scope.read(x) for x in texts]
    names, shown = values(scope, texts, items)
    ranks = list(range(1, len(items) + 1))
    if direction in ("descending", "decreasing"):
        ranks.reverse()
    return out("sorted", ranked(items, ranks), *shown, items=texts, named=names)


@rule(rf"(?:What|Which) is the (?:closest|nearest) to (.+?){LISTED}")
def closest(scope, goal, shown, lettered):
    """Ask of each number whether none is closer."""
    texts, items, letters = listed(scope, shown, lettered)
    goal = scope.read(goal)
    gaps = [["abs", term(["sub", x, goal])] for x in items]
    least = balanced("min", gaps)
    return out("flagged", ask(["values", ["when", ["le", "$each", least], 1]], "count", each=gaps),
               items=texts, letters=letters)


UNITS = {
    "meter m": (1, 1), "kilometer km": (1000, 1), "centimeter cm": (1, 100), "millimeter mm": (1, 1000),
    "micrometer um": (1, 10**6), "nanometer nm": (1, 10**9),
    "second s": (1, 1), "minute": (60, 1), "hour": (3600, 1), "day": (86400, 1), "week": (604800, 1),
    "millisecond ms": (1, 1000), "microsecond us": (1, 10**6), "nanosecond ns": (1, 10**9),
    "year": (12, 1), "decade": (120, 1), "century": (1200, 1), "millennium": (12000, 1), "month": (1, 1),
    "kilogram kg": (1000, 1), "tonne t": (10**6, 1), "gram g": (1, 1), "milligram mg": (1, 1000),
    "microgram ug": (1, 10**6), "nanogram ng": (1, 10**9), "litre l": (1, 1), "millilitre ml": (1, 1000),
}
UNITS = {name: size for names, size in UNITS.items() for name in names.split()}
UNITS.update({"centuries": UNITS["century"], "millennia": UNITS["millennium"]})


@rule(r"How many (\w+) are there in (.+?)(?: of an?)? ?([a-z]+)"
      r"|(?:What is|Convert) (.+?)(?: of an?)? ?([a-z]+) (?:in|to) ([a-z]+)")
def convert(scope, target, amount, unit, amount2, unit2, target2):
    try:
        (a, b), (c, d) = (UNITS.get(u) or UNITS[u.removesuffix("s")] for u in (unit or unit2, target or target2))
    except KeyError:
        raise Gap("wording") from None
    return out("number", ask(["values", ["div", ["mul", words(amount or amount2), ["mul", a, d]], ["mul", b, c]]]))


CLOCK = r"(\d+):(\d+) ([AP]M)"


def minutes(hour, minute, half):
    """Minutes after midnight. Twelve o'clock counts as zero."""
    return ["add", ["mul", 60, ["add", int(hour) % 12, 12 if half == "PM" else 0]], int(minute)]


@rule(rf"What is (\d+) minutes (before|after) {CLOCK}")
def clock(scope, duration, way, *shown):
    then = ["add" if way == "after" else "sub", minutes(*shown), int(duration)]
    return out("clock", day(then), axis="t")


@rule(rf"How many minutes are there between {CLOCK} and {CLOCK}")
def between(scope, *shown):
    """Up to the next time the clock shows the second time."""
    start, end = minutes(*shown[:3]), minutes(*shown[3:])
    return out("number", day(["sub", end, start]), axis="t", note="midnight between two times")


def day(then):
    t = var("t")
    return {"integers": ["t", "days"], "where": ["and", ["ge", t, 0], ["lt", t, 1440],
            ["eq", then, ["add", ["mul", 1440, var("days")], t]]], "ask": "unique"}


PLACES = ["units", "tens", "hundreds"] + [a + b for b in (
    "thousands millions billions trillions quadrillions").split() for a in ("", "ten ", "hundred ")]


@rule(r"What is the ([a-z ]+) digit of (.+)")
def place(scope, name, value):
    """The digit asked for is the last one of the number left of it."""
    unit = 10 ** PLACES.index(name)

    def build(v, scale):
        left = ["mul", times(scale, unit), var("left")]
        return ["left"], [["ge", var("left"), 0], ["le", left, v], ["gt", ["add", left, times(scale, unit)], v]], {}
    return out("last digit", integers(scope, [scope.read(value)], build), axis="left")


@rule(r"(?:Round|What is) (.+?) (?:rounded )?to (?:the nearest (.+)|(\S+) (?:decimal places?|dps?))")
def rounding(scope, value, unit, places):
    """The nearest multiple. A tie has two."""
    unit = (1 if unit == "integer" else words(unit)) if unit else ["div", 1, 10 ** words(places)]

    def build(v, u, scale):
        step = ["mul", ["mul", 2, u], var("n")]
        return ["n"], [["le", step, ["add", ["mul", 2, v], u]], ["ge", step, ["sub", ["mul", 2, v], u]]], {}
    return out("number", integers(scope, [scope.read(value), unit], build), axis="n", unit=unit)


@rule(r"Is (.+) a factor of (.+)|Does (.+) divide (.+)|Is (.+) a multiple of (.+)|Is (.+) (even)")
def divides(scope, f, v, g, w, x, h, y, even):
    f, v = scope.read(f or g or h or "2"), scope.read(v or w or x or y)
    if scope.unknowns(v)[0]:
        return out("no rest", remainder(scope, v, f), axis="rest")
    return out("truth", ask(["divisors", ["divides", term(f), term(v)]]))


@rule(r"(?:What is|Calculate) the remainder when (.+) is divided by (.+)")
def rest(scope, p, y):
    return out("number", remainder(scope, scope.read(p), scope.read(y)), axis="rest")


@rule(r"(?:What is|Calculate) the \w+ common (divisor|factor|multiple) of (.+) and (.+)")
def common(scope, word, a, b):
    query = ["lcm" if word == "multiple" else "gcd", term(scope.read(a)), term(scope.read(b))]
    return out("number", ask(["divisors", query]))


@rule(r"(?:What is|Calculate|Find) the common denominator of (.+) and (.+)")
def denominator(scope, *shown):
    """A common multiple of the denominators. If a value has yet to be
    computed, the least m that makes both products m a and m b integers."""
    note = "least common denominator"
    if all(re.fullmatch(r"-?\d+/\d+", x) for x in shown):
        return out("number", ask(["divisors", ["lcm", *(int(x.split("/")[1]) for x in shown)]]), note=note)
    tests, names = [["ge", var("m"), 1]], ["m", "a", "b"]
    for name, text in zip("ab", shown):
        n, d = map(plain, clear(scope.read(text)))
        tests.append(["eq", ["mul", n, var("m")], ["mul", d, var(name)]])
    return out("number", {"integers": names, "where": ["and", *tests], "ask": "min", "cost": var("m")},
               axis="m", note=note)


@rule(r"(?:Express|Rearrange) (.+) (?:in the form|to the form|as|to|in) (\S.*) and give (\w)")
def named(scope, shown, form, name):
    e = scope.read(shown)
    (v,) = free(e)
    place = [k for (k,), c in collect(expression(form), [v]).items() if c == [var(name)]]
    if len(place) != 1:
        raise Gap("wording")
    return out("number", polynomial(e, v, *place))


BAG = r"(\w+) letters picked without replacement from (\{.+\}|\w+)"
EVENT = r"(?:sequence (\w+)|picking (.+))"


@rule(rf"{BAG}\. (?:What is|Give) prob of {EVENT}|(?:What is|Calculate) prob of {EVENT} when {BAG}")
def draw(scope, count, bag, word, hand, word2, hand2, count2, bag2):
    count, bag, word, hand = WORDS[(count or count2).lower()], bag or bag2, word or word2, hand or hand2
    if bag[0] == "{":
        bag = {c: int(n) for c, n in re.findall(r"(\w): (\d+)", bag)}
    else:
        bag = {c: bag.count(c) for c in sorted(set(bag))}
    size = sum(bag.values())
    if word:
        steps = [["div", ["sub", bag.get(c, 0), word[:i].count(c)], ["sub", size, i]] for i, c in enumerate(word)]
        return out("number", ask(["values", balanced("mul", steps)]))
    letters = [f"{c}{i}" for c, n in bag.items() for i in range(n)]
    hands = {"sets": {"universes": {"bag": letters}, "variables": [["hand", "bag"]]}}
    wanted = [["exactly", ["intersection", var("hand"), ["set", "bag", *(x for x in letters if x[0] == c)]], int(n)]
              for n, c in re.findall(r"(\d+) (\w)", hand)]
    every = ["exactly", var("hand"), count]
    return out("ratio", {**hands, "where": ["and", every, *wanted], "ask": "count"},
               {**hands, "where": every, "ask": "count"})


PHRASES = [(r"(?:Add together|Put together|Add|Sum|{ask}the (?:sum|total) of|Total of) (.+) and (.+)", "add"),
           (r"{ask}(.+) plus (.+)", "add"), (r"{ask}(.+) (?:minus|take away) (.+)", "sub"),
           (r"Subtract (.+) from (.+)", "bus"), (r"{ask}(.+) less than (.+)", "bus"),
           (r"{ask}(?:the )?(?:difference|distance) between (.+) and (.+)", "gap"),
           (r"(?:Multiply|{ask}the product of|Product of) (.+) and (.+)", "mul"), (r"{ask}(.+) times (.+)", "mul"),
           (r"Divide (.+) by (.+)", "div"), (r"{ask}(.+) divided by (.+)", "div")]


@rule(r".+")
def value(scope):
    text = scope.question
    for pattern, op in PHRASES:
        if m := re.fullmatch(pattern.replace("{ask}", f"(?:{ASK})?"), text):
            a, b = scope.read(m[1]), scope.read(m[2])
            if op == "gap":
                return out("number", ask(["values", ["abs", term(["sub", a, b])]]))
            return out("number", number(scope, ["sub", b, a] if op == "bus" else [op, a, b]))
    e = scope.read(re.sub(rf"^(?:{ASK})?(?:the value of )?|^Expand |^Collect the terms in ", "", text))
    names = free(e) - set(scope.unknowns(e)[0]) if scope.systems else free(e)
    if len(names) > 1:
        raise Gap("wording")
    if names and head(e) != "diff":
        (name,) = names
        return out("polynomial", polynomial(e, name), name=name)
    if names or head(e) == "var" and e[1] in scope.roots:
        raise Gap("derivative inside a question")
    return out("number", number(scope, e))


def translate(text):
    scope = Scope()
    *definitions, question = re.split(r"(?<=[.?]) (?=[A-Z])", text)
    if re.search(r"picked without", text):
        definitions, question = [], text
    scope.question = question.rstrip(".?") if not re.search(r"\d\.$", question) else question[:-1]
    for pattern, reason in GAPS.items():
        if re.fullmatch(pattern, scope.question):
            raise Gap(reason)
    for sentence in definitions:
        scope.define(sentence)
    if (m := re.fullmatch(r"(?:What is|Calculate) (\w)", scope.question)) and m[1] in scope.roots:
        return roots(scope, m[1])
    for pattern, function in RULES:
        if m := pattern.fullmatch(scope.question):
            return function(scope, *m.groups())
    raise Gap("wording")


if __name__ == "__main__":
    for line in open(sys.argv[1]):
        item = json.loads(line)
        try:
            result = translate(item["question"])
        except Gap as reason:
            result = {"gap": str(reason)}
        print(json.dumps({"id": item["id"], **result}))
