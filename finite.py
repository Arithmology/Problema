"""Finite public grammar and its trusted translation to Problema.Domain."""

from math import prod

from syntax import Parameter, integer, keys, number, require

MAX_STATES = 4096
MAX_ANSWERS = 256
TYPES = {int: "Int", bool: "Bool", str: "String"}


def literal(value):
    if type(value) is bool:
        return "true" if value else "false"
    if type(value) is str:
        require(0 < len(value) <= 32 and value.isascii() and value.isprintable(), "invalid label")
        # Only fixed-width hex escapes reach Lean, even for quotes and backslashes.
        return '"' + "".join(f"\\x{ord(c):02x}" for c in value) + '"'
    return number(integer(value))


def dimensions(domains, *, symbolic=False):
    """Use a stable variable order, independent of JSON object ordering."""
    require(type(domains) is dict and len(domains) <= 12, "expected up to 12 domains")
    axes = {}
    for name in sorted(domains):
        require(name.isidentifier() and len(name) <= 32, "invalid variable name")
        axis = domains[name]
        if type(axis) is dict:
            keys(axis, "range")
            bounds = axis["range"]
            require(type(bounds) is list and len(bounds) == 2, "expected inclusive endpoints")
            lo, hi = map(integer, bounds)
            if symbolic:
                axes[name] = (lo, hi)
            else:
                require(hi - lo < MAX_STATES, "interval too large")
                axes[name] = range(lo, hi + 1)
        else:
            require(type(axis) is list and len(axis) <= 64, "expected up to 64 values")
            for value in axis:
                require(
                    type(value) is not Parameter, "symbolic explicit domains require fixed values"
                )
                literal(value)
                require(type(value) is type(axis[0]), "mixed domain types")
            require(len(set(axis)) == len(axis), "duplicate domain value")
            axes[name] = axis
    require(symbolic or volume(axes) <= MAX_STATES, "finite product too large")
    return axes


def volume(axes):
    # Bound intermediate products even when another coordinate is empty.
    return prod(max(1, len(a)) for a in axes.values())


def kind(axis):
    return type(axis[0]) if axis and type(axis) is not tuple else int


def product(parts, pair, unit):
    if not parts:
        return unit
    result = parts[-1]
    for part in reversed(parts[:-1]):
        result = pair(part, result)
    return result


def point(parts):
    return product(parts, lambda a, b: f"({a}, {b})", "()")


def domain(axis, field):
    if type(axis) in (range, tuple):
        bounds = axis if type(axis) is tuple else (axis.start, axis.stop - 1)
        lo, hi = map(number, bounds)
        return f"(Domain.interval {lo} {hi})", f"({lo} ≤ {field} ∧ {field} ≤ {hi})"
    vals = ", ".join(map(literal, axis))
    xs = f"([{vals}] : List {TYPES[kind(axis)]})"
    return f"(Domain.ofList {xs} (by decide))", f"({field} ∈ {xs})"


def value_type(x):
    return int if type(x) is Parameter else type(x)


def expression(expr, variables, expected):
    nodes = 0

    def visit(e, depth):
        nonlocal nodes
        nodes += 1
        require(depth <= 12 and nodes <= 127, "finite expression too large")
        if type(e) is not list:
            return value_type(e), literal(e)
        require(e and type(e[0]) is str, "expected an operator")
        if e[0] == "var":
            require(len(e) == 2 and type(e[1]) is str and e[1] in variables, "unknown variable")
            return variables[e[1]]
        op, *args = e
        if op == "table":
            require(len(args) == 2 and all(type(a) is list for a in args), "invalid table")
            columns, rows = args
            require(1 <= len(columns) <= 12 and len(rows) <= 64, "invalid table dimensions")
            cols = [visit(x, depth + 1) for x in columns]
            allowed = []
            for row in rows:
                require(type(row) is list and len(row) == len(cols), "invalid table row")
                require(
                    all(value_type(x) is t for x, (t, _) in zip(row, cols)), "incorrect column type"
                )
                allowed.append(point([literal(x) for x in row]))
            query = point([term for _, term in cols])
            return bool, f"(decide ({query} ∈ [{', '.join(allowed)}]))"
        parts = [visit(x, depth + 1) for x in args]
        types = [t for t, _ in parts]
        terms = [s for _, s in parts]
        arity = len(parts)
        if op == "if" and arity == 3 and types[0] is bool and types[1] is types[2]:
            c, a, b = terms
            return types[1], f"(if {c} then {a} else {b})"
        if arity >= 2 and len(set(types)) == 1:
            if op == "distinct":
                return bool, f"(decide ([{', '.join(terms)}].Nodup))"
            if op in ("eq", "ne") and arity == 2:
                rel = "=" if op == "eq" else "≠"
                return bool, f"(decide ({terms[0]} {rel} {terms[1]}))"
        if types and all(t is bool for t in types):
            if op == "not" and arity == 1:
                return bool, f"(!{terms[0]})"
            if op == "implies" and arity == 2:
                return bool, f"(!{terms[0]} || {terms[1]})"
            if op in ("and", "or") and arity >= 2:
                return bool, "(" + (" && " if op == "and" else " || ").join(terms) + ")"
        if types and all(t is int for t in types):
            if op in ("add", "mul") and arity >= 2:
                return int, "(" + (" + " if op == "add" else " * ").join(terms) + ")"
            if op == "abs" and arity == 1:
                return int, f"(Int.ofNat (Int.natAbs {terms[0]}))"
            if arity == 2:
                a, b = terms
                rel = {"lt": "<", "le": "≤", "gt": ">", "ge": "≥"}
                if op in rel:
                    return bool, f"(decide ({a} {rel[op]} {b}))"
                if op == "sub":
                    return int, f"({a} - {b})"
                if op == "mod":
                    require(type(args[1]) is int and args[1] > 0, "expected positive modulus")
                    return int, f"({a} % {b})"
                if op in ("min", "max"):
                    return int, f"({op} {a} {b})"
        raise ValueError("invalid finite expression or operand types")

    t, source = visit(expr, 1)
    require(t is expected, "incorrect expression type")
    return source


def model(p, *, symbolic=False):
    """Build the public predicate and question without consulting a submission."""
    q = p["ask"]
    require(q in ("one", "unique", "count", "all", "classify", "min", "max", "prove"))
    extra = ("cost",) if q in ("min", "max") else ("claim",) if q == "prove" else ()
    keys(p, "domains", "where", "ask", *extra)
    axes = dimensions(p["domains"], symbolic=symbolic)
    variables = {}
    spaces, predicates = [], []
    for i, (name, axis) in enumerate(axes.items()):
        field = "_row" + ".2" * i + (".1" if i + 1 < len(axes) else "")
        variables[name] = kind(axis), field
        space, pred = domain(axis, field)
        spaces.append(space)
        predicates.append(pred)
    space = product(
        spaces,
        lambda a, b: f"({a}.product {b})",
        "(Domain.ofList [()] (by decide))",
    )
    test = expression(p["where"], variables, bool)
    membership = " ∧ ".join(predicates) or "_row ∈ [()]"
    row_type = " × ".join(TYPES[kind(a)] for a in axes.values()) or "Unit"
    # Keep the conclusion free of all enumeration machinery. Lean must check
    # that the enumerator's predicate reduces to this public definition.
    definitions = (
        "set_option maxRecDepth 32768\nset_option maxHeartbeats 1500000\n"
        f"def test (_row : {row_type}) : Bool := {test}\n"
        f"def inDomain (_row : {row_type}) : Prop := {membership}\n"
        f"def feasible (_row : {row_type}) : Prop := inDomain _row ∧ test _row = true\n"
        f"def solutions := {space}.restrict test\n"
    )
    if q in ("min", "max"):
        cost = expression(p["cost"], variables, int)
        definitions += f"def objective (_row : {row_type}) : Int := {cost}\n"
        signed = "-(objective _row)" if q == "max" else "objective _row"
        definitions += f"def cost (_row : {row_type}) : Int := {signed}\n"
        query = f"(.{q} objective)"
        stmt = "(Ask.optimize feasible cost)"
    elif q == "prove":
        claim = expression(p["claim"], variables, bool)
        definitions += f"def claim (_row : {row_type}) : Bool := {claim}\n"
        query = "(.prove (fun r => claim r = true))"
        stmt = "(Ask.prove (∀ x, feasible x → claim x = true))"
    elif q == "classify":
        query = ".classify"
        stmt = "(Domain.classify feasible)"
    else:
        query = "." + q
        stmt = f"(Ask.{q} feasible)"
    definitions += f"def compiled := Meaning.mk (some inDomain) (fun r => test r = true) {query}\n"
    return axes, definitions, stmt


def coordinates(axes, row):
    keys(row, *axes)
    for name, axis in axes.items():
        require(type(row[name]) is kind(axis), "wrong coordinate type")
        literal(row[name])
    return tuple(row[k] for k in axes)


def proofs(p, bundle, only):
    axes, definitions, stmt = model(p)
    q = p["ask"]

    def values(row):
        return coordinates(axes, row)

    def witness(row):
        return point(list(map(literal, values(row))))

    def many(x, y):
        return f"solutions.many {witness(x)} {witness(y)} (by decide) (by decide) (by decide)"

    def optimum(row):
        return f"solutions.optimal cost {witness(row)} (by decide) (by decide)"

    if "refutation" in bundle:
        match bundle["refutation"]:
            case ["empty"] if q == "one":
                proof = "solutions.empty rfl"
            case ["empty"] if q == "unique":
                proof = "fun ⟨x, hx, _⟩ => solutions.empty rfl ⟨x, hx⟩"
            case ["empty"] if q in ("min", "max"):
                proof = "solutions.no_optimum cost rfl"
            case ["two", x, y] if q == "unique":
                proof = f"solutions.nonunique ({many(x, y)})"
            case ["counterexample", x] if q == "prove":
                proof = f"solutions.counter claim {witness(x)} (by decide) rfl"
            case _:
                raise ValueError("invalid finite refutation")
        return definitions, stmt, None, proof, None

    coh = None
    if only != "validity":
        match bundle["coherence"]:
            case ["total"] if q in ("count", "all", "classify"):
                coh = "True.intro"
            case ["exists", x] if q == "one":
                coh = f"solutions.exists_of_mem {witness(x)} (by decide)"
            case ["unique"] if q == "unique":
                coh = "solutions.unique_iff.mpr rfl"
            case ["optimum", x] if q in ("min", "max"):
                coh = f"⟨{witness(x)}, {optimum(x)}⟩"
            case ["universal"] if q == "prove":
                coh = "solutions.universal claim rfl"
            case _:
                raise ValueError("invalid finite coherence rule")
    if only == "coherence":
        return definitions, stmt, None, coh, None

    a = bundle["answer"]
    if q == "all":
        require(type(a) is list and len(a) <= MAX_ANSWERS, "expected a finite answer list")
        # Answers denote sets. Canonicalize in the declared order of each domain.
        ranks = [dict(zip(axis, range(len(axis)))) for axis in axes.values()]
        rows = {values(row) for row in a}
        ordered = sorted(rows, key=lambda xs: [r.get(x, len(r)) for r, x in zip(ranks, xs)])
        ys = "[" + ", ".join(point(list(map(literal, xs))) for xs in ordered) + "]"
        answer = f"(fun x => x ∈ {ys})"
        if "counterexample" in bundle:
            x = witness(bundle["counterexample"])
            valid = f"solutions.incorrect {ys} {x} (by decide)"
        else:
            require(bundle["validity"] == ["extensional"])
            valid = f"solutions.all {ys} rfl"
    else:
        require("counterexample" not in bundle, "only set comparisons take a counterexample")
        match bundle["validity"]:
            case ["member"] if q in ("one", "unique"):
                answer = witness(a)
                valid = f"solutions.member {answer} (by decide)"
            case ["optimal"] if q in ("min", "max"):
                answer, valid = witness(a), optimum(a)
            case ["count"] if q == "count":
                require(type(a) is int and 0 <= a <= MAX_STATES)
                answer, valid = f"(some {a} : Option Nat)", f"solutions.count {a} rfl"
            case ["universal"] if q == "prove" and a is True:
                answer, valid = "()", "solutions.universal claim rfl"
            case ["empty"] if q == "classify" and a == "empty":
                answer, valid = "Ask.Shape.empty", "solutions.empty rfl"
            case ["unique"] if q == "classify" and a == "singleton":
                answer, valid = "Ask.Shape.singleton", "solutions.unique_iff.mpr rfl"
            case ["two", x, y] if q == "classify" and a == "boundedMany":
                answer, valid = "Ask.Shape.boundedMany", many(x, y)
            case _:
                raise ValueError("invalid finite validity rule")
    return definitions, stmt, answer, coh, valid
