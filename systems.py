"""Compile named integer systems and check proposed changes of coordinates in Lean."""

import eliminate
from finite import expression, point
from syntax import Parameter, keys, number, require


# The generated simp list covers every shape, including zero-coordinate cuts.
OPTIONS = "set_option maxHeartbeats 1500000\nset_option linter.unusedSimpArgs false\n"


def fields(names):
    return {
        x: (int, "_row" + ".2" * i + (".1" if i + 1 < len(names) else ""))
        for i, x in enumerate(names)
    }


def model(p):
    """The public contract is independent of the choice of reduction."""
    q = p["ask"]
    require(q in ("one", "unique", "count", "all", "classify", "min", "max", "prove"))
    extra = ("cost",) if q in ("min", "max") else ("claim",) if q == "prove" else ()
    keys(p, "integers", "where", "ask", *extra)
    xs = p["integers"]
    require(type(xs) is list and 1 <= len(xs) <= 12, "expected 1 to 12 integer variables")
    require(all(type(x) is str and x.isidentifier() and len(x) <= 32 for x in xs))
    require(len(set(xs)) == len(xs), "duplicate variable")
    variables = fields(sorted(xs))
    row = " × ".join(["Int"] * len(xs))
    rule = expression(p["where"], variables, bool)
    definitions = f"def feasible (_row : {row}) : Prop := {rule} = true\n"
    if q in ("min", "max"):
        cost = expression(p["cost"], variables, int)
        definitions += f"def objective (_row : {row}) : Int := {cost}\n"
        sign = "-" if q == "max" else ""
        definitions += f"def cost (_row : {row}) : Int := {sign}(objective _row)\n"
        query = f"(.{q} objective)"
        target = "(Ask.optimize feasible cost)"
    elif q == "prove":
        claim = expression(p["claim"], variables, bool)
        definitions += f"def claim (_row : {row}) : Prop := {claim} = true\n"
        query, target = "(.prove claim)", "(Ask.prove (∀ x, feasible x → claim x))"
    elif q == "classify":
        query, target = ".classifySize", "(classifySize feasible)"
    else:
        query, target = "." + q, f"(Ask.{q} feasible)"
    definitions += f"def compiled := Meaning.mk none feasible {query}\n"
    return definitions, target


def numeral(n):
    require(type(n) is int and n.bit_length() <= 512, "reduction integer too large")
    return f"({n} : Int)"


def linear(form):
    terms = []
    for key, n in form.items():
        if key is None:
            terms.append(numeral(n))
        else:
            if type(key) is Parameter:
                atom = number(key)
            else:
                require(type(key) is int and 0 <= key < 24)
                atom = f"quot{key}"
            terms.append(f"{numeral(n)} * {atom}")
    return "(" + " + ".join(terms) + ")" if terms else "(0 : Int)"


def mapping(origin, step):
    return point([f"({origin[x]} + {numeral(step[x])} * _k)" for x in sorted(origin)])


def fold(parts, op):
    result = parts[-1]
    for part in reversed(parts[:-1]):
        result = f"({op} {part} {result})"
    return result


def reduction(line):
    names = sorted(line.origin)
    row = " × ".join(["Int"] * len(names))
    definitions = ""
    for i, (f, d) in enumerate(line.quotients):
        definitions += f"def quot{i} := {linear(f)} / {numeral(d)}\n"
    origin = {x: linear(f) for x, f in line.origin.items()}
    cuts = [f"(Expr.le {numeral(a)} {linear(b)})" for a, b in line.cuts]
    region = fold(cuts, "Expr.meet") if cuts else "Expr.free"
    definitions += f"def region := {region}\n"
    definitions += f"def make (_k : Int) : {row} := {mapping(origin, line.step)}\n"
    moving = [x for x in names if line.step[x]]
    index = "0"
    if moving:
        x = min(moving, key=lambda x: abs(line.step[x]))
        coord = fields(names)[x][1]
        a, b = (coord, origin[x]) if line.step[x] > 0 else (origin[x], coord)
        index = f"({a} - {b}) / {numeral(abs(line.step[x]))}"
    definitions += f"def indexOf (_row : {row}) : Int := {index}\n"
    simp = "region, Expr.holds, feasible, make, indexOf, Bool.and_eq_true, decide_eq_true_eq"
    simp += ", true_iff, iff_true, Bool.false_eq_true, true_and, and_true, false_and, and_false, iff_false, false_iff, eq_self"
    simp += "".join(f", quot{i}" for i in range(len(line.quotients)))
    definitions += (
        "def changeOfVars : Reduction region.holds feasible := ⟨make, indexOf, "
        "(by intro k; simp only [feasible, Bool.and_eq_true, decide_eq_true_eq] <;> "
        f"simp only [{simp}] <;> omega), "
        f"(by intro r h; (repeat' apply Prod.ext); all_goals simp only [{simp}] at * <;> omega)⟩\n"
    )
    return definitions


def decision(p, line):
    q = p["ask"]
    if q in ("min", "max"):
        slope, _ = line.restrict(eliminate.affine(p["cost"]))
        if q == "max":
            slope = -slope
        if slope > 0:
            f, method = "id", "region.minimum"
        elif slope < 0:
            f, method = "(fun x => -x)", "region.maximum"
        else:
            f, method = "(fun _ => 0)", "region.choose.constant"
        return (
            f"changeOfVars.optimum cost {f} "
            f"(by intro x y; change cost (make x) ≤ cost (make y) ↔ _; "
            f"simp only [cost, objective, make, id] <;> omega) {method}"
        )
    if q == "prove":
        cuts = [line.restrict(f) for f in eliminate.bounds(p["claim"])] or [(0, {})]
        checks = [f"(region.checkBound {numeral(a)} {linear(b)})" for a, b in cuts]
        return (
            f"Expr.universal changeOfVars claim {fold(checks, 'Expr.checkBoth')} "
            "(by intro k; change _ ↔ claim (make k); "
            "simp [claim] <;> (try simp only [make]) <;> omega)"
        )
    return {
        "one": "changeOfVars.one region.choose",
        "unique": "changeOfVars.unique region.single",
        "count": "changeOfVars.count region.count",
        "classify": "(changeOfVars.count region.count).shape",
        "all": "changeOfVars.all",
    }[q]


def with_reduction(p):
    definitions, target = model(p)
    line = eliminate.eliminate(p)
    return OPTIONS + definitions + reduction(line), target, line


def evaluator(p):
    definitions, target, line = with_reduction(p)
    return definitions, target, "(changeOfVars.one region.choose)", f"({decision(p, line)})"


def witness(p, row):
    names = sorted(p["integers"])
    keys(row, *names)
    return point([numeral(row[x]) for x in names])


def complete(p, value):
    keys(value, "origin", "step", "lower", "upper")
    names = sorted(p["integers"])
    keys(value["origin"], *names)
    keys(value["step"], *names)
    origin = {x: numeral(value["origin"][x]) for x in names}
    f = mapping(origin, value["step"])

    def endpoint(n):
        return "none" if n is None else f"some {numeral(n)}"

    band = f"(⟨{endpoint(value['lower'])}, {endpoint(value['upper'])}⟩ : Band)"
    a = f"(Reduction.image {band}.has (fun _k : Int => {f}))"
    return a, f"Expr.image_band changeOfVars {band} (fun _k : Int => {f}) rfl rfl"


def proofs(p, bundle, only):
    q = p["ask"]
    total = q in ("all", "count", "classify")
    direct = (only == "validity" and q in ("one", "unique")) or (only == "coherence" and total)
    if direct and "refutation" not in bundle:
        definitions, target = model(p)
    else:
        definitions, target, _, response = evaluator(p)
        definitions += f"def result : Decision {target} := {response}\n"
    if "refutation" in bundle:
        require(bundle["refutation"] == ["reduce"])
        return definitions, target, None, "result.no rfl", None
    if only != "validity":
        require(bundle["coherence"] == ["reduce"])
    coh = "True.intro" if total else "result.coherent rfl"
    if only == "coherence":
        return definitions, target, None, coh, None
    require("counterexample" not in bundle)
    value = bundle["answer"]
    code = bundle["validity"]
    if q in ("one", "unique"):
        require(code == ["member"])
        a, proof = witness(p, value), "by change feasible _; unfold feasible; decide"
    elif q in ("min", "max"):
        require(type(code) is list and len(code) == 2 and code[0] == "optimal")
        a, opt = witness(p, value), witness(p, code[1])
        proof = f"result.tied {opt} {a} rfl (by unfold feasible; decide) rfl"
    elif q == "all":
        require(code == ["image"])
        a, proof = complete(p, value)
    else:
        require(code == ["reduce"])
        if q == "count":
            if value == "infinite":
                a = "(none : Option Nat)"
            else:
                require(type(value) is int and 0 <= value and value.bit_length() <= 512)
                a = f"(some {value} : Option Nat)"
        elif q == "classify":
            require(value in ("empty", "singleton", "boundedMany", "unbounded"))
            a = f"Ask.Shape.{value}"
        else:
            require(q == "prove" and value is True)
            a = "()"
        proof = f"(result.yes {a} rfl).validity"
    return definitions, target, a, coh, proof
