"""Reconstruct Lean goals from a public specification. Never import the generator."""

import argparse
import json
from pathlib import Path
import sys

import fidelity
import finite
import language
from replay import check
from syntax import MAX_BYTES, answer, keys, number, problem, read, require

HEADER = "import Problema\nopen Problema\nset_option autoImplicit false\n"


def expression(e):
    match e:
        case ["free"]:
            return "Expr.free"
        case ["le", a, b]:
            return f"(Expr.le {number(a)} {number(b)})"
        case ["and", l, r]:
            return f"(Expr.meet {expression(l)} {expression(r)})"
        case ["move", k, sub]:
            return f"(Expr.move {number(k)} {expression(sub)})"
        case ["reflect", sub]:
            return f"(Expr.reflect {expression(sub)})"
    raise ValueError("invalid expression")


def integer_model(p):
    e, q = p["where"], p["ask"]
    pred = f"(square {number(e[1])})" if e[0] == "square" else f"{expression(e)}.holds"
    if q == "prove-le":
        query = f"(.prove (fun x => x ≤ {number(p['bound'])}))"
    elif q in ("min", "max"):
        query = f"(.{q} id)"
    elif q == "classify":
        query = ".classifyInt"
    else:
        query = "." + q
    return f"def compiled := Meaning.mk (X := Int) none {pred} {query}\n", contract(p, pred)


def reduction(e, normal):
    """The goal uses e. The supplied normal form occurs only inside the proof."""
    if e[0] == "square":
        n = number(e[1])
        return f"square_replay {n} {number(normal)} (by decide)"

    def option(val):
        return "none" if val is None else f"some {number(val)}"

    require(type(normal) is list and len(normal) == 2)
    band = f"⟨{option(normal[0])}, {option(normal[1])}⟩"
    src = expression(e)
    return f"Expr.replay {src} {band} (by decide)"


def contract(p, pred):
    q = p["ask"]
    if q in ("min", "max"):
        cost = "id" if q == "min" else "(fun x => -x)"
        return f"(Ask.optimize {pred} {cost})"
    if q == "prove-le":
        return f"(Ask.prove (∀ x, {pred} x → x ≤ {number(p['bound'])}))"
    return f"(Ask.{q} {pred})"


def direction(d):
    require(type(d) is int and d in (-1, 1))
    return d > 0


def coherence(q, code, replay):
    match code:
        case ["total"] if q in ("classify", "count", "all"):
            # A total question is coherent before solving it. Avoid importing solver axioms.
            return "by\n  exact True.intro"
        case ["exists", x] if q == "one":
            steps = f"refine ⟨{number(x)}, ?_⟩"
        case ["unique", x] if q == "unique":
            steps = f"refine ⟨{number(x)}, ?_, fun y hy => ?_⟩"
        case ["optimum", x] if q in ("min", "max"):
            steps = f"refine ⟨{number(x)}, ?_, fun y hy => ?_⟩"
        case ["upper"] if q == "prove-le":
            steps = "intro x hx"
        case _:
            raise ValueError("invalid coherence rule")
    return derivation(replay, steps)


def refutation(q, code):
    match code:
        case ["empty"] if q in ("min", "max", "one", "unique"):
            return "rintro ⟨x,hx⟩" if q == "one" else "rintro ⟨x,hx,_⟩"
        case ["two", x, y] if q == "unique":
            return f"apply Evidence.two {number(x)} {number(y)}"
        case ["improve"] if q in ("min", "max"):
            op = "-" if q == "min" else "+"
            return f"apply Evidence.no_optimum\nintro x hx\nrefine ⟨x {op} 1, ?_⟩"
        case ["counterexample", x] if q == "prove-le":
            return f"intro h\nhave bad := h {number(x)}"
    raise ValueError("invalid refutation rule")


def validity(q, a, code):
    match code:
        case ["member"] if q in ("one", "unique"):
            return f"dsimp only [Ask.{q}]"
        case ["extensional"] if q == "all":
            return "intro x"
        case ["optimal"] if q in ("min", "max"):
            return "refine ⟨?_, fun y hy => ?_⟩"
        case ["upper"] if q == "prove-le":
            return "intro x hx"
        case ["empty"] if q == "classify" and a == "empty":
            return "rintro ⟨x,hx⟩"
        case ["unique", x] if q == "classify" and a == "singleton":
            return f"refine ⟨{number(x)}, ?_, fun y hy => ?_⟩"
        case ["bounded", x, y] if q == "classify" and a == "boundedMany":
            lo, hi = number(x), number(y)
            return f"refine ⟨⟨{lo}, {hi}, ?_⟩, ⟨{lo}, {hi}, fun z hz => ?_⟩⟩"
        case ["escape", x, d] if q == "classify" and a == "unbounded":
            lemma = "escape" if direction(d) else "reverseEscape"
            return f"apply Evidence.{lemma} {number(x)}\nintro y hy"
        case ["ray", x, d] if q == "count" and a == "infinite":
            lemma = "ray" if direction(d) else "reverseRay"
            return f"apply Evidence.{lemma} {number(x)}\nintro y hy"
        case ["enumerate", x] if q == "count" and type(a) is int:
            return f"apply Evidence.enumerate {number(x)} {a}\nintro y"
        case ["pair", x, y] if q == "count" and a == 2:
            return f"apply Evidence.pair {number(x)} {number(y)} (by decide)\nintro z"
    raise ValueError("invalid validity rule")


def derivation(replay, proof):
    steps = [f"rw [{replay}]", *proof.splitlines()]
    simp = "Band.has" if replay.startswith("Expr") else "roots"
    steps += [f"all_goals (try simp [{simp}] at *)", "all_goals omega"]
    return "by\n  " + "\n  ".join(steps)


def integer_proofs(p, bundle, only):
    definitions, stmt = integer_model(p)
    replay = reduction(p["where"], bundle["normal"])
    q = p["ask"]
    if "refutation" in bundle:
        proof = derivation(replay, refutation(q, bundle["refutation"]))
        return definitions, stmt, None, proof, None
    coh = None if only == "validity" else coherence(q, bundle["coherence"], replay)
    if only == "coherence":
        return definitions, stmt, None, coh, None
    a = answer(q, bundle["answer"])
    if "counterexample" in bundle:
        require(q == "all", "only set comparisons take a counterexample")
        x = number(bundle["counterexample"])
        steps = f"intro h\nhave bad := h {x}"
    else:
        steps = validity(q, bundle["answer"], bundle["validity"])
    return definitions, stmt, a, coh, derivation(replay, steps)


def declarations(p, bundle, only="all", index=0):
    """No string from a submitted proof is evaluated or copied as source code."""
    problem(p)
    only = "all" if only == "both" else only  # Legacy spelling of a full check.
    require(only in ("all", "coherence", "validity", "fidelity"))
    require(type(bundle) is dict)
    negative = "refutation" in bundle
    counter = "counterexample" in bundle
    standalone = only == "fidelity" and bundle.keys() <= {"problem", "fidelity", "provenance"}
    if standalone:
        fields = ()
    elif negative:
        require(only != "validity", "no solution in a refutation")
        fields = ("refutation",)
    elif counter:
        fields = ("coherence", "answer", "counterexample")
    else:
        fields = ("coherence", "answer", "validity")
    if "provenance" in bundle:
        fields = (*fields, "provenance")
    if "fidelity" in bundle:
        require(type(bundle["fidelity"]) is str, "invalid fidelity wording")
        fields = (*fields, "fidelity")
    if "domains" not in p and not standalone:
        fields = (*fields, "normal")
    keys(bundle, "problem", *fields)
    # Python equality identifies True with 1. The public grammar distinguishes them.
    require(
        json.dumps(bundle["problem"], sort_keys=True) == json.dumps(p, sort_keys=True),
        "certificate bound to a different problem",
    )
    if only == "fidelity":
        if "domains" in p:
            _, definitions, stmt = finite.model(p)
        else:
            definitions, stmt = integer_model(p)
    else:
        translate = finite.proofs if "domains" in p else integer_proofs
        definitions, stmt, a, coh, valid = translate(p, bundle, only)
    proofs = {}

    def add(name, goal, proof):
        proofs[name] = f"theorem {name} : {goal} := {proof}\n"

    if only in ("fidelity", "all"):
        _, ref = fidelity.readback(p, bundle.get("fidelity"))
        definitions += fidelity.reference(ref)
        add("faithful", f"Faithful reference compiled {stmt}", "⟨rfl, rfl, rfl, rfl⟩")

    if only == "fidelity":
        status = "VERIFIED fidelity"
    elif negative:
        add("refuted", f"¬ {stmt}.coherent", coh)
        status = "REFUTED coherence"
    else:
        if only != "validity":
            add("coherent", f"{stmt}.coherent", coh)
        if only != "coherence":
            if counter:
                add("incorrect", f"¬ {stmt}.valid {a}", valid)
            else:
                add("correct", f"{stmt}.valid {a}", valid)
        if only == "all" and not counter:
            add(
                "released",
                f"Released reference compiled {stmt} {a}",
                "⟨faithful, coherent, correct⟩",
            )
        status = "VERIFIED " + ("coherence + validity" if only == "all" else only)
        if counter and only != "coherence":
            status = (
                "REFUTED validity"
                if only == "validity"
                else "VERIFIED coherence / REFUTED validity"
            )
    if only == "all":
        status = "VERIFIED fidelity / " + status
    prefix = f"Case{index}"
    body = f"namespace {prefix}\n" + definitions + "\n".join([*proofs.values(), f"end {prefix}\n"])
    return body, status, [f"{prefix}.{name}" for name in proofs]


def provenance(report, targets):
    axioms = {name.split(".")[-1]: report["axioms"][name] for name in targets}
    return {"lean": report["lean"], "axioms": axioms}


def check_cases(pairs, only="all", emit=None):
    """Verify first, then attach dependencies. No proposal supplies its own premise."""
    only = "all" if only == "both" else only
    source = HEADER
    cases = []
    for i, (p, bundle) in enumerate(pairs):
        if only in ("all", "fidelity") and type(bundle) is dict and "fidelity" not in bundle:
            bundle = {**bundle, "fidelity": language.render(problem(p))}
        body, status, targets = declarations(p, bundle, only, i)
        source += body
        cases.append((bundle, status, targets))
    names = [name for _, _, targets in cases for name in targets]
    report = check(source, names)
    checked = []
    for bundle, status, targets in cases:
        actual = provenance(report, targets)
        if "provenance" in bundle:
            claimed = bundle["provenance"]
            keys(claimed, "lean", "axioms")
            if only != "all":
                # Single-judgment checks make no claim about the other proofs.
                require(type(claimed["axioms"]) is dict)
                claimed = {
                    "lean": claimed["lean"],
                    "axioms": {k: v for k, v in claimed["axioms"].items() if k in actual["axioms"]},
                }
            require(claimed == actual, "provenance does not match the checked proof")
        result = {**bundle, "provenance": actual}
        require(
            len(json.dumps(result, separators=(",", ":"))) <= MAX_BYTES, "certificate too large"
        )
        checked.append((result, status))
    if emit:
        with Path(emit).open("x", encoding="utf8") as file:
            file.write(source)
            for name in names:
                file.write(f"#print axioms {name}\n")
    return checked


def verify(p, bundle, only="all", emit=None):
    return check_cases([(p, bundle)], only, emit)[0][1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", help="expected public problem")
    parser.add_argument("bundle", nargs="?", help="untrusted JSON submission")
    parser.add_argument(
        "--only", choices=("fidelity", "coherence", "validity", "all", "both"), default="all"
    )
    parser.add_argument("--intent", help="require an independently supplied controlled statement")
    parser.add_argument("--emit", help="write the checked Lean derivation to a new file")
    args = parser.parse_args()
    require(args.bundle or args.only == "fidelity", "missing submission")
    p = read(args.problem)
    bundle = read(args.bundle) if args.bundle else {"problem": p}
    if args.intent:
        require(args.only not in ("coherence", "validity"), "--intent requires a fidelity check")
        wording = language.read_wording(args.intent)
        require(
            type(bundle) is dict and bundle.get("fidelity", wording) == wording,
            "submission disagrees with supplied intent",
        )
        bundle["fidelity"] = wording
    status = verify(p, bundle, args.only, args.emit)
    print(status)
    if "REFUTED" in status:
        sys.exit(2)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, RecursionError) as err:
        sys.exit(f"unverified: {err}")
