"""Reconstruct Lean goals from a public specification. Never import the generator."""

import argparse
from pathlib import Path
import sys

from replay import check
from syntax import answer, keys, number, problem, read, require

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


def predicate(e, normal):
    """The goal uses e. The supplied normal form occurs only inside the proof."""
    if e[0] == "square":
        n = number(e[1])
        return f"(square {n})", f"square_replay {n} {number(normal)} (by decide)"

    def option(val):
        return "none" if val is None else f"some {number(val)}"

    require(type(normal) is list and len(normal) == 2)
    band = f"⟨{option(normal[0])}, {option(normal[1])}⟩"
    src = expression(e)
    return f"{src}.holds", f"Expr.replay {src} {band} (by decide)"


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


def coherence(q, code):
    match code:
        case ["total"] if q in ("classify", "count", "all"):
            return "exact True.intro"
        case ["exists", x] if q == "one":
            return f"refine ⟨{number(x)}, ?_⟩"
        case ["unique", x] if q == "unique":
            return f"refine ⟨{number(x)}, ?_, fun y hy => ?_⟩"
        case ["optimum", x] if q in ("min", "max"):
            return f"refine ⟨{number(x)}, ?_, fun y hy => ?_⟩"
        case ["upper"] if q == "prove-le":
            return "intro x hx"
    raise ValueError("invalid coherence rule")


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


def theorem(name, goal, replay, proof):
    steps = [f"rw [{replay}]", *proof.splitlines()]
    if proof != "exact True.intro":
        simp = "Band.has" if replay.startswith("Expr") else "roots"
        steps += [f"all_goals (try simp [{simp}] at *)", "all_goals omega"]
    body = "\n  ".join(steps)
    return f"theorem {name} : {goal} := by\n  {body}\n"


def declarations(p, bundle, only="both", index=0):
    """No string from a submitted proof is evaluated or copied as source code."""
    problem(p)
    require(only in ("both", "coherence", "validity"))
    require(type(bundle) is dict)
    negative = "refutation" in bundle
    counter = "counterexample" in bundle
    if negative:
        fields = ("refutation",)
    elif counter:
        fields = ("coherence", "answer", "counterexample")
    else:
        fields = ("coherence", "answer", "validity")
    keys(bundle, "problem", "normal", *fields)
    require(problem(bundle["problem"]) == p, "certificate bound to a different problem")
    pred, replay = predicate(p["where"], bundle["normal"])
    stmt = contract(p, pred)
    q = p["ask"]
    lines = [f"namespace Case{index}"]
    if negative:
        require(only != "validity", "no solution in a refutation")
        lines.append(
            theorem("refuted", f"¬ {stmt}.coherent", replay, refutation(q, bundle["refutation"]))
        )
        status = "REFUTED coherence"
    else:
        if only != "validity":
            lines.append(
                theorem("coherent", f"{stmt}.coherent", replay, coherence(q, bundle["coherence"]))
            )
        if only != "coherence":
            a = answer(q, bundle["answer"])
            if counter:
                require(q == "all", "only set comparisons take a counterexample")
                x = number(bundle["counterexample"])
                lines.append(
                    theorem(
                        "incorrect", f"¬ {stmt}.valid {a}", replay, f"intro h\nhave bad := h {x}"
                    )
                )
            else:
                lines.append(
                    theorem(
                        "correct",
                        f"{stmt}.valid {a}",
                        replay,
                        validity(q, bundle["answer"], bundle["validity"]),
                    )
                )
        if only == "both" and not counter:
            lines.append(f"theorem released : Certified {stmt} {a} := ⟨coherent, correct⟩")
        status = "VERIFIED " + ("coherence + validity" if only == "both" else only)
        if counter and only != "coherence":
            status = (
                "REFUTED validity"
                if only == "validity"
                else "VERIFIED coherence / REFUTED validity"
            )
    lines.append(f"end Case{index}\n")
    return "\n".join(lines), status


def verify(p, bundle, only="both", emit=None):
    body, status = declarations(p, bundle, only)
    source = HEADER + body
    check(source)
    if emit:
        with Path(emit).open("x", encoding="utf8") as file:
            file.write(source)
    return status


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", help="expected public problem")
    parser.add_argument("bundle", help="untrusted JSON submission")
    parser.add_argument("--only", choices=("coherence", "validity", "both"), default="both")
    parser.add_argument("--emit", help="write the checked Lean derivation to a new file")
    args = parser.parse_args()
    status = verify(read(args.problem), read(args.bundle), args.only, args.emit)
    print(status)
    if "REFUTED" in status:
        sys.exit(2)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, RecursionError) as err:
        sys.exit(f"unverified: {err}")
