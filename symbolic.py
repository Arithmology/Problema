"""Generate universal Lean theorems over integer parameters, without expanding a grid."""

import json
from pathlib import Path

import design
import fidelity
import finite
import language
import systems
from replay import check
from syntax import MAX_BYTES, Parameter, number, problem, require
from templates import instantiate, templates
from verify import HEADER, expression, integer_model


def evaluator(p):
    q = p["ask"]
    if "integers" in p:
        definitions, target, hit, response = systems.evaluator(p)
    elif "domains" in p:
        _, definitions, target = finite.model(p, symbolic=True)
        methods = {
            "one": "choose",
            "unique": "single",
            "count": "cardinality",
            "all": "enumerate",
            "min": "optimum cost",
            "max": "optimum cost",
            "prove": "checkAll claim",
            "classify": "shape",
        }
        hit = "solutions.choose"
        response = f"(solutions.{methods[q]})"
    else:
        definitions, target = integer_model(p)
        e = p["where"]
        if e[0] == "square":
            n = number(e[1])
            pred, space, equality = (
                f"(square {n})",
                f"IntSpace.squares {n}",
                f"IntSpace.squares_exact {n}",
            )
        else:
            expr = expression(e)
            pred, space, equality = (
                f"{expr}.holds",
                f"IntSpace.band {expr}.norm",
                f"IntSpace.band_exact {expr}",
            )
        definitions += f"def region := {space}\n"
        hit = f"(by change Decision (Ask.one {pred}); rw [{equality}]; exact region.choose)"
        methods = {
            "one": "choose",
            "unique": "single",
            "all": "enumerate",
            "count": "cardinality",
            "min": "minimum",
            "max": "maximum",
            "classify": "shape",
        }
        solve = (
            f"IntSpace.upper {number(p['bound'])} region"
            if q == "prove-le"
            else "region." + methods[q]
        )
        response = f"(by rw [{equality}]; exact {solve})"
    # Local definitions share the parameter binders. Never interpolate a public name.
    local = "".join(
        "  let " + s.removeprefix("def ") + "\n"
        for s in definitions.splitlines()
        if s.startswith("def ")
    )
    return local + f"  Evaluation.mk compiled {target} {hit} {response}\n"


def declarations(raw, binding, used, i, *, steps=None):
    if steps is not None:
        seed = raw
        raw, forward, inverse = design.derive(seed, steps, binding)
    p = problem(instantiate(raw, binding, used), symbolic=True)
    text = language.render(raw)
    decoded = language.parse(text, template=True)
    require(
        json.dumps(decoded, sort_keys=True) == json.dumps(raw, sort_keys=True),
        "wording changes the family",
    )

    # Bind the decoded names independently of grid substitution. A swapped or
    # dropped parameter must fail even when the example values coincide.
    def bind_reference(t):
        if type(t) is dict:
            return {k: bind_reference(v) for k, v in t.items()}
        if type(t) is list:
            return [bind_reference(v) for v in t]
        if type(t) is str and t.startswith("$"):
            require(t[1:] in binding, "unbound reference parameter")
            return Parameter(sorted(binding).index(t[1:]))
        return t

    ref = problem(bind_reference(decoded), symbolic=True)
    args = " ".join(x.term() for x in binding.values())
    bind = f" ({args} : Int)" if args else ""

    def call(name):
        return f"({name} {args})" if args else name

    ns = f"Family{i}"
    model = call("evaluate")
    reference = call("reference")
    code = f"namespace {ns}\n"
    if "integers" in p:
        code += systems.OPTIONS
    code += f"def reference{bind} := " + fidelity.reference(ref).removeprefix("def reference := ")
    code += f"def evaluate{bind} :=\n" + evaluator(p)
    code += f"""theorem faithful{bind} : Faithful {reference} {model}.compiled {model}.target :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem coverage{bind} : Coverage {model}.compiled.feasible {model}.support.value :=
  {model}.support.coverage
theorem resolved{bind} : Resolved {model}.target {model}.answer.value :=
  {model}.answer.checked
theorem verified{bind} :
    Coverage {reference}.feasible {model}.support.value ∧
    Resolved {reference}.problem {model}.answer.value :=
  family_checked {call("faithful")} {call("coverage")} {call("resolved")}
theorem covered{bind} :
    ({model}.support.value.isSome ∧ {model}.answer.value.isSome) ↔
    ((∃ x, {reference}.feasible x) ∧ {reference}.problem.coherent) :=
  covered_iff {call("verified")}
"""
    names = ["faithful", "coverage", "resolved", "verified", "covered"]
    if steps is not None:
        extra, seed_text = design.proof(seed, p, (forward, inverse), binding, bind, call)
        code += extra
        names.append("designed")
        text = {"seed": seed_text, "generated": text}
    if p["ask"] == "prove-le":
        bound = number(p["bound"])
        e = p["where"]
        if e[0] == "square":
            n = number(e[1])
            criterion = f"IntSpace.root {n} * IntSpace.root {n} = {n} ∧ IntSpace.root {n} ≤ {bound}"
            proof = f"IntSpace.square_upper {n} {bound}"
        else:
            expr = expression(e)
            criterion = f"∃ h, {expr}.norm.hi = some h ∧ {expr}.norm.has h ∧ h ≤ {bound}"
            proof = f"IntSpace.band_upper {expr} {bound}"
        code += f"""theorem criterion{bind} :
    ({model}.support.value.isSome ∧ {model}.answer.value.isSome) ↔
    {criterion} := by
  rw [{call("covered")}, {call("faithful")}.transfer, {call("faithful")}.agree]
  exact {proof}
"""
        names.append("criterion")
    return code + f"end {ns}\n", text, [f"{ns}.{name}" for name in names]


def prove(f, emit=None, expected=None):
    params, queries = templates(f, symbolic=True)
    require(len(queries) <= 64, "at most 64 symbolic questions per proof")
    binding = {name: Parameter(i) for i, name in enumerate(sorted(params))}
    used = set()
    source, statements, targets = HEADER, [], []
    for i, raw in enumerate(queries):
        code, text, names = declarations(raw, binding, used, i, steps=f.get("steps"))
        source += code
        statements.append(text)
        targets.extend(names)
    require(used == binding.keys(), "unused parameter")
    actual = {
        "parameters": list(binding),
        "scope": "all integers",
        "statements": statements,
        "provenance": check(source, targets),
    }
    require(
        len(json.dumps(actual, separators=(",", ":"))) < MAX_BYTES, "family certificate too large"
    )
    if expected is not None:
        require(actual == expected, "family certificate mismatch")
    if emit:
        with Path(emit).open("x", encoding="utf8") as file:
            file.write(source)
            for name in targets:
                file.write(f"#print axioms {name}\n")
    return actual
