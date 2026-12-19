"""Generate integer families by composing reversible coordinate changes."""

import json

import fidelity
import language
from finite import expression, point
from syntax import MAX_BYTES, problem, require
from systems import fields
from templates import instantiate


def substitute(expr, mapping):
    if type(expr) is not list:
        return expr
    if len(expr) == 2 and expr[0] == "var":
        require(type(expr[1]) is str and expr[1] in mapping, "unknown coordinate")
        return mapping[expr[1]]
    return [substitute(x, mapping) for x in expr]


def derive(seed, steps, binding):
    """Expand a recipe into ordinary public data. No recipe is needed to solve it."""
    require("integers" in seed, "design steps require an integer system")
    require(type(steps) is list and 1 <= len(steps) <= 12, "expected 1 to 12 design steps")
    problem(instantiate(seed, binding, set()), symbolic=True)
    p = dict(seed)
    forward = {x: ["var", x] for x in seed["integers"]}
    inverse = forward.copy()
    for step in steps:
        require(type(step) is list and len(step) == 3, "expected an operation, name and term")
        op, x, term = step
        require(type(x) is str and x.isidentifier() and len(x) <= 32)
        other = {y: e for y, e in forward.items() if y != x}
        # Check arity, variables and size before doing any expansion.
        expression(instantiate(term, binding, set()), fields(sorted(other)), int)
        value = substitute(term, other)
        if op == "define":
            require(x not in forward, "coordinate already defined")
            p["integers"] = [*p["integers"], x]
            p["where"] = ["and", p["where"], ["eq", ["var", x], term]]
            forward[x] = value
        else:
            require(op in ("shift", "reflect") and x in forward, "invalid coordinate change")
            forward[x] = ["add", forward[x], value] if op == "shift" else ["sub", value, forward[x]]
            undo = {y: ["var", y] for y in forward}
            undo[x] = ["sub", undo[x], term] if op == "shift" else ["sub", term, undo[x]]
            for key in ("where", "claim", "cost"):
                if key in p:
                    p[key] = substitute(p[key], undo)
            inverse = {y: substitute(e, undo) for y, e in inverse.items()}
        problem(instantiate(p, binding, set()), symbolic=True)
        for mapping, names in ((forward, seed["integers"]), (inverse, p["integers"])):
            for e in mapping.values():
                expression(instantiate(e, binding, set()), fields(sorted(names)), int)
    require(len(json.dumps(p)) <= MAX_BYTES, "expanded problem too large")
    return p, forward, inverse


def proof(seed, p, maps, binding, bind, call):
    """Prove both inverse laws against the two independently decoded readings."""
    text = language.render(seed)
    decoded = language.parse(text, template=True)
    require(json.dumps(decoded, sort_keys=True) == json.dumps(seed, sort_keys=True))
    base = problem(instantiate(decoded, binding, set()), symbolic=True)
    code = f"def seed{bind} := " + fidelity.reference(base).removeprefix("def reference := ")
    src, dst = call("seed"), call("reference")
    local = ""
    for name, spec, mapping in zip(("before", "after"), (base, p), maps):
        names = sorted(spec["integers"])
        row = " × ".join(["Int"] * len(names))
        variables = fields(names)
        test = expression(spec["where"], variables, bool)
        terms = [
            expression(instantiate(mapping[x], binding, set()), variables, int)
            for x in sorted(mapping)
        ]
        local += f"  let {name} (_row : {row}) : Prop := {test} = true\n"
        fn = "up" if name == "before" else "down"
        local += f"  let {fn} (_row : {row}) := {point(terms)}\n"
    q = base["ask"]
    require(q == p["ask"])
    if q in ("min", "max", "prove"):
        is_cost = q != "prove"
        key, kind = ("cost", int) if is_cost else ("claim", bool)
        values = []
        for spec in (base, p):
            v = expression(spec[key], fields(sorted(spec["integers"])), kind)
            values.append(v if is_cost else f"{v} = true")
        a, b = values
        # The role and the pointwise objective/claim are both part of the proof.
        relation = "=" if is_cost else "↔"
        promise = (
            f"{src}.question = .{q} (fun _row => {a}) ∧ "
            f"{dst}.question = .{q} (fun _row => {b}) ∧ "
            f"∀ r, (let _row := r; {a}) {relation} (let _row := _link.forward r; {b})"
        )
        finish = (
            "  refine ⟨link, rfl, rfl, ?_⟩\n  intro r\n"
            "  simp only [link, Bool.and_eq_true, decide_eq_true_eq] <;> "
            "(try simp only [up]) <;> omega\n"
        )
    else:
        ask = "classifySize" if q == "classify" else q
        promise = f"{src}.question = .{ask} ∧ {dst}.question = .{ask}"
        finish = "  exact ⟨link, rfl, rfl⟩\n"
    code += f"""theorem designed{bind} :
    ∃ _link : Reduction {src}.feasible {dst}.feasible, {promise} := by
{local}  let link : Reduction before after := ⟨up, down, by
    intro x
    simp only [before, after, Bool.and_eq_true, decide_eq_true_eq]
    simp only [up, down, Prod.ext_iff, and_true, true_and, true_iff, iff_true, Bool.false_eq_true, and_false, false_and, iff_false, false_iff] <;> omega, by
    intro y h
    simp only [after, Bool.and_eq_true, decide_eq_true_eq] at h
    (repeat' apply Prod.ext)
    all_goals simp only [up, down] <;> omega⟩
{finish}"""
    return code, text
