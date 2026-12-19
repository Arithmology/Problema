"""The public grammar shared by finite grids and symbolic proofs."""

from syntax import integer, keys, require


def templates(f, *, symbolic=False):
    require(type(f) is dict)
    shared = ("where",) + tuple(k for k in ("domains", "integers") if k in f)
    require(len(shared) <= 2, "mixed domain languages")
    keys(f, "parameters", "questions", *shared, *(["steps"] if "steps" in f else []))
    if "steps" in f:
        require("integers" in f and type(f["steps"]) is list and f["steps"], "invalid steps")
    params, questions = f["parameters"], f["questions"]
    require(type(params) is dict and len(params) <= 8)
    require(type(questions) is list and questions)
    size = len(questions)
    for var, domain in params.items():
        require(var.isidentifier() and type(domain) is list and domain)
        for n in domain:
            integer(n)
        size *= len(domain)
    require(symbolic or size <= 512, "at most 512 instantiations per grid")
    rows = []
    for query in questions:
        require(type(query) is dict and not {"where", "domains", "integers"}.intersection(query))
        rows.append({**{k: f[k] for k in shared}, **query})
    return params, rows


def instantiate(t, binding, used):
    if type(t) is dict:
        return {k: instantiate(v, binding, used) for k, v in t.items()}
    if type(t) is list:
        return [instantiate(x, binding, used) for x in t]
    if type(t) is str and t.startswith("$"):
        name = t[1:]
        require(name in binding, f"unbound parameter {name}")
        used.add(name)
        return binding[name]
    return t
