"""Run a fixed external workload through the public generator and both checkers."""

from copy import deepcopy
import json

from family import expand
from finite import MAX_STATES, dimensions, volume
from generate import propose
from symbolic import prove
from syntax import keys, require
from verify import check_cases

ROLES = ("one", "unique", "all", "count", "min", "max", "classify", "prove")
MATCHED = {"answer", "refuted"}
DECLINED = {"input", "search"}
ERRORS = (ValueError, RuntimeError, OSError, RecursionError)


def roles(suite):
    return ["prove" if q["ask"] == "prove-le" else q["ask"] for q in suite["template"]["questions"]]


def indices(suite):
    return suite["template"]["parameters"]["n"]


def validate(catalog, suites):
    """The denominator is fixed before invoking any solver."""
    keys(catalog, "edition", "domains")
    require(type(catalog["edition"]) is int and catalog["edition"] > 0)
    domains = catalog["domains"]
    require(type(domains) is dict and domains)
    families = set()
    for title, group in domains.items():
        require(title and type(group) is dict and group, "empty domain")
        for family, scope in group.items():
            require(
                family and family not in families and type(scope) is str and scope,
                "invalid or duplicate family",
            )
            families.add(family)
    seen, core, cases = set(), set(), set()
    require(type(suites) is list and suites)
    for suite in suites:
        f = suite["template"]
        keys(
            suite,
            "id",
            "family",
            "tier",
            "scope",
            "template",
            "expect",
            *(["target"] if "steps" in f else []),
        )
        name, family, tier = suite["id"], suite["family"], suite["tier"]
        require(name and name not in seen and family in families, "invalid benchmark identity")
        seen.add(name)
        require(tier in ("core", "boundary", "scale", "composition", "probe"))
        keys(f["parameters"], "n")
        ns, qs = indices(suite), roles(suite)
        require(ns and all(type(n) is int for n in ns) and len(ns) == len(set(ns)))
        require(len(ns) == len(suite["expect"]), "missing independent expectation")
        require(qs and set(qs) <= set(ROLES) and len(qs) == len(set(qs)), "invalid roles")
        for oracle in suite["expect"]:
            keys(oracle, "count", "refute")
            c, negative = oracle["count"], oracle["refute"]
            require(c == "infinite" or (type(c) is int and c >= 0), "invalid cardinality")
            require(
                type(negative) is list and set(negative) <= set(qs) - {"count", "classify", "all"}
            )
            require(len(negative) == len(set(negative)))
            for q in set(qs) & {"one", "unique", "min", "max", "prove"}:
                if c == 0:
                    require((q in negative) == (q != "prove"), "inconsistent empty outcome")
                elif q in ("one", "unique") or (q in ("min", "max") and c != "infinite"):
                    require((q in negative) == (q == "unique" and c != 1), "inconsistent promise")
        for n in ns:
            for question in public_questions(suite, n):
                case = json.dumps(question, sort_keys=True)
                require(case not in cases, "duplicate concrete benchmark question")
                cases.add(case)
        if tier == "core":
            require(family not in core and set(qs) == set(ROLES), "one full core per family")
            core.add(family)


def public_questions(suite, n):
    """Instantiate the independent input directly, without the template compiler."""
    f = suite["template"]
    base = suite.get("target", {k: v for k, v in f.items() if k not in ("parameters", "questions")})

    def bind(v):
        if type(v) is list:
            return [bind(x) for x in v]
        if type(v) is dict:
            return {k: bind(x) for k, x in v.items()}
        return n if v == "$n" else v

    return [bind({**base, **q}) for q in f["questions"]]


def same(a, b):
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def outcome(bundle, question, role, oracle):
    """Only a full release or a checked refutation can meet an expectation."""
    negative = "refutation" in bundle
    targets = {"faithful", "coverage"} | (
        {"refuted"} if negative else {"coherent", "correct", "released"}
    )
    if set(bundle["provenance"]["axioms"]) != targets or not same(question, bundle["problem"]):
        return "unverified"
    count = oracle["count"]
    occupied = "empty" if count == 0 else "inhabited"
    if bundle["coverage"]["status"] != occupied or (role in oracle["refute"]) != negative:
        return "mismatch"
    if negative:
        return "refuted"
    value = bundle["answer"]
    if role == "count" and not same(value, count):
        return "mismatch"
    if role == "classify":
        shape = {0: "empty", 1: "singleton", "infinite": "unbounded"}.get(count, "boundedMany")
        if value != shape:
            return "mismatch"
    if role == "all" and "domains" in question and len(value) != count:
        return "mismatch"
    return "answer"


def failure(error, stage):
    timed_out = isinstance(error, TimeoutError) or "timed out" in str(error)
    code = "timeout" if timed_out else "unverified"
    if stage in DECLINED:
        if isinstance(error, ValueError) and not timed_out:
            return stage
        return stage + "-" + code
    return code


def measure(suite):
    """Preserve every planned cell, even when generation or a checker fails."""
    f, qs = suite["template"], roles(suite)
    proof = None
    if suite["tier"] == "core" or "steps" in f:
        try:
            report = prove(deepcopy(f))
            targets = {"faithful", "coverage", "resolved", "verified", "covered"}
            if "steps" in f:
                targets.add("designed")
            expected = {f"Family{i}.{t}" for i in range(len(qs)) for t in targets}
            require(report["scope"] == "all integers" and report["parameters"] == ["n"])
            require(expected <= report["provenance"]["axioms"].keys())
            proof = "verified"
        except ERRORS as error:
            proof = failure(error, "proof")

    matrix, batch = [], []
    for i, n in enumerate(indices(suite)):
        row = ["unverified"] * len(qs)
        matrix.append(row)
        try:
            generated = expand(deepcopy(dict(f, parameters={"n": [n]})))
        except ERRORS as error:
            row[:] = [failure(error, "input")] * len(qs)
            continue
        questions = public_questions(suite, n)
        if not same(questions, generated):
            row[:] = ["wrong-input"] * len(qs)
            continue
        for j, p in enumerate(generated):
            try:
                candidate = propose(deepcopy(p))
            except ERRORS as error:
                row[j] = failure(error, "search")
                continue
            batch.append((i, j, questions[j], candidate))

    def verify(rows):
        if not rows:
            return
        try:
            checked = check_cases([(p, b) for _, _, p, b in rows])
            require(len(checked) == len(rows), "incomplete batch")
        except ERRORS as error:
            code = failure(error, "verification")
            # A failed batch has no publishable results, even if a retry would pass.
            for i, j, _, _ in rows:
                matrix[i][j] = code
            return
        for (i, j, p, _), (bundle, _) in zip(rows, checked):
            matrix[i][j] = outcome(bundle, p, qs[j], suite["expect"][i])

    pending, work = [], 0
    for entry in batch:
        p = entry[2]
        size = volume(dimensions(p["domains"])) if "domains" in p else 1
        if len(pending) == 32 or work + size > MAX_STATES:
            verify(pending)
            pending, work = [], 0
        pending.append(entry)
        work += size
    verify(pending)
    return {"proof": proof, "rows": matrix}
