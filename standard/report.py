"""Derive the public register from the catalog and freshly checked evidence."""

from collections import Counter
import json

from standard.assess import DECLINED, MATCHED, ROLES, indices, public_questions, roles
from standard.proofs import discharge

LEVELS = {
    None: "Unassessed",
    0: "0 · Unsupported",
    1: "1 · Demonstrated",
    2: "2 · Systematic",
    3: "3 · Measured",
    4: "4 · Complete",
    5: "5 · Composable",
}


def cells(record):
    for row in record["rows"]:
        yield from row


def passed(record):
    if record["tier"] == "core" and record["proof"] != "verified":
        return False
    return record["proof"] in (None, "verified") and all(v in MATCHED for v in cells(record))


def qualified(record):
    """The operational gate includes every non-probe and all unexpected failures."""
    if record["tier"] == "probe":
        return record["proof"] in (None, "verified") and all(
            v in MATCHED | DECLINED for v in cells(record)
        )
    return passed(record)


def maturity(records):
    # No number of successes on samples or individual templates proves closure.
    if not records:
        return None
    if not any(
        "answer" in row and expected["count"] != 0
        for r in records
        for row, expected in zip(r["rows"], r["expect"])
    ):
        return 0
    core = next((r for r in records if r["tier"] == "core"), None)
    if not core or not passed(core) or core["proof"] != "verified" or len(core["n"]) < 2:
        return 1
    counts = {e["count"] for e in core["expect"]}
    if not ({0, 1} <= counts and any(c == "infinite" or c > 1 for c in counts)):
        return 2
    tier = {r["tier"] for r in records}
    if not {"boundary", "scale"} <= tier or not all(qualified(r) for r in records):
        return 2
    if set(core["roles"]) != set(ROLES):
        return 2
    # Require at least one inhabited success per role and a non-vacuous counterexample.
    for j, q in enumerate(core["roles"]):
        live = {row[j] for row, e in zip(core["rows"], core["expect"]) if e["count"] != 0}
        if "answer" not in live or (q == "prove" and "refuted" not in live):
            return 2
    return 3


def tally(records):
    counts = Counter(v for r in records for v in cells(r))
    attempts = sum(counts.values())
    matched = sum(counts[v] for v in MATCHED)
    generated = (
        attempts
        - counts["wrong-input"]
        - sum(n for k, n in counts.items() if k.startswith("input"))
    )
    proposed = generated - sum(n for k, n in counts.items() if k.startswith("search"))
    return {
        "attempts": attempts,
        "generated": generated,
        "proposed": proposed,
        "certified": matched + counts["mismatch"],
        "matched": matched,
        "refutations": counts["refuted"],
    }


def form(suite):
    """Count question-independent input structures without counting new constants."""
    p = public_questions(suite, indices(suite)[0])[0]

    def erase(value):
        if type(value) is int:
            return "#"
        if type(value) is list:
            return [erase(x) for x in value]
        if type(value) is dict:
            return {k: erase(x) for k, x in value.items()}
        return value

    return json.dumps(
        erase({k: p[k] for k in ("domains", "integers", "where") if k in p}), sort_keys=True
    )


def build(catalog, suites, runs):
    records = {}
    groups = {f: [] for d in catalog["domains"].values() for f in d}
    forms = {}
    for s in suites:
        result = runs[s["id"]]
        if set(result) != {"proof", "rows"}:
            raise ValueError("unexpected evidence fields")
        record = {
            "form": forms.setdefault((s["family"], form(s)), s["id"]),
            "family": s["family"],
            "tier": s["tier"],
            "roles": roles(s),
            "n": indices(s),
            "expect": s["expect"],
            **result,
        }
        if len(record["rows"]) != len(record["n"]) or any(
            len(row) != len(record["roles"]) for row in record["rows"]
        ):
            raise ValueError("incomplete observations")
        if (s["tier"] == "core" or "steps" in s["template"]) and record["proof"] is None:
            raise ValueError("missing parameter proof")
        records[s["id"]] = record
        groups[s["family"]].append(record)
    levels, proofs = discharge({k: maturity(v) for k, v in groups.items()})
    return {
        "edition": catalog["edition"],
        "levels": levels,
        "proofs": proofs,
        "operational": tally(records.values()),
        "benchmarks": records,
    }


def ratio(success, total):
    return f"{success}/{total}" if total else "—"


def score(records):
    return ratio(
        sum(v in MATCHED for r in records for v in cells(r)),
        sum(1 for r in records for _ in cells(r)),
    )


def render(catalog, suites, report):
    levels = report["levels"]
    tests = report["benchmarks"]
    totals = report["operational"]
    assessed = sum(n is not None for n in levels.values())
    supported = sum((n or 0) >= 3 for n in levels.values())
    complete = sum((n or 0) >= 4 for n in levels.values())
    composable = sum(n == 5 for n in levels.values())
    size = len(levels)
    domains = catalog["domains"]
    out = [
        f"# Mathematical coverage · Edition {report['edition']}",
        "",
        f"**{supported} of {size} target families meet the measured standard.** "
        f"{assessed} have been assessed across the roadmap of {len(domains)} areas. "
        f"{size - assessed} remain unassessed.",
        "",
        f"**{complete} complete · {composable} composable.** Lean and Nanoda check all eight question types "
        "for every input of the [typed families](Problema/Standard.lean) and every finite sequence of "
        "[reversible designs](Problema/Composition.lean). These theorems concern the mathematical inputs. "
        "The JSON tools retain their resource limits.",
        "",
        f"**Operational results** · {totals['matched']}/{totals['attempts']} checks matched expectations, "
        f"including {totals['refutations']} certified refutations. "
        "Each check is one question at one parameter value.",
        "",
        "These counts describe the [project roadmap](standard/catalog.json) and the "
        "[fixed workload](standard/benchmarks.json). A large input earns the same credit as a small one. "
        "See the [grading rules](standard/README.md) and [machine-readable results](standard/results.json).",
        "",
        "## Assessed families",
        "",
        "Each stage shows successes over all planned checks, including probes beyond the qualification suite. "
        "A proposal can be an answer or a refutation. Only results replayed by Lean and Nanoda count as certified.",
        "",
        "| Family | Level | Forms¹ | Generated | Proposed | Certified | Matched | Universal² | Composition probes |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    tested = {}
    for family, level in levels.items():
        if level is None:
            continue
        records = [r for r in tests.values() if r["family"] == family]
        tested[family] = records
        stages = tally(records)
        ratios = [
            ratio(stages[k], stages["attempts"])
            for k in ("generated", "proposed", "certified", "matched")
        ]
        shapes = {r["form"] for r in records}
        produced = {r["form"] for r in records if tally([r])["generated"]}
        ratios.insert(0, ratio(len(produced), len(shapes)))
        proofs = [r["proof"] for r in records if r["proof"] is not None]
        ratios.append(ratio(proofs.count("verified"), len(proofs)))
        ratios.append(score([r for r in records if r["tier"] == "composition"]))
        out.append(f"| {family} | {LEVELS[level]} | " + " | ".join(ratios) + " |")
    out += [
        "",
        "¹ Distinct input forms generated over those specified. Changing integer values or the question does not add a form.",
        "",
        "² Each universal check covers all integer parameters of one template. "
        "A dash means no check was specified. The two single-variable families test upper bounds in the Prove column.",
        "",
        "Levels 4 and 5 require separate [proof replays](standard/proofs.py). "
        "The last two columns count individual template proofs and concrete composition checks only.",
        "",
        "### Matched by question",
        "",
        "| Family | " + " | ".join(q.title() for q in ROLES) + " |",
        "|---|" + "---:|" * len(ROLES),
    ]
    for family, records in tested.items():
        by_role = []
        for role in ROLES:
            data = [
                v
                for r in records
                for row in r["rows"]
                for q, v in zip(r["roles"], row)
                if q == role
            ]
            by_role.append(ratio(sum(v in MATCHED for v in data), len(data)))
        out.append(f"| {family} | " + " | ".join(by_role) + " |")
    out += [
        "",
        "## Canonical targets",
        "",
        "The number beside each family is its cumulative level. **—** means unassessed. "
        "**0** means an attempted family has no demonstrated positive result here. "
        "Only levels **3–5** count toward the measured column.",
        "",
        "| Area | Measured | Target families and levels |",
        "|---|---:|---|",
    ]
    for area, group in domains.items():
        labels = []
        for key, title in group.items():
            n = levels[key]
            labels.append(f"**{n if n is not None else '—'}** {title} (`{key}`)")
        count = sum((levels[f] or 0) >= 3 for f in group)
        out.append(f"| {area} | {count}/{len(group)} | " + "<br>".join(labels) + " |")
    out += [
        "",
        "## Workload",
        "",
        "Probes count toward operational results. Declined probes expose limits outside the measured scope. "
        "Input declined means the question could not be generated. Search declined means the solver could not propose an answer. "
        "A checked refutation counts as a match only when the benchmark expects one.",
        "",
        "| Family | Tier | Benchmark | Matched | Other outcomes |",
        "|---|---|---|---:|---|",
    ]
    for suite in suites:
        r = tests[suite["id"]]
        issues = Counter(v for v in cells(r) if v not in MATCHED)
        labels = {"input": "Input declined", "search": "Search declined"}
        notes = [f"{n} × {labels.get(code, code)}" for code, n in sorted(issues.items())]
        if r["proof"] not in (None, "verified"):
            notes.append(f"family proof {r['proof']}")
        out.append(
            f"| {r['family']} | {r['tier']} | {suite['scope']} | {score([r])} | {', '.join(notes) or '—'} |"
        )
    out += [
        "",
        "Generated by `python3 measure.py --write`. CI replays the workload and checks this table on every push and pull request.",
    ]
    return "\n".join(out) + "\n"
