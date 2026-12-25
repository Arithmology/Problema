#!/usr/bin/env python3
"""Read the certified answers in the notation of the set and compare.

    python3 compare.py FOLDER

This is the first step that opens published.jsonl. It writes results.jsonl
with one line per question and prints the tables of the README.
"""
import collections
import hashlib
import json
import math
import os
import re
import sys
from fractions import Fraction

from translate import coefficients, expression

MANY = "no single answer"


def lines(folder, name):
    with open(os.path.join(folder, name)) as file:
        return [json.loads(line) for line in file]


def evaluate(e):
    """A published coefficient such as -5/4."""
    if isinstance(e, int):
        return Fraction(e)
    op, *args = e
    a, *b = map(evaluate, args)
    return {"neg": lambda: -a, "add": lambda: a + b[0], "sub": lambda: a - b[0],
            "mul": lambda: a * b[0], "div": lambda: a / b[0]}[op]()


def polynomial(row, name):
    """Print coefficients the way the set does, up to the order of terms."""
    shown = []
    for k, c in reversed(list(enumerate(row))):
        if c:
            power = [] if not k else [name] if k == 1 else [f"{name}**{k}"]
            size = [] if abs(c.numerator) == 1 and power else [str(abs(c.numerator))]
            text = "*".join(size + power) + (f"/{c.denominator}" if c.denominator > 1 else "")
            shown.append(("- " if c < 0 else "+ ") + text)
    text = " ".join(shown).removeprefix("+ ") or "0"
    return "-" + text[2:] if text[:2] == "- " else text


def trimmed(row):
    while row and not row[-1]:
        row = row[:-1]
    return row


def clock(t):
    return f"{(t // 60 - 1) % 12 + 1}:{t % 60:02} {'PM' if t >= 720 else 'AM'}"


def read(item, answers):
    """Our answer as text."""
    kind = item["kind"]

    def number(answer):
        return Fraction(*answer) if isinstance(answer, list) else Fraction(answer)

    def place(k):
        text = item["items"][k]
        return "abcdefghijklmnop"[k] if item.get("letters") else text
    if kind in ("number", "last digit", "no rest", "clock"):
        value = number(answers[0][item["axis"]] if "axis" in item else answers[0])
        if kind == "last digit":
            return str(value)[-1]
        if kind == "no rest":
            return str(value == 0)
        if kind == "clock":
            return clock(int(value))
        unit = item.get("unit", 1)
        return str(value * (Fraction(*unit[1:]) if isinstance(unit, list) else unit))
    if kind == "truth":
        return str(number(answers[0]) == 1)
    if kind in ("relation", "either"):
        gap = number(answers[0])
        holds = {"lt": gap < 0, "le": gap <= 0, "gt": gap > 0, "ge": gap >= 0, "eq": gap == 0, "ne": gap != 0}
        if kind == "relation":
            return str(holds[item["relation"]])
        return MANY if gap == 0 else item["items"][0 if holds[item["relation"]] else 1]
    if kind == "choice":
        return item["items"][int(number(answers[0])) - 1]
    if kind == "ratio":
        return str(Fraction(answers[0], answers[1]))
    if kind == "roots":
        return ", ".join(map(str, sorted(map(number, answers[0]))))
    if kind == "digits":
        digits = {name: d for answer in answers for name, d in answer.items()}
        negative = digits.pop("negative", False)
        text = "".join("0123456789abcdef"[digits[f"d{k}"]] for k in reversed(range(len(digits)))).lstrip("0") or "0"
        return "-" + text if negative and text != "0" else text
    if kind == "polynomial":
        return polynomial(list(map(number, answers)), item["name"])
    if kind == "derivative":
        return polynomial([number(a) / math.factorial(k) for k, a in enumerate(answers)], item["name"])
    if kind == "flagged":
        chosen = [k for k, flag in enumerate(answers) if flag == 1]
        return place(chosen[0]) if len(chosen) == 1 else MANY
    ranks = len(answers) - len(item["named"])
    known = dict(zip(item["named"], map(number, answers[ranks:])))
    values = [known.get(k, None) if k in known else Fraction(text) for k, text in enumerate(item["items"])]
    wanted = [{place(k) for k, v in enumerate(values) if v == number(a)} for a in answers[:ranks]]
    return ", ".join(texts.pop() for texts in wanted) if all(len(texts) == 1 for texts in wanted) else MANY


def same(item, ours, published):
    """Equal as text, as numbers or as polynomials in the same variable."""
    if ours == published:
        return True
    try:
        if item["kind"] == "roots":
            return {Fraction(x) for x in ours.split(", ")} == {Fraction(x) for x in published.split(", ")}
        if item["kind"] in ("polynomial", "derivative"):
            rows = [trimmed([evaluate(c) for c in coefficients(expression(t), item["name"])]) for t in (ours, published)]
            return rows[0] == rows[1]
        return item["kind"] == "number" and Fraction(ours) == Fraction(published)
    except (ValueError, KeyError, ZeroDivisionError):
        return False


def judge(item, results, published):
    """The first thing that keeps a question from an answer, else the answer."""
    if "gap" in item:
        return {"status": "not stated", "reason": item["gap"]}
    for word in ("declined", "unverified", "refutation"):
        for result in results:
            if word in result:
                reason = result[word]
                if isinstance(reason, str):
                    reason = re.sub(r'".*/(.+?)"', r"\1", reason)  # where a tool is installed
                return {"status": word.replace("refutation", "refuted"), "reason": reason}
    ours = read(item, [r["answer"] for r in results])
    return {"status": "agrees" if same(item, ours, published) else "differs", "answer": ours}


def second(ours, theirs):
    """How Nietslov's verified answers compare, certificate by certificate."""
    def plain(result):
        if "refutation" in result:
            return None
        answer = result["answer"]
        return sorted(answer, key=json.dumps) if isinstance(answer, list) else answer
    if any("declined" in t for t in theirs):
        return "not exported"
    if "unknown" in theirs:
        return "open"
    if any("answer" not in r and "refutation" not in r for r in ours):
        return "alone"
    return "agrees" if list(map(plain, ours)) == list(map(plain, theirs)) else "differs"


def main(folder):
    questions = {q["id"]: q["question"] for q in lines(folder, "questions.jsonl")}
    published = {a["id"]: a["answer"] for a in lines(folder, "published.jsonl")}
    found = {}
    for source in ("certified", "nietslov"):
        found[source] = collections.defaultdict(list)
        for r in lines(folder, source + ".jsonl"):
            found[source][r["id"]].append(r["result"])
    table, notes, second_opinions = {}, collections.Counter(), collections.Counter()
    with open(os.path.join(folder, "results.jsonl"), "w") as file:
        for item in lines(folder, "stated.jsonl"):
            name, note = item["id"], item.get("note")
            ours = found["certified"][name]
            line = {"id": name, "sha256": hashlib.sha256(questions[name].encode()).hexdigest()[:16]}
            line.update(judge(item, ours, published[name]))
            if item.get("kind") == "roots" and ", " in line.get("answer", ""):
                note = "several roots"
            if note:
                line["note"] = note
                notes[note] += 1
            row, reasons = table.setdefault(name.rsplit("/", 1)[0], (collections.Counter(), collections.Counter()))
            row.update(["asked", line["status"]])
            if line["status"] in ("not stated", "declined", "unverified"):
                reasons[line["reason"]] += 1
            if "parts" in item:
                line["nietslov"] = second(ours, found["nietslov"][name])
                line["parts"] = item["parts"]
                second_opinions[line["nietslov"]] += 1
                row.update({"stated": 1, "certificates": len(ours), "several": len(ours) > 1})
            file.write(json.dumps(line, separators=(",", ":")) + "\n")
    names = ["asked", "stated", "certified", "agrees", "differs", "refuted"]
    print("| Module | " + " | ".join(names) + " | not covered |\n|---|" + "---:|" * len(names) + "---|")
    totals, missing = collections.Counter(), collections.Counter()
    for module, (row, reasons) in table.items():
        row["certified"] = row["agrees"] + row["differs"] + row["refuted"]
        totals.update(row)
        missing.update(reasons)
        why = ", ".join(f"{count} {reason}" for reason, count in reasons.most_common())
        print(f"| {module} | " + " | ".join(str(row[n]) for n in names) + f" | {why} |")
    print("| **All** | " + " | ".join(f"**{totals[n]}**" for n in names) + " | |\n")
    print(totals["certificates"], "certificates,", totals["several"], "questions need more than one")
    for title, counter in (("Not covered", missing), ("Notes", notes), ("Nietslov", second_opinions)):
        print(title + ":", ", ".join(f"{count} {reason}" for reason, count in counter.most_common()))


if __name__ == "__main__":
    main(sys.argv[1])
