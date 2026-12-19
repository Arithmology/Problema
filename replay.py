"""Type-check trusted translations, then export their proofs to an independent kernel."""

import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def run(cmd, **kwargs):
    try:
        process = subprocess.run(
            cmd, cwd=ROOT, timeout=90, stderr=subprocess.PIPE, stdout=subprocess.PIPE, **kwargs
        )
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f"{cmd[0]} timed out") from exc
    # leanexport may return success after printing a panic to stderr.
    if process.returncode or process.stderr:
        detail = process.stderr or process.stdout
        raise RuntimeError(detail[:4000].decode(errors="replace") or f"{cmd[0]} failed")
    return process.stdout


def export_index(data):
    """Read theorem and axiom names from the proof export, including empty sets."""
    names = {0: ""}
    found = {"thm": set(), "axiom": set()}
    for line in data.splitlines():
        if b'"str":{' in line:
            obj = json.loads(line)
            name = obj["str"]
            parent = names.get(name["pre"])
            if parent is not None:
                names[obj["in"]] = (parent + "." if parent else "") + name["str"]
        elif b'"thm":{' in line or b'"axiom":{' in line:
            obj = json.loads(line)
            kind = "thm" if "thm" in obj else "axiom"
            found[kind].add(names.get(obj[kind]["name"]))
    return found


# Run separately from elaboration, against the same compiled module that Nanoda sees.
# Use the API behind #print axioms so the result does not depend on diagnostic wording.
COLLECT = """
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import {module}
open Lean in
run_cmd do
  let mut entries := #[]
  for name in [{targets}] do
    let used ← collectAxioms name
    entries := entries.push (name.toString, toJson (used.map Name.toString))
  let lean := Json.mkObj [("version", toJson versionString), ("githash", toJson githash)]
  IO.println (Json.mkObj [("lean", lean), ("axioms", Json.mkObj entries.toList)]).compress
"""


def independent(module, targets, extra=None):
    """Collect per-theorem dependencies and check exports grouped by identical assumptions."""
    if not targets or len(set(targets)) != len(targets):
        raise RuntimeError("empty or duplicate proof targets")
    if not all(re.fullmatch(r"[A-Za-z_]\w*(?:\.\w+)*", n) for n in [module, *targets]):
        raise RuntimeError("invalid proof name")
    tools = Path(run(["lean", "--print-prefix"]).decode().strip()) / "bin"
    env = dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean"))
    if extra:
        env["LEAN_PATH"] = str(extra) + os.pathsep + env["LEAN_PATH"]
    query = COLLECT.format(module=module, targets=", ".join("`" + n for n in targets))
    report = json.loads(run([tools / "lean", "--stdin"], env=env, input=query.encode()))
    if set(report["axioms"]) != set(targets):
        raise RuntimeError("incomplete axiom report")
    groups = {}
    for name, used in report["axioms"].items():
        used.sort()
        groups.setdefault(tuple(used), []).append(name)

    for axioms, names in groups.items():
        data = run([tools / "leanexport", module, "--", *names], env=env)
        if not data or json.loads(data.partition(b"\n")[0])["meta"]["lean"] != report["lean"]:
            raise RuntimeError("Lean and proof exporter disagree on the toolchain")
        index = export_index(data)
        if not set(names) <= index["thm"]:
            raise RuntimeError("incomplete proof export")
        if index["axiom"] != set(axioms):
            raise RuntimeError("Lean and exported proof disagree on axioms")
        receipt = run([tools / "nanoda_bin", "nanoda.json"], input=data).decode()
        if not re.search(r"Checked [1-9][0-9]* declarations with no errors", receipt):
            raise RuntimeError("missing external kernel confirmation")
    return report


def check(source, targets):
    """Internal use only. The caller constructs all Lean text from the closed grammar."""
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Submission.lean"
        path.write_text(source, encoding="utf8")
        run(
            [
                "lake",
                "env",
                "lean",
                "-DwarningAsError=true",
                "-R",
                tmp,
                "-o",
                path.with_suffix(".olean"),
                path,
            ]
        )
        return independent("Submission", targets, tmp)
