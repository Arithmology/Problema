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


def exported_theorems(data):
    """Read the actual theorem declarations, independent of the exporter's exit code."""
    names = {0: ""}
    found = set()
    for line in data.splitlines():
        if b'"str":{' in line:
            obj = json.loads(line)
            name = obj["str"]
            parent = names.get(name["pre"])
            if parent is not None:
                names[obj["in"]] = (parent + "." if parent else "") + name["str"]
        elif b'"thm":{' in line:
            found.add(names.get(json.loads(line)["thm"]["name"]))
    return found


def independent(module, targets, extra=None):
    if not targets:
        raise RuntimeError("no proof targets")
    tools = Path(run(["lean", "--print-prefix"]).decode().strip()) / "bin"
    env = dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean"))
    if extra:
        env["LEAN_PATH"] = str(extra) + os.pathsep + env["LEAN_PATH"]
    data = run([tools / "leanexport", module, "--", *targets], env=env)
    if not set(targets) <= exported_theorems(data):
        raise RuntimeError("incomplete proof export")
    receipt = run([tools / "nanoda_bin", "nanoda.json"], input=data).decode()
    if not re.search(r"Checked [1-9][0-9]* declarations with no errors", receipt):
        raise RuntimeError("missing external kernel confirmation")
    return receipt.strip().splitlines()[-1]


def check(source):
    """Internal use only. The caller constructs all Lean text from the closed grammar."""
    targets = []
    for case in re.split(r"(?m)^namespace Case", source)[1:]:
        index = case.splitlines()[0]
        for name in re.findall(r"(?m)^theorem (\w+) ", case):
            targets.append(f"Case{index}.{name}")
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
