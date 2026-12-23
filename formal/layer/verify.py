#!/usr/bin/env python3
"""Replay source, audit axiom sets and reject altered public statements."""
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
env = dict(os.environ, LEAN_NUM_THREADS="1")
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = (
    "Layer.Data.spare", "Layer.Data.cut", "Layer.Data.position",
    "Layer.Data.movement", "Layer.labels",
)


def lean(tmp, name, build=False):
    if sys.platform == "darwin" and sp.check_output(
        ["sysctl", "-n", "kern.memorystatus_vm_pressure_level"], text=True
    ).strip() != "1":
        raise SystemExit("Paused at elevated macOS memory pressure.")
    command = ["lean", "-j1", "-s65536", "-DwarningAsError=true"]
    if build:
        command += ["-o", name + ".olean"]
    return sp.run(command + [name + ".lean"], cwd=tmp, env=env, timeout=300,
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT)


def audit(tmp):
    for name in ("Layer", "LayerAudit"):
        shutil.copyfile(ROOT / (name + ".lean"), tmp / (name + ".lean"))
        result = lean(tmp, name, True)
        print(result.stdout, end="")
        if result.returncode:
            raise SystemExit(f"{name} failed to elaborate")
    rows = re.findall(r"'Blocks\.([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
    rows += [(n, "") for n in re.findall(
        r"'Blocks\.([^']+)' does not depend on any axioms", result.stdout)]
    if {n for n, _ in rows} != set(expected) or len(rows) != len(expected):
        raise SystemExit("Axiom reports missing or repeated")
    if any(s and not set(s.split(", ")) <= allowed for _, s in rows):
        raise SystemExit("Unexpected axioms")
    print(f"PASS {len(rows)} axiom reports")

    source = (tmp / "LayerAudit.lean").read_text(encoding="utf-8").split("#print")[0]
    changes = [
        ("L.holes.length + L.a", "L.holes.length"),
        ("L.holes.length + L.a", "L.holes.length"),
        ("2*L.a + 1", "2*L.a"),
        ("L.U * (L.holes.length + L.a)", "L.holes.length + L.a"),
        ("u i = i", "u i = i+1"),
    ]
    header, *blocks = source.split("\nexample ")
    if len(blocks) != len(changes):
        raise SystemExit("Unexpected number of target statements")
    bounds = []
    line = 2 + header.count("\n")
    for i, (old, new) in enumerate(changes):
        if blocks[i].count(old) != 1:
            raise SystemExit(f"Control anchor missing or ambiguous: {old}")
        blocks[i] = blocks[i].replace(old, new)
        end = line + blocks[i].count("\n")
        bounds.append((line, end))
        line = end + 1
    altered = "\nexample ".join([header] + blocks)
    (tmp / "Altered.lean").write_text(altered, encoding="utf-8")
    result = lean(tmp, "Altered")
    errors = re.findall(r"^Altered\.lean:(\d+):\d+: error: (?:Application )?[Tt]ype mismatch\b",
                        result.stdout, re.M)
    if "--show-controls" in sys.argv:
        print(result.stdout)
    if (not result.returncode or len(errors) != len(bounds) or
            result.stdout.count(": error:") != len(bounds) or
            any(not any(a <= int(i) <= b for i in errors) for a, b in bounds)):
        print(result.stdout)
        raise SystemExit("A mutation did not trigger a rejection in its own declaration")
    for name, (old, new) in zip(expected, changes):
        print(f"PASS rejected {name} with {old!r} changed to {new!r}")


def main():
    version = sp.check_output(["lean", "--version"], env=env, text=True).strip()
    if "version 4.36.0," not in version:
        raise SystemExit("Lean 4.36.0 is required")
    print(version)
    with tempfile.TemporaryDirectory(prefix="layer-") as dirname:
        tmp = Path(dirname)
        env["LEAN_PATH"] = str(tmp)
        audit(tmp)
        replay = sp.run(["leanchecker", "-v", "--fresh", "LayerAudit"],
                        cwd=tmp, env=env, text=True, timeout=360,
                        stdout=sp.PIPE, stderr=sp.STDOUT)
        print(replay.stdout, end="")
        if replay.returncode or "replaying LayerAudit with --fresh" not in replay.stdout:
            raise SystemExit("Fresh replay failed")
        print("PASS fresh kernel replay for LayerAudit and imports")


if __name__ == "__main__":
    main()
