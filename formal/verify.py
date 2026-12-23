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
    "exactLength", "quotient", "liftAnchor", "oneAnchor", "sameHole",
    "Data.valueBounds", "Data.oversized", "Data.charge", "Data.count",
    "Data.proportional", "Data.ratio", "onePrime", "onePosition", "missedBound",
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
    for name in ("Projection", "Lift", "Gap", "Audit"):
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

    source = (tmp / "Audit.lean").read_text(encoding="utf-8").split("#print")[0]
    changes = [
        ("= ↑(K/d : Nat)", "= ↑(K/d : Nat) + 1"),
        ("Regular (N / d) (K / d)", "Regular (N / d) (K / d + 1)"),
        ("d*h + N % d", "d*h + N % d + 1"),
        ("a = b", "a = b + 1"),
        ("m = n", "m = n + 1"),
        ("F.k < F.J *", "2 * F.k < F.J *"),
        ("¬Bounded", "Bounded"),
        ("F.Charge j q", "F.Charge (j+1) q"),
        ("js.length ≤", "js.length + 1 ≤"),
        ("F.T ≤ 40 *", "F.T ≤ 39 *"),
        ("≤ 360 *", "≤ 359 *"),
        ("p = q", "p = q + 1"),
        ("x = X", "x = X + 1"),
        ("2 * ps.length", "3 * ps.length"),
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
    with tempfile.TemporaryDirectory(prefix="projection-") as dirname:
        tmp = Path(dirname)
        env["LEAN_PATH"] = str(tmp)
        audit(tmp)
        replay = sp.run(["leanchecker", "-v", "--fresh", "Audit"],
                        cwd=tmp, env=env, text=True, timeout=360,
                        stdout=sp.PIPE, stderr=sp.STDOUT)
        print(replay.stdout, end="")
        if replay.returncode or "replaying Audit with --fresh" not in replay.stdout:
            raise SystemExit("Fresh replay failed")
        print("PASS fresh kernel replay for Audit and imports")


if __name__ == "__main__":
    main()
