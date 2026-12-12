#!/usr/bin/env python3
"""Replay all Team E checks serially, using Python 3.10+ and Lean 4.19.0."""
from pathlib import Path
from argparse import ArgumentParser
import difflib
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CHECKS = [
    ("check.py", "test-output.json"),
    ("check_quantitative.py", "quantitative-output.json"),
    ("check_digits.py", "digits-output.json"),
    ("check_aligned.py", "aligned-output.json"),
    ("check_counter.py", "counter-output.json"),
    ("check_certificates.py", "certificate-output.json"),
    ("check_effective.py", "effective-output.json"),
    ("check_packing.py", "packing-output.json"),
    ("check_asynchronous.py", "asynchronous-output.json"),
    ("check_bands.py", "bands-output.json"),
    ("check_filters.py", "filters-output.json"),
]


def run(command):
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env.pop("PYTHONOPTIMIZE",None)
    proc = subprocess.run(command, cwd=HERE, capture_output=True, text=True, env=env)
    if proc.stderr:
        print(proc.stderr, end="", file=sys.stderr)
    if proc.returncode:
        print(proc.stdout, end="")
        raise SystemExit(f"{command[-1]} failed with status {proc.returncode}")
    return proc.stdout


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--python-only", action="store_true", help="omit the Lean build")
    args = parser.parse_args()
    if sys.version_info < (3,10):
        raise SystemExit("Python 3.10 or newer is required.")
    for script, path in CHECKS:
        actual = run([sys.executable, "-B", script])
        expected = (HERE/path).read_text()
        if actual != expected:
            print("".join(difflib.unified_diff(expected.splitlines(True),
                                               actual.splitlines(True),
                                               fromfile=path,tofile=script)))
            raise SystemExit(f"Unexpected result from {script}")
        print(f"PASS {script} matches {path}", flush=True)
    if not args.python_only:
        actual = run(["sh", str(HERE/"check_lean.sh")])
        report = (HERE/"lean-output.txt").read_text().splitlines()
        # Architecture and release text can differ across installations.
        if ("version 4.19.0" not in actual or "sorryAx" in actual
                or not set(report[1:]) <= set(actual.splitlines())):
            print(actual)
            raise SystemExit("Check version, names and axiom sets against lean-output.txt.")
        print("PASS Lean 4.19.0 and all listed axiom reports", flush=True)


if __name__ == "__main__":
    main()
