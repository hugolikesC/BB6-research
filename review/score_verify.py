#!/usr/bin/env python3
"""Replay a source-only score and clock package in an empty build directory."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
FORBIDDEN = re.compile(rb"^(axiom|opaque|unsafe axiom)\b|\b(sorry|admit|sorryAx|native_decide)\b", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def table_check(manifest):
    rows = (BASE / "sources/515.txt").read_text().splitlines()
    assert len(set(rows)) == len(rows) == 515
    line = manifest["line"]
    assert line in (125, 295)
    stop = "1LZ" if line == 125 else "1RZ"
    assert manifest["stop"] == stop
    text = (BASE / "src" / manifest["table_source"]).read_text()
    start = text.index("def " + manifest["table_name"] + " ")
    table = text[start:text.index("| Z", start)]
    transitions = re.findall(
        r"\| ([A-F]),\s*(true|false)\s*=> some \((true|false),([LR]),([A-FZ])\)", table)
    assert len(transitions) == 12
    rule = {(q, b): str(int(w == "true")) + direction + target
            for q, b, w, direction, target in transitions}
    ident = "_".join(rule[q, "false"] + rule[q, "true"] for q in "ABCDEF")
    assert ident == manifest["id"] == rows[line-1].replace("---", stop)
    print("Literal table matches line", line, ident, flush=True)


def regenerate(fresh):
    path = BASE / "time_port.py"
    spec = importlib.util.spec_from_file_location("time_port", path)
    port = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(port)
    port.SRC = BASE / "src"
    port.OUT = fresh / "gtime"
    port.generate()


def arrange(manifest, fresh):
    for path, digest in manifest["files"].items():
        assert sha((BASE / path).read_bytes()) == digest, "File mismatch: " + path
    table_check(manifest)
    regenerate(fresh)
    generated = manifest["generated"]
    assert set(generated) == {f"src/gtime/{m}.lean" for m in ("Rates", "Turns", "Exit", "Charges")}
    order = {}
    active = set()

    def visit(module):
        if module == "Std" or module in order:
            return
        assert module not in active, "Cyclic import"
        assert re.fullmatch(r"\w+(?:\.\w+)*", module)
        active.add(module)
        rel = Path(*module.split(".")).with_suffix(".lean")
        entry = "src/" + rel.as_posix()
        if entry in generated:
            data = (fresh / rel).read_bytes()
            assert sha(data) == generated[entry], "Generated file mismatch: " + entry
        else:
            assert entry in manifest["files"]
            data = (BASE / entry).read_bytes()
            assert sha(data) == manifest["files"][entry]
            (fresh / rel).parent.mkdir(parents=True, exist_ok=True)
            (fresh / rel).write_bytes(data)
        assert not FORBIDDEN.search(data), module
        for imp in re.findall(rb"^import[ \t]+([\w.]+)", data, re.M):
            visit(imp.decode())
        active.remove(module)
        order[module] = (rel, sha(data))

    for module in manifest["targets"]:
        visit(module)
    sources = {k for k in manifest["files"] if k.startswith("src/")}
    assert sources | set(generated) == {"src/" + p.as_posix() for p, _ in order.values()}
    return order


def verify(manifest, fresh, order):
    binary = os.environ.get("LEAN", "lean")
    version = subprocess.run([binary, "--version"], capture_output=True, text=True,
                             check=True).stdout.strip()
    print(version, flush=True)
    assert "version 4.19.0," in version, "Use Lean 4.19.0"
    (fresh / "lean-toolchain").write_bytes((BASE / "lean-toolchain").read_bytes())
    goals = set()
    for module, (rel, digest) in order.items():
        print(module, digest, flush=True)
        argv = [binary, "-j1", "-s65536", "-o", str(rel.with_suffix(".olean")), str(rel)]
        result = subprocess.run(argv, cwd=fresh, env={**os.environ, "LEAN_PATH": str(fresh)},
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode or "sorryAx" in result.stdout or "declaration uses" in result.stdout:
            print(result.stdout)
            raise RuntimeError("Check failed in " + module)
        for line in result.stdout.splitlines():
            m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
            if m and m[1] in manifest["claims"]:
                deps = set((m[3] or "").split(", ")) - {""}
                assert deps <= ALLOWED, deps
                print(line, flush=True)
                goals.add(m[1])
    assert goals == set(manifest["claims"]), "Missing theorem dependency report"
    print("PASS", len(order), "modules.", ", ".join(sorted(goals)), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true",
                        help="check all input and regenerated source digests without invoking Lean")
    args = parser.parse_args()
    data = json.loads((BASE / "manifest.json").read_text())
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        plan = arrange(data, folder)
        if args.sources_only:
            print("Verified", len(plan), "source files. Lean has not been run.")
        else:
            verify(data, folder, plan)
