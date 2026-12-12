#!/usr/bin/env python3
"""Construct a deterministic self-contained proof archive for one score and clock."""

import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from importlib.util import spec_from_file_location, module_from_spec
from zipfile import ZipFile, ZIP_DEFLATED, ZipInfo

from score_numbers import read_numbers

ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN = re.compile(rb"^(axiom|opaque|unsafe axiom)\b|\b(sorry|admit|sorryAx|native_decide)\b", re.M)
PRIVATE = re.compile(rb"/(?:Users/|home/|private/|tmp/|mnt/data)|chatgpt|openai|codex|conversation|"
                     rb"credential|password|secret[ _=-]|access[_ -]?token|api[_ -]?key|authenticat|"
                     rb"assistant|@gmail|user[_ -]?name", re.I)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def regenerate():
    spec = spec_from_file_location("time_port", ROOT / "teams/G/time_port.py")
    port = module_from_spec(spec)
    spec.loader.exec_module(port)
    with TemporaryDirectory() as folder:
        port.OUT = Path(folder) / "gtime"
        port.generate()
        return {"src/gtime/" + p.name: p.read_bytes() for p in port.OUT.glob("*.lean")}


def inventory(n):
    table, symbol, stop = (("variants/Mirror.lean", "tab125", "1LZ") if n == 125 else
                            ("Raw295.lean", "table", "1RZ"))
    roots = [f"proof{n}", f"review/orbit{n}"]
    if n == 125:
        roots.append("proof295")
    roots.append("teams/G")
    targets = [f"score.Clock{n}"]
    namespace = f"Check295.Scale{n}"
    timer = namespace if n == 125 else "Check295.Exact"
    claims = ["Bell295.ScanScore.exact_value", f"{namespace}.exact_ones{n}",
              f"{timer}.first_halt_clock", f"{namespace}.timed_digits"]
    files = {}
    generated = regenerate()

    def collect(module):
        if module == "Std":
            return
        if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", module):
            raise ValueError(module)
        relative = module.replace(".", "/") + ".lean"
        destination = "src/" + relative
        if destination in files:
            return
        paths = [ROOT / root / relative for root in roots]
        source = next((p for p in paths if p.is_file()), None)
        if destination in generated:
            data = generated[destination]
        elif source is not None:
            data = source.read_bytes()
        else:
            raise FileNotFoundError(relative)
        if FORBIDDEN.search(data):
            raise ValueError(f"Unexpected proof placeholder in {relative}")
        files[destination] = data
        for imp in re.findall(rb"^import[ \t]+([\w.]+)", data, re.M):
            collect(imp.decode())

    for module in targets:
        collect(module)
    for name in ("LICENSE", "NOTICE"):
        files[name] = (ROOT / "proof295" / name).read_bytes()
    files["sources/515.txt"] = (ROOT / "sources/515.txt").read_bytes()
    files["verify.py"] = (ROOT / "review/score_verify.py").read_bytes()
    files["time_port.py"] = (ROOT / "teams/G/time_port.py").read_bytes()
    files["score_numbers.py"] = (ROOT / "review/score_numbers.py").read_bytes()
    files["lean-toolchain"] = b"leanprover/lean4:v4.19.0\n"
    numbers = read_numbers(files.__getitem__, n)
    files["numbers.json"] = (json.dumps(numbers, indent=2) + "\n").encode()
    scales = json.loads((ROOT / f"proof{n}/score/scales.json").read_text())
    if any(numbers[key] != value for key, value in scales.items()):
        raise ValueError("Published scales differ")
    identifier = files["sources/515.txt"].decode().splitlines()[n-1].replace("---", stop)
    notes = (ROOT / "review/score_clock.md").read_text()
    notes = notes.replace("@line@", str(n)).replace("@table@", identifier).replace("@stop@", stop)
    notes = notes.replace("@timer@", timer).replace("@table_file@", table)
    notes = notes.replace("@steps@", f"{numbers['startup_steps']:,}")
    notes = notes.replace("@prefix@", f"{numbers['leading_score_bits']:,}")
    notes = notes.replace("@seed@", "seed125" if n == 125 else "seed")
    notes = notes.replace("@clock_file@", "score/Clock125.lean" if n == 125 else "gtime/Exact.lean")
    notes = notes.replace("@offset@", "11" if n == 125 else "10")
    notes = notes.replace("@level_file@", "score/Data125.lean" if n == 125 else "gscore/Prefix.lean")
    notes = notes.replace("@high_file@", "score/Leading125.lean" if n == 125 else "gscore/Leading.lean")
    notes = notes.replace("@low_file@", "score/LowProof125.lean" if n == 125 else "gscore/LowScore.lean")
    if re.search(r"@\w+@", notes):
        raise ValueError("Incomplete proof notes")
    for target in re.findall(r"\]\(([^)]+)\)", notes):
        if target not in files:
            raise ValueError("Missing notes target " + target)
    files["README.md"] = notes.encode()
    for path, content in generated.items():
        if files.pop(path) != content or PRIVATE.search(content):
            raise ValueError("Generated source mismatch")
    meta = dict(line=n, id=identifier, stop=stop, table_source=table, table_name=symbol,
                targets=targets, claims=claims,
                generated={k: sha(v) for k, v in sorted(generated.items())},
                files={k: sha(v) for k, v in sorted(files.items())})
    files["manifest.json"] = (json.dumps(meta, indent=2) + "\n").encode()
    for name, data in files.items():
        if PRIVATE.search(data):
            raise ValueError(f"Check for unintended references in {name}")
    return files


def package(n, folder):
    files = inventory(n)
    stem = f"BB6-{n}-score-clock"
    folder.mkdir(parents=True, exist_ok=True)
    archive = folder / (stem + ".zip")
    with ZipFile(archive, "w", ZIP_DEFLATED, compresslevel=8) as z:
        for path, data in sorted(files.items()):
            entry = ZipInfo(stem + "/" + path, (2026, 12, 12, 0, 0, 0))
            entry.compress_type = ZIP_DEFLATED
            z.writestr(entry, data)
    with ZipFile(archive) as z:
        if len(z.infolist()) != len(files) or z.testzip() is not None:
            raise ValueError("Invalid archive")
        if any(z.read(stem + "/" + path) != data for path, data in files.items()):
            raise ValueError("Round trip mismatch")
    digest = sha(archive.read_bytes())
    (folder / (stem + ".zip.sha256")).write_text(digest + "  " + archive.name + "\n")
    print(sum(p.startswith("src/") for p in files) + 4, "modules,", archive.stat().st_size, "bytes")
    print(digest, archive.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("line", type=int, choices=(125, 295))
    parser.add_argument("--out", type=Path, default=ROOT / "review/.work/score-clock")
    args = parser.parse_args()
    package(args.line, args.out)
