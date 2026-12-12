#!/usr/bin/env python3
"""Clean Lean 4.19.0 replay of the absolute-tape and gap theorems.

Build only the named sources and Lean's standard library. Run with Python
3.9+ and a Lean executable on PATH, or set LEAN. No network is required.
"""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TERNARY = ROOT / 'deciders' / 'ternary'
MODULES = [
    TERNARY / (name + '.lean') for name in (
        'Machine', 'Sweeps', 'Pair', 'Line446', 'Line468',
        'Vertical', 'Quadrant', 'Narrow', 'Invariant',
    )
] + [ROOT / 'dynamics' / 'Antihydra.lean'] + [
    HERE / (name + '.lean') for name in (
        'Snapshot', 'Raw', 'Samples', 'Gaps', 'Checkpoints', 'Literal',
    )
]
REQUIRED = {
    'Ternary.Line446.line446', 'Ternary.Line468.line468',
    'Ternary.Vertical.vertical_halts', 'Ternary.Grid.dependent',
    'Ternary.no_semilinear_invariant', 'Ternary.no_local_certificate',
    'Antihydra.sign_counterexample', 'Antihydra.first_failure',
    'Antihydra.nonhalt_iff', 'Antihydra.halt_iff', 'Antihydra.paired_runs',
    'RawReview.Printed.matches33', 'RawReview.Printed.matches446',
    'RawReview.Printed.matches468', 'RawReview.start33', 'RawReview.exact33',
    'RawReview.start446', 'RawReview.start468', 'RawReview.stop446',
    'RawReview.stop468', 'RawReview.sampled446', 'RawReview.sampled468',
    'RawReview.Printed.trace', 'RawReview.Printed.line33', 'RawReview.Printed.first33',
    'RawReview.Printed.line446', 'RawReview.Printed.line468',
    'RawReview.Printed.outside446', 'RawReview.Printed.outside468',
    'RawReview.Printed.noInvariant446', 'RawReview.Printed.noInvariant468',
    'GapReview.no_thin', 'GapReview.gaps', 'GapReview.miss446', 'GapReview.miss468',
}
STANDARD = {'propext', 'Quot.sound', 'Classical.choice'}
AXIOMS = re.compile(
    r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
)


def lean_command(env):
    """Use a shared single-worker wrapper if the repository provides it."""
    wrapper = ROOT / 'lean-serial'
    shared = wrapper.is_file() and os.access(wrapper, os.X_OK)
    requested = env.get('LEAN') or env.get('LEAN_BINARY')
    if requested:
        found = shutil.which(requested)
        if not found:
            raise SystemExit('The requested Lean executable was not found.')
        # Keep the basename for toolchain managers using a symlink to lean.
        found = os.path.abspath(found)
        if shared:
            if Path(found).resolve() != wrapper.resolve():
                env['LEAN_BINARY'] = found
            elif env.get('LEAN_BINARY') and Path(env['LEAN_BINARY']).resolve() == wrapper.resolve():
                env.pop('LEAN_BINARY')
    else:
        found = shutil.which('lean')
    if shared:
        return [str(wrapper)]
    if not found:
        raise SystemExit('Install Lean 4.19.0 on PATH or set LEAN to its executable.')
    return [os.path.abspath(found)] + ([] if Path(found).name == 'lean-serial' else ['-j1'])


def audit(output, checked):
    if re.search(r'\bsorry(?:Ax)?\b', output):
        raise SystemExit('A proof placeholder was reported.')
    for name, deps in AXIOMS.findall(output):
        used = {a.strip() for a in deps.split(',') if a.strip()}
        if used - STANDARD:
            raise SystemExit('Unexpected axiom in ' + name + ': ' + ', '.join(sorted(used - STANDARD)))
        checked.add(name)


def compile_all(tmp):
    env = dict(os.environ, LEAN_PATH=str(tmp))
    command = lean_command(env)
    version = subprocess.check_output(command + ['--version'], text=True, env=env, cwd=tmp)
    print(version.strip(), flush=True)
    if 'version 4.19.0,' not in version:
        raise SystemExit('Use Lean 4.19.0.')
    checked = set()
    for path in MODULES:
        dest = tmp / path.name
        shutil.copyfile(path, dest)
        print(hashlib.sha256(dest.read_bytes()).hexdigest(), path.name, flush=True)
        proc = subprocess.run(
            command + ['-o', dest.stem + '.olean', dest.name],
            cwd=tmp, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if proc.stdout:
            print(proc.stdout, end='', flush=True)
        if proc.returncode:
            raise SystemExit('Build failed for ' + path.name)
        audit(proc.stdout, checked)
    missing = sorted(REQUIRED - checked)
    if missing:
        raise SystemExit('Missing Lean declarations in dependency report: ' + ', '.join(missing))
    print('Checked', len(REQUIRED), 'required axiom reports.')
    print('Clean build passed')


def main():
    missing = [str(p.relative_to(ROOT)) for p in MODULES if not p.is_file()]
    if missing:
        raise SystemExit('Missing source files in the repository: ' + ', '.join(missing))
    # No persistent build products. Keep a pre-existing scratch directory intact.
    work = HERE / '.scratch'
    existed = work.exists()
    work.mkdir(exist_ok=True)
    try:
        with tempfile.TemporaryDirectory(dir=work, prefix='lean-') as tmp:
            compile_all(Path(tmp))
    finally:
        if not existed:
            try:
                work.rmdir()
            except OSError:
                pass


if __name__ == '__main__':
    main()
