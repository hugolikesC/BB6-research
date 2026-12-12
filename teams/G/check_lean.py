"""Rebuild a line 295 proof from its imports in a private scratch tree.

Use --plan to see which sources are required. By default, no .olean
files in the source directories are used or modified. Each full check
rebuilds its dependency graph serially using Lean 4.19.0 and Std.
The optional --timed-only flag relies on an existing non-clock build.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent.parent
CACHED = (HERE, PROJECT / 'proof295', PROJECT / 'review' / 'orbit295')
ROOTS = CACHED + (HERE / 'scratch' / 'generated',)
OUT = HERE / 'scratch' / 'kernel'
TARGETS = {
    'writer': ('writer.Certificate', 'writer.ChunkEq'),
    'halt': ('Solved295',),
    'gate': ('gscore.Gate',),
    'digits': ('gscore.Digits',),
    'score': ('gscore.FullScore',),
    'rows': ('gtime.Time', 'gtime.Examples'),
    'clock': ('gtime.Exact', 'gtime.Examples'),
    'estimate': ('gtime.Telescope',),
    'parity': ('gtime.Parity',),
    'top': ('gtime.Place',),
    'division': ('gtime.Division', 'gtime.LastResidue'),
    'forms': ('gtime.Forms', 'gtime.Defects'),
    'climb': ('gtime.Climb',),
    'suffix': ('gtime.LastPairs',),
    'ratio': ('gtime.Ratio',),
    'profile': ('gtime.Profile', 'gtime.Parity', 'gtime.Examples'),
    'all': ('Solved295', 'gscore.Final', 'gscore.FullScore', 'gtime.Examples',
            'gtime.Parity', 'gtime.Profile', 'gtime.Ratio', 'gtime.Climb', 'gtime.LastPairs',
            'gtime.Division', 'gtime.LastResidue', 'gtime.Forms', 'gtime.Defects'),
}


def order(target):
    """The distributed sources use one simple, unqualified import per line."""
    if target in ('forms', 'rows', 'clock', 'estimate', 'parity', 'top', 'profile', 'ratio', 'all'):
        import time_port
        time_port.generate()
    if target in ('estimate', 'top', 'profile', 'ratio', 'all'):
        import time_bounds
        time_bounds.generate()
    seen, active = set(), set()

    def visit(name):
        if name in seen or name == 'Std':
            return
        if name in active:
            raise ValueError(f'cycle including {name}')
        active.add(name)
        file = Path(*name.split('.')).with_suffix('.lean')
        roots = [root for root in ROOTS if (root / file).is_file()]
        if len(roots) != 1:
            raise FileNotFoundError(f'expected one source for {name}, found {len(roots)}')
        root = roots[0]
        for line in (root / file).read_text(encoding='utf-8').splitlines():
            if re.match(r'^\s*import\s+', line):
                imp = re.fullmatch(r'\s*import\s+([A-Za-z_]\w*(?:\.\w+)*)\s*(?:--.*)?', line)
                if not imp:
                    raise ValueError(f'unrecognized import in {file}: {line}')
                yield from visit(imp[1])
        active.remove(name)
        seen.add(name)
        yield root, file

    for item in TARGETS[target]:
        yield from visit(item)


def executable():
    path = os.environ.get('LEAN')
    wrapper = PROJECT / 'lean-serial'
    if not path and os.access(wrapper, os.X_OK):
        path = str(wrapper)
    binary = shutil.which(path or 'lean')
    if not binary:
        raise SystemExit('Install Lean 4.19.0 or set LEAN to the executable.')
    return [os.path.abspath(binary)] + ([] if Path(binary).name == 'lean-serial' else ['-j1'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target', choices=TARGETS)
    parser.add_argument('--plan', action='store_true', help='list required sources only')
    parser.add_argument('--timed-only', action='store_true',
                        help='only rebuild gtime using an existing proof and gate build')
    args = parser.parse_args()
    modules = list(order(args.target))
    if args.timed_only:
        modules = [(root,file) for root,file in modules if file.parts[0] == 'gtime']
        if not modules:
            parser.error('--timed-only needs a target containing gtime')
    if args.plan:
        for root, file in modules:
            print((root / file).relative_to(PROJECT))
        return
    command = executable()
    out = HERE/'scratch'/'timed' if args.timed_only else OUT
    roots = (out,*CACHED) if args.timed_only else (out,)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,roots)))
    for i, (root, file) in enumerate(modules, start=1):
        obj = out / file.with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        print(f'[{i}/{len(modules)}] {(root / file).relative_to(PROJECT)}', flush=True)
        result = subprocess.run(command + ['-s65536', '-o', str(obj), str(file)],
                                cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        print(result.stdout, end='', flush=True)
        if result.returncode or 'sorryAx' in result.stdout or 'declaration uses' in result.stdout:
            raise SystemExit(f'proof check failed in {file}')


if __name__ == '__main__':
    main()
