#!/usr/bin/env python3
"""Rebuild the local reductions and our independent integer-tape bridge.

Run in any folder with Python 3.9+ and Lean 4.19.0. No prebuilt local
oleans are read. Generated files and builds stay under teams/A.
When available, the coordinator's lean-serial manages its own shared lock.
"""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import re

here = Path(__file__).resolve().parent
root = here.parents[1]
other = root / 'deciders' / 'ternary'
tools = root/'.tools/lean-4.19.0-darwin_aarch64/bin/lean'
serial = root/'lean-serial'
binary = os.environ.get('LEAN') or os.environ.get('LEAN_BINARY') or (
    str(tools) if tools.is_file() else shutil.which('lean'))
shared = serial.is_file() and os.access(serial, os.X_OK)
lean = str(serial) if shared else binary

def generate():
    # Use 1RZ for the single undefined transition. First build the table
    # independently of the two representations, then prove correspondence.
    rows = (root/'sources/515.txt').read_text().splitlines()
    if len(rows) != 515:
        raise ValueError('unexpected snapshot')
    out = ['import Antihydra', 'namespace RawReview', 'open Antihydra (Q)',
           'inductive Op where | L (bit : Bool) (next : Q) | R (bit : Bool) (next : Q)',
           'abbrev Table := Q → Bool → Op']
    for i in (33,446,468):
        key = rows[i-1]
        print(i,key)
        if len(key.split('_')) != 6 or key.count('---') != 1:
            raise ValueError(key)
        out.append(f'def code{i} : Table')
        for state,row in zip('ABCDEF',key.replace('---','1RZ').split('_')):
            if not re.fullmatch(r'(?:[01][LR][A-FZ]){2}',row):
                raise ValueError(row)
            for index,read in enumerate(('false','true')):
                w,side,q = row[index*3:index*3+3]
                bit = ('false','true')[int(w)]
                out.append(f'  | .{state}, {read} => .{side} {bit} .{q}')
        out.append('  | .Z, bit => .R bit .Z')
    return '\n'.join(out + ['end RawReview',''])

def compile_all(tmp):
    env = dict(os.environ, LEAN_PATH=str(tmp))
    if shared and binary and Path(binary).resolve() != serial.resolve():
        env['LEAN_BINARY'] = str(Path(shutil.which(binary) or binary).resolve())
    workers = [] if shared else ['-j','1']
    version = subprocess.check_output([lean, '--version'], text=True, env=env)
    print(version.strip())
    if 'version 4.19.0,' not in version:
        raise RuntimeError('Use Lean 4.19.0')
    modules = [other/(s+'.lean') for s in ('Machine','Sweeps','Pair','Line446','Line468',
                                            'Vertical','Quadrant','Narrow','Invariant')]
    modules += [root/'dynamics/Antihydra.lean']
    (tmp/'Snapshot.lean').write_text(generate())
    modules += [tmp/'Snapshot.lean',here/'Raw.lean',here/'Samples.lean',here/'Gaps.lean',here/'Checkpoints.lean']
    for path in modules:
        dest = tmp/path.name
        if path != dest:
            shutil.copyfile(path,dest)
        print(hashlib.sha256(dest.read_bytes()).hexdigest(),path.name,flush=True)
        proc = subprocess.run([lean,*workers,'-o',dest.stem+'.olean',dest.name],
                cwd=tmp, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.stdout:
            print(proc.stdout,end='')
        if proc.returncode or 'sorry' in proc.stdout:
            raise SystemExit('Build failed for '+path.name)
        for line in proc.stdout.splitlines():
            if 'depends on axioms:' in line:
                names = line.split('depends on axioms:')[1].strip().strip('[]').split(', ')
                if set(names)-{'propext','Quot.sound','Classical.choice'}:
                    raise SystemExit('Unexpected axiom in '+line)
    print('Clean build passed')

if __name__ == '__main__':
    if not lean:
        raise SystemExit('Set LEAN to an absolute path for Lean 4.19.0')
    with tempfile.TemporaryDirectory(dir=here,prefix='.lean-') as tmp:
        compile_all(Path(tmp))
