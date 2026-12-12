#!/usr/bin/env python3
"""Reproduce derived Lean modules in temporary storage without changing the tree.

For the six optional upstream-derived modules see RAW.md.
"""
import contextlib
import io
import os
from pathlib import Path
import runpy
import shutil
import sys
import tempfile
from start import generate
from variants.startups import generate as generate_alt

BASE = Path(__file__).resolve().parent

def compare(name, text):
    source = (BASE / name).read_text()
    if source != text:
        for i, (s,t) in enumerate(zip(source.splitlines(),text.splitlines()),1):
            if s != t:
                print(name, 'first difference at line', i, repr(s[:90]), repr(t[:90]))
                return False
        print(name, 'different lengths', len(source), len(text))
        return False
    print('Reproduced', name)
    return True

def check(with_upstream):
    ok = compare('Startup295.lean', generate())
    for state,index,ticks in [('C',125,52581),('D',135,60454)]:
        ok &= compare(f'variants/Starts{index}.lean', generate_alt(state,index,ticks))
    if not with_upstream:
        return ok
    if 'CRYPTIDS_PARTS' in os.environ:
        os.environ['CRYPTIDS_PARTS']=str(Path(os.environ['CRYPTIDS_PARTS']).resolve())
    old=Path.cwd()
    with tempfile.TemporaryDirectory() as td:
        try:
            os.chdir(td)
            for directory in ('reader','variants'):
                Path(directory).mkdir()
            for name in ('Raw295','Front295','Rows295','reader/Queue295'):
                shutil.copyfile(BASE/(name+'.lean'),name+'.lean')
            with contextlib.redirect_stdout(io.StringIO()):
                runpy.run_path(str(BASE/'port.py'))
                runpy.run_path(str(BASE/'variants'/'phase135'/'port_extra.py'))
            for name in ('Atoms295','Hub295','Streams295','Bounce295','Last295','variants/Extras135'):
                file = name + '.lean'
                ok &= compare(file,Path(file).read_text())
        finally:
            os.chdir(old)
    return ok

if __name__ == '__main__':
    if sys.argv[1:] not in ([],['--with-upstream']):
        sys.exit('Usage: python3 -B check_generated.py [--with-upstream]')
    if not check(bool(sys.argv[1:])):
        sys.exit('Reproduction failed')
