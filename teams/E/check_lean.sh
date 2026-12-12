#!/bin/sh
# Run from anywhere. Build a private copy of the shared dependency inside E.
set -eu
cd "$(dirname "$0")"
python3 -B - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess

here = Path.cwd()
root = here.parents[1]
env = os.environ.copy()
local = root / '.tools/lean-4.19.0-darwin_aarch64/bin/lean'
lean = env.get('LEAN_BINARY') or (str(local) if local.is_file() else shutil.which('lean'))
if not lean:
    raise SystemExit('Set LEAN_BINARY to a Lean 4.19 executable.')
env['LEAN_BINARY'] = str(Path(shutil.which(lean) or lean).absolute())
wrapper = root / 'lean-serial'
driver = [str(wrapper)] if wrapper.is_file() and os.access(wrapper, os.X_OK) else [env['LEAN_BINARY'], '-j1']
with TemporaryDirectory(prefix='.lean-build.', dir=here) as workspace:
    for src in [root / 'dynamics/Antihydra.lean', here / 'Seed8.lean', here / 'Aligned8.lean']:
        shutil.copyfile(src, Path(workspace) / src.name)
    env['LEAN_PATH'] = workspace
    for args in [['--version'], ['-o','Antihydra.olean','Antihydra.lean'],
                 ['-o','Seed8.olean','Seed8.lean'], ['Aligned8.lean']]:
        subprocess.run(driver + args, cwd=workspace, env=env, check=True)
PY
