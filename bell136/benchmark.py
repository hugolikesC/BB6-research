"""Verify the same full tape with a second independent literal C++ interpreter."""
from pathlib import Path
import subprocess,sys
base=Path(__file__).resolve().parents[1]
if not __debug__:raise SystemExit('Enable assertions.')
exe=base/'.tools/fast136'
goal=sys.argv[1] if len(sys.argv)>1 else '20000'
for line in ('136','472','481'):
    run=subprocess.run([exe,line,goal,'tape'],capture_output=True,check=True)
    raw=subprocess.run([base/'.tools/literal136',base/'sources/515.txt',line],input=run.stdout,capture_output=True,check=True)
    a=float(run.stderr.split()[-1]); b=float(raw.stdout.split(b'=')[-1])
    print(raw.stdout.decode().strip(),'fast_seconds=',a,'ratio=',round(b/a,1),flush=True)
