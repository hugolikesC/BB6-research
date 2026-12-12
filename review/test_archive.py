#!/usr/bin/env python3
"""Rebuild from an extracted archive and re-evaluate its arithmetic verifiers."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,os,subprocess,sys,json
from zipfile import ZipFile
base=Path(__file__).resolve().parents[1]
n=int(sys.argv[1]);assert n in (125,295)
name=f'BB6-{n}-proof'
zfile=base/'certificates'/(name+'.zip')
digest=hashlib.sha256(zfile.read_bytes()).hexdigest()
assert digest==(zfile.parent/(zfile.name+'.sha256')).read_text().split()[0]
print('SHA256',digest,flush=True)
with TemporaryDirectory() as folder:
  top=Path(folder)/name
  with ZipFile(zfile,'r') as z:
    assert all(t.startswith(name+'/') and '..' not in t.split('/') for t in z.namelist())
    z.extractall(folder)
  verify=top/'verify.py'
  assert verify.read_bytes()==(base/'review/portable.py').read_bytes()
  fresh={**os.environ,'LEAN':str(base/'lean-serial'),'PYTHONNOUSERSITE':'1'}
  for k in ('PYTHONPATH','PYTHONOPTIMIZE','LEAN_PATH'):fresh.pop(k,None)
  def call(script,*args):
    s=subprocess.run([sys.executable,'-B',script,*args],cwd=top,env=fresh,text=True,capture_output=True)
    if s.returncode:print(s.stderr,s.stdout,flush=True)
    s.check_returncode()
    return s.stdout
  if n==295:
    first=call('teams/G/verify.py')
    second=json.loads(call('review/orbit295/independent295.py'))
    assert second==json.loads((top/'review/orbit295/audit.json').read_text())
    def lookup(text):return int(next(l for l in first.splitlines() if l.startswith(text)).split()[-1])
    assert lookup('Reader halt level')==second['level']
    assert lookup('Zero-based output')==second['output']
    assert lookup('Exponent')==second['relative_exponent']+1536
    print('Two external integer calculations agree on the gate.',flush=True)
  else:
    out=call('review/family/replay.py','125')
    assert json.loads(out)==json.loads((top/'review/family/125.json').read_text())
    print('External integer calculation agrees with receipt.',flush=True)
  subprocess.run([sys.executable,'-B','verify.py'],cwd=top,env=fresh,check=True)
  assert hashlib.sha256(zfile.read_bytes()).hexdigest()==digest
