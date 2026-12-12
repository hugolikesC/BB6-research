"""Compile requested Lean source DAGs in a new directory without cached local modules."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,re,os,shutil,sys,hashlib
base=Path(__file__).resolve().parents[1]
roots=('proof295','review/twin295','review/orbit295','teams/G')
lean=os.getenv("LEAN") or str(base/"lean-serial")
raw=(base/'proof295/Raw295.lean').read_text()
rule=re.findall(r'\| ([A-F]), (true|false)\s*=> some \((true|false),([LR]),([A-FZ])\)',raw)
assert len(rule)==12
table={(q,r=='true'):str(int(w=='true'))+h+t for q,r,w,h,t in rule}
id='_'.join(''.join(table[q,b] for b in [False,True]) for q in 'ABCDEF')
assert id=='1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA1RZ'
assert (base/'sources/515.txt').read_text().splitlines()[294].replace('---','1RZ')==id
print('Table match', id, flush=True)
subprocess.run([lean,'--version'],check=True)
with TemporaryDirectory() as td:
  seen=set()
  def build(name):
    if name in seen or name=='Std':return
    rel=Path(*name.split('.')).with_suffix('.lean')
    paths=[base/r/rel for r in roots if (base/r/rel).is_file()]
    assert len(paths)==1,(name,paths)
    s=paths[0].read_text()
    for dep in re.findall(r'^import\s+([\w.]+)',s,flags=re.M):
      build(dep)
    # The kernel axiom output below is the final check on dependencies.
    assert not re.search(r'^(axiom|opaque|unsafe axiom)\b|\b(native_decide|sorry|admit)\b',s,flags=re.M),name
    target=Path(td)/rel
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text(s)
    print(name,hashlib.sha256(s.encode()).hexdigest(),flush=True)
    p=subprocess.run([lean,'-s65536','-o',str(rel.with_suffix('.olean')),str(rel)],cwd=td,env={**os.environ,'LEAN_PATH':td},stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.returncode or 'sorryAx' in p.stdout or 'declaration uses' in p.stdout:
      print(p.stdout)
      raise RuntimeError(name)
    for line in p.stdout.splitlines():
      if 'depends on axioms' in line or 'does not depend on any axioms' in line:print(line,flush=True)
    if name=='Claim':assert 'Bell295.two_from_arithmetic' in p.stdout
    if name=='Final':
      assert all("'Bell295."+x+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in p.stdout for x in ('solved295','both_halt'))
    if name=='Large295':assert "'Bell295.solved295_large' depends on axioms: [propext, Classical.choice, Quot.sound]" in p.stdout
    seen.add(name)
  for module in sys.argv[1:] or ['Final','Large295']:build(module)
  print('PASS',len(seen),'modules',flush=True)
