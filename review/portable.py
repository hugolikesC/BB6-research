#!/usr/bin/env python3
"""Independent fresh-file driver. Use Python 3.9 or later with Lean 4.19.0."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,os,re,subprocess,sys

base=Path(__file__).resolve().parent
if not __debug__: raise SystemExit('Python assertions must be enabled')
manifest=json.loads((base/'manifest.json').read_text())
def sha(data):
    return hashlib.sha256(data).hexdigest()

# The inventory includes the source snapshot, the model, and every local import.
for name,digest in manifest['files'].items():
    assert sha((base/name).read_bytes())==digest, 'File mismatch: '+name
rows=(base/'sources/515.txt').read_text().splitlines()
assert len(set(rows))==len(rows)==515
raw=(base/'src'/manifest['table_source']).read_text()
start=raw.index('def '+manifest['table_name']+' ')
raw=raw[start:raw.index('| Z',start)]
rules=re.findall(r'\| ([A-F]),\s*(true|false)\s*=> some \((true|false),([LR]),([A-FZ])\)',raw)
assert len(rules)==12
table={(q,r=='true'):str(int(w=='true'))+h+t for q,r,w,h,t in rules}
machine='_'.join(''.join(table[q,b] for b in (False,True)) for q in 'ABCDEF')
assert machine==manifest['id']==rows[manifest['line']-1].replace('---',manifest['stop'])
print('Line',manifest['line'],'matches literal table',machine,flush=True)
binary=os.environ.get('LEAN','lean')
p=subprocess.run([binary,'--version'],capture_output=True,text=True,check=True)
print(p.stdout.strip(),flush=True)
assert 'version 4.19.0,' in p.stdout,'Use Lean 4.19.0'
checked=set()
goals=set()
with TemporaryDirectory() as name:
    fresh=Path(name)
    (fresh/'lean-toolchain').write_text((base/'lean-toolchain').read_text())
    def build(mod):
        if mod=='Std' or mod in checked:return
        rel=Path(*mod.split('.')).with_suffix('.lean')
        f=base/'src'/rel
        assert str(f.relative_to(base).as_posix()) in manifest['files']
        text=f.read_text()
        for imp in re.findall(r'^import[ \t]+([\w.]+)',text,re.M):build(imp)
        assert not re.search(r'^(axiom|opaque|unsafe axiom)\b|\b(sorry|admit|sorryAx|native_decide)\b',text,re.M),mod
        target=fresh/rel
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(f.read_bytes())
        print(mod,sha(target.read_bytes()),flush=True)
        args=[binary,'-j1','-s65536','-o',str(rel.with_suffix('.olean')),str(rel)]
        proc=subprocess.run(args,cwd=fresh,env={**os.environ,'LEAN_PATH':str(fresh)},stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if proc.returncode or 'sorryAx' in proc.stdout or 'declaration uses' in proc.stdout:
            print(proc.stdout)
            raise RuntimeError('Check failed in '+mod)
        for line in proc.stdout.splitlines():
            if 'depends on axioms' in line or 'does not depend on any axioms' in line:
                print(line,flush=True)
                result=re.match(r"'([^']+)' (depends on axioms: \[(.*)\]|does not depend on any axioms)",line)
                if result and result[1] in manifest['claims']:
                    deps=set((result[3] or '').split(', '))-{''}
                    assert deps<={'propext','Classical.choice','Quot.sound'},deps
                    goals.add(result[1])
        checked.add(mod)
    for mod in manifest['targets']:build(mod)
    assert set(manifest['claims'])==goals,(goals,manifest['claims'])
    assert sum(x.startswith('src/') for x in manifest['files'])==len(checked)
print('PASS',len(checked),'source modules. Theorems:',', '.join(sorted(goals)),flush=True)
