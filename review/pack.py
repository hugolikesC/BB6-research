#!/usr/bin/env python3
"""Pack exactly the source closure and a clean portable verifier. No .olean files."""
from pathlib import Path
from zipfile import ZipFile,ZIP_DEFLATED,ZipInfo
import hashlib,json,os,re,sys
root=Path(__file__).resolve().parents[1]
n=int(sys.argv[1])
assert n in (125,295)
def sha(data):return hashlib.sha256(data).hexdigest()
def collect(name):
    if name in seen or name=='Std':return
    rel=Path(*name.split('.')).with_suffix('.lean')
    paths=[root/r/rel for r in search if (root/r/rel).is_file()]
    if not paths: raise ValueError(name)
    if n==295:assert len(paths)==1,name
    b=paths[0].read_bytes()
    t=b.decode()
    assert not re.search(r'^(axiom|opaque|unsafe axiom)\b|\b(sorry|admit|sorryAx|native_decide)\b',t,re.M),name
    for imp in re.findall(r'^import[ \t]+([\w.]+)',t,re.M):collect(imp)
    files['src/'+rel.as_posix()]=b
    seen.add(name)
files={}
seen=set()
if n==295:
    search=('proof295','review/twin295','review/orbit295','teams/G')
    targets=['Final','Large295']
    claims=['Bell295.solved295','Bell295.both_halt','Bell295.solved295_large']
    spec=('Raw295.lean','table','1RZ')
    aux=['teams/G/'+p for p in ['verify.py','bounds.py','source.py']]+['review/orbit295/independent295.py','review/orbit295/audit.json']
else:
    search=('proof125','review/orbit125','proof295')
    targets=['Solved125']
    claims=['Bell295.solved125']
    spec=('variants/Mirror.lean','tab125','1LZ')
    aux=['review/family/replay.py','review/family/125.json']
for m in targets:collect(m)
for p in ['sources/515.txt',*aux]:files[p]=(root/p).read_bytes()
for p in ['NOTICE','LICENSE']:files[p]=(root/'proof295'/p).read_bytes()
files['verify.py']=(root/'review/portable.py').read_bytes()
files['lean-toolchain']=b'leanprover/lean4:v4.19.0\n'
files['README.md']=(root/f'review/readme{n}.md').read_bytes()
id=(root/'sources/515.txt').read_text().splitlines()[n-1].replace('---',spec[2])
meta=dict(line=n,id=id,stop=spec[2],table_source=spec[0],table_name=spec[1],targets=targets,claims=claims,files={k:sha(v) for k,v in sorted(files.items())})
files['manifest.json']=(json.dumps(meta,indent=2)+'\n').encode()
name='BB6-'+str(n)+'-proof'
path=root/'certificates'
path.mkdir(exist_ok=True)
archive=path/(name+'.zip')
with ZipFile(archive,'w',ZIP_DEFLATED,compresslevel=8) as z:
    for rel,b in sorted(files.items()):
        zi=ZipInfo(name+'/'+rel,(2026,12,12,0,0,0))
        zi.compress_type=ZIP_DEFLATED
        z.writestr(zi,b)
with ZipFile(archive,'r') as z:
    assert z.testzip() is None
    assert all(z.read(name+'/'+k)==v for k,v in files.items())
digest=sha(archive.read_bytes())
print(len(seen),'Lean modules.',archive.stat().st_size,'bytes.',digest,archive.name)
(archive.parent/(archive.name+'.sha256')).write_text(digest+'  '+archive.name+'\n')
