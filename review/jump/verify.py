"""Rebuild the chart lemmas with line 125's actual complete-window proof."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from hashlib import sha256
import json,os,re,subprocess

if not __debug__:raise SystemExit("Enable Python assertions.")
here=Path(__file__).resolve().parent
base=here.parents[1]
source=base/'certificates'/'BB6-125-proof.zip'
digest=sha256(source.read_bytes()).hexdigest()
assert digest=='06717f9b49a4a04692fe09f12585d3e33d10c4f9ccfd7feba0480081c74fd286',digest
print('Original source archive',digest,flush=True)
lean=os.getenv('LEAN','lean')
added='EvenChart EvenData OddChart OddData JumpLow'.split()
with TemporaryDirectory() as temp,ZipFile(source) as z:
    top=Path(temp)
    bundle=source.stem+'/'
    meta=json.loads(z.read(bundle+'manifest.json'))
    (top/'lean-toolchain').write_bytes(z.read(bundle+'lean-toolchain'))
    env={**os.environ,'LEAN_PATH':str(top)}
    version=subprocess.check_output([lean,'--version'],env=env,cwd=top,text=True)
    assert 'version 4.19.0,' in version
    print(version.strip(),flush=True)
    completed=set()
    def check(mod):
        if mod=='Std' or mod in completed:return
        path=mod.replace('.','/')+'.lean'
        if mod in added:
            data=(base/'teams/J'/path).read_bytes()
        elif mod=='Accept125':data=(here/path).read_bytes()
        else:
            data=z.read(bundle+'src/'+path)
            assert sha256(data).hexdigest()==meta['files']['src/'+path]
        txt=data.decode()
        assert not re.search(r'^(axiom|opaque|unsafe axiom)\b|\b(sorry|admit|sorryAx|native_decide)\b',txt,re.M)
        for dep in re.findall(r'^import[ \t]+([\w.]+)',txt,re.M):check(dep)
        (top/path).parent.mkdir(parents=True,exist_ok=True)
        (top/path).write_bytes(data)
        print(mod,sha256(data).hexdigest(),flush=True)
        out=subprocess.run([lean,'-j1','-s65536','-o',path[:-5]+'.olean',path],cwd=top,env=env,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if out.returncode:print(out.stdout)
        out.check_returncode()
        assert 'sorryAx' not in out.stdout and 'declaration uses' not in out.stdout
        if mod=='Accept125':
            for name in ['accepted125','complete125']:
                line=next(s for s in out.stdout.splitlines() if s.startswith("'Check295.Jump."+name+"' depends on axioms: ["))
                assert set(line.split('[')[1].rstrip(']').split(', '))<={'propext','Classical.choice','Quot.sound'}
                print(line,flush=True)
        completed.add(mod)
    check('Accept125')
    assert set(added+['jumps.AllBands295','Accept125'])<=completed
    print('PASS',len(completed),'Lean modules in a fresh folder.')
