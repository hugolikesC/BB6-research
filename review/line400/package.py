"""Make and run the portable line-400 proof from a fresh extraction."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import hashlib,json,os,subprocess,sys
folder=Path(__file__).resolve().parent
root=folder.parents[1]
d=root/'teams/D'
files={p.name:p.read_bytes() for p in [d/'Safe400.lean',d/'Potential400.lean',d/'Audit400.lean',folder/'verify.py',folder/'README.md',root/'sources/515.txt']}
files['Classification400.md']=(d/'Classification400.md').read_text().replace('](RESULT.md)','](README.md)').encode()
files['lean-toolchain']=b'leanprover/lean4:v4.19.0\n'
files['hashes.json']=(json.dumps({p:hashlib.sha256(b).hexdigest() for p,b in sorted(files.items())},indent=2)+'\n').encode()
out=root/'certificates/BB6-400-proof.zip'
with ZipFile(out,'w') as z:
    for p,b in sorted(files.items()):
        assert str(Path.home().resolve()).encode()+b'/' not in b and b'thread'+b's/' not in b
        info=ZipInfo(out.stem+'/'+p,(2026,12,12,0,0,0));info.compress_type=ZIP_DEFLATED
        z.writestr(info,b)
sha=hashlib.sha256(out.read_bytes()).hexdigest()
out.with_suffix('.zip.sha256').write_text(sha+'  '+out.name+'\n')
print(sha,out.name,flush=True)
with TemporaryDirectory() as directory,ZipFile(out) as z:
    assert z.testzip() is None
    z.extractall(directory)
    env={**os.environ,'LEAN':str(root/'lean-serial')}
    for k in ['LEAN_PATH','PYTHONPATH','PYTHONOPTIMIZE']:env.pop(k,None)
    subprocess.run([sys.executable,'-B','verify.py'],cwd=Path(directory)/out.stem,env=env,check=True)
