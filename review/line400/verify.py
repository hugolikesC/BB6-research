"""Check exactly three Lean 4.19 modules against the literal 515-machine snapshot."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,os,sys,subprocess,shutil,re,json

if not __debug__:raise RuntimeError("Enable Python assertions")
root=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for path,h in json.loads((root/'hashes.json').read_text()).items():
    assert digest(root/path)==h,path
assert digest(root/'515.txt')=='7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca'
rows=(root/'515.txt').read_text().splitlines()
assert len(rows)==len(set(rows))==515
target='1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA'
assert rows[399]==target
proof=(root/'Audit400.lean').read_text()
p=proof[proof.index('def table :'):proof.index('def letter :')]
entries=re.findall(r'\| ([A-F]),\s*(false|true)\s*=>\s*⟨(false|true),\s*\.(left|right),\s*([A-FH])⟩',p)
assert len(entries)==12
tab={(q,b=='true'):str(int(w=='true'))+d[0].upper()+('Z' if dst=='H' else dst) for q,b,w,d,dst in entries}
table='_'.join(''.join(tab[q,b] for b in (False,True)) for q in 'ABCDEF')
assert table==target.replace('---','1RZ')
print('Snapshot row 400 and literal Lean table agree.',table,flush=True)
lean=os.environ.get('LEAN','lean')
ver=subprocess.check_output([lean,'--version'],text=True)
print(ver.strip(),flush=True)
assert 'version 4.19.0,' in ver
goals={'D400.nonhalting','Audit400.classification'}
seen=set()
with TemporaryDirectory() as folder:
    tmp=Path(folder)
    shutil.copyfile(root/'lean-toolchain',tmp/'lean-toolchain')
    for name in ('Safe400','Potential400','Audit400'):
        source=root/(name+'.lean')
        text=source.read_text()
        assert not re.search(r'^(?:axiom|opaque|unsafe axiom)\b|\b(?:sorry|admit|native_decide|sorryAx)\b',text,re.M)
        print(source.name,digest(source),flush=True)
        shutil.copyfile(source,tmp/source.name)
        proc=subprocess.run([lean,'-j1','-o',name+'.olean',source.name],cwd=tmp,env={**os.environ,'LEAN_PATH':str(tmp)},text=True,capture_output=True)
        if proc.returncode:
            print(proc.stdout,proc.stderr)
            raise RuntimeError('Lean check failed')
        assert 'sorryAx' not in proc.stdout and 'declaration uses' not in proc.stdout
        for line in proc.stdout.splitlines():
            if 'depends on axioms' in line or 'does not depend on any axioms' in line:
                print(line,flush=True)
                m=re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*)\]|does not depend on any axioms)",line)
                assert m is not None,line
                assert set((m[3] or '').split(', '))-{''}<={'propext','Quot.sound','Classical.choice'}
                seen.add(m[1])
assert goals<=seen
print('PASS. Row 400, no finite number of steps reaches H on the blank integer tape.')
