"""Compare strip acceleration against literal interpreters, on small and real tables."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, hashlib, subprocess, sys
if not __debug__: raise SystemExit('Run with checks enabled')
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'tiles'))
from test_tiles import suite, literal
ap=argparse.ArgumentParser()
ap.add_argument('--whole',action='store_true',help='perform 5.15 billion individual transitions too')
args=ap.parse_args()
def run(cmd,q):
    return subprocess.check_output(list(map(str,cmd)),input=q,text=True)
def compare(queries,ref,w):
    out=run([work/'strips',w,30000000,'full','2'],queries).splitlines()
    assert len(out)==len(ref)
    for i,(r,expected) in enumerate(zip(out,ref)):
        actual=r.split('\t')
        assert actual[:9]==[str(i+1),*expected],(i+1,r[:140],str(expected)[:140])
    print('Width',w,'matched full tapes on',len(ref),'inputs.',flush=True)
with TemporaryDirectory() as temp:
    work=Path(temp)
    subprocess.run([root/'build-cxx',root/'teams/I/strips.cpp','-o',work/'strips'],check=True)
    tiny=list(suite())
    q=''.join(f'{i} {t} {s} {k}\n' for i,(t,s,k) in enumerate(tiny,1))
    ref=[literal(*x) for x in tiny]
    for w in (3,6,8,10,12): compare(q,ref,w)
    if args.whole:
        subprocess.run([root/'build-cxx',root/'frontier/run.cpp','-o',work/'reference'],check=True)
        t=(root/'sources/515.txt').read_text()
        raw=run([work/'reference',10000000,'full'],t)
        print('Literal transcript SHA256',hashlib.sha256(raw.encode()).hexdigest(),flush=True)
        ref=[r[1:7]+r[10:12] for r in (s.split('\t') for s in raw.splitlines())]
        assert len(ref)==515 and all(int(r[0])==10000000 for r in ref)
        q=''.join(f'{i} {s} A 10000000\n' for i,s in enumerate(t.splitlines(),1))
        compare(q,ref,12)
print('PASS')
