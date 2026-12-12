"""Check both word interpreters on marker and end cases against literal transitions."""
from pathlib import Path
from itertools import product
from tokens import Turn,model,M
from subprocess import run
if not __debug__:raise SystemExit('Assertions required')
base=Path(__file__).resolve().parents[1]
tab=model(M)
tests=[(a,(-1,0,0,j)+tail) for a in range(3,10) for j in range(8)
       for tail in ((),(0,),(0,0),(1,),(0,1,1,2))]
tests.extend((a,w) for a in (3,4,5,8) for k in range(5) for w in product(range(-1,4),repeat=k))
buf=''.join(f'{a} {len(w)} '+' '.join(map(str,w))+'\n' for a,w in tests)
lines=run([base/'.tools/synthetic136'],input=buf,capture_output=True,text=True,check=True).stdout.splitlines()
assert len(lines)==len(tests)
n=skipped=clock=0
for (a,w),record in zip(tests,lines):
    s=Turn(136);s.t=s.p=0;s.L=[(a,2)];s.R=list(reversed(w))
    ones=s.ones();q='D';p=0
    try:s.step()
    except (IndexError,AssertionError):
        assert record=='reject',(a,w,record)
        assert not (w[:3]==(-1,0,0) and len(w)>=4 and w[3]>=0),(a,w)
        skipped+=1
        continue
    assert record!='reject',(a,w)
    j,t,x,l,r=record.split(' ')
    assert int(j)==1 and (int(t),int(x),l,r)==(s.t,s.p,*s.words()),(a,w,record)
    for _ in range(s.t):
        assert q!='Z'
        b,d,q=tab[q,'1' if p in ones else '0']
        if b=='1':ones.add(p)
        else:ones.discard(p)
        p+=1 if d=='R' else -1
    assert q=='D' and s.p==p and s.ones()==ones,(a,w,s.t,s.p,p)
    n+=1;clock+=s.t
print('PASS',n,'complete synthetic turns with',clock,'literal transitions,',skipped,'unsupported cases rejected.')
