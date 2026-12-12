"""A comparison checkpoint after a fixed number of compressed jumps.

Run 'python3 timed.py test', 'python3 timed.py 8000 > run.json' or
'python3 timed.py verify run.json'. No libraries beyond Python 3.
"""
from collections import Counter
import hashlib, json, sys
from pathlib import Path
from sweep import X, sweep, encode, render
from skip import skip

def split(t):
    b = 0
    g = [0]
    for v in t:
        if isinstance(v,int):
            assert g[-1] == 0 and v>0
            g[-1]=v
        else:
            assert v in ('0','1')
            if v == '1': b |= 1<<(len(g)-1)
            g.append(0)
    return b,g

def L(t):
    return t*(t+1)//2 + (t+1)//2

def clock(t,n):
    if n==0:return 0
    b,g = split(t)
    h=b-n
    assert h>=0
    s=n*(g[0]+2*b-b%2)-(b*(b+1)-h*(h+1))+(b+1)//2-(h+1)//2
    for i in range(1,len(g)-1):
        c=b>>i; d=h>>i
        if c==d:break
        s+=(c-d)*(g[i]-c-c%2)+L(c)-L(d)
    return 4*n + 6*s

def steps(a,events,check=False):
    t = (a,) if a else ()
    total = 6*a # applies only to a = 0, 1, 2
    head = -2 if a in (1,2) else 0
    calls = 0
    cnt = Counter()
    for it in range(events):
        n,y = skip(t)
        time = clock(t,n)
        if check:
            z=t; r=0
            for _ in range(n):
                z,d,l=sweep(z)
                assert l=='00'
                r+=d
            assert y==z and r==time, (it,a,n,time,r,t,z,y)
        head-=2*n
        calls+=n
        total+=time
        t,d,l=sweep(y)
        if l=='H':return ('halt at sweep',calls+1,'cost from E',total-6*a+d,'input', y)
        head-=2+int(l[-1])
        cnt[l]+=1
        calls+=1
        total+=d
    return {'sweeps':calls,'time':total,'head':head,'width_from_head':sum(2*v if type(v)==int else 1 for v in t),
        'ones':sum(v if type(v)==int else int(v) for v in t),'exceptions':dict(cnt),'encoding_digest':
        hashlib.sha256(json.dumps(t,separators=(',',':')).encode('ascii')).hexdigest()}

def certificate(n):
    ids=(Path(__file__).resolve().parent/'../../sources/515.txt').read_text().splitlines()
    return {'events':n,'results':{ids[line-1]:steps(seed,n) for line,seed in [(53,2),(316,1),(512,0)]}}

def test():
    import itertools
    from exhaust import verify
    verify(14)
    for k in range(12):
        for w in itertools.product("01",repeat=k):
            t=encode(X+''.join(w))
            n,y=skip(t)
            r=0;z=t
            for _ in range(n):
                z,d,l=sweep(z)
                assert l=='00'
                r+=d
            assert z==y and r==clock(t,n)
    print('General jump tests passed.')
    for a in (0,1,2,9):
        print(a,steps(a,180,True))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    if sys.argv[1]=='test':test()
    elif sys.argv[1]=='verify':
        old=json.loads(Path(sys.argv[2]).read_text())
        assert certificate(old['events'])==old
        print('Replayed',old['events'],'events on all three tables.')
    else:print(json.dumps(certificate(int(sys.argv[1])),indent=2))
