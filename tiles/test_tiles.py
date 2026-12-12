"""Independent literal tape tests and full configuration comparisons."""
from pathlib import Path
from itertools import product
from random import Random
from collections import defaultdict
import argparse, hashlib, subprocess, time
from study import measured, translate, collect, rows, ab, base
if not __debug__:raise RuntimeError('Assertions must be enabled')

def literal(t,start,budget):
    rules={}
    for q,row in zip(ab,t.split('_')):
        for b in (0,1):
            action=row[3*b:3*b+3].replace('---','1RZ')
            rules[q,b]=(int(action[0]),1 if action[1]=='R' else -1,action[2])
    q=start
    tape=set()
    lo=hi=p=mask=dt=0
    while dt<budget and q!='Z':
        read=int(p in tape)
        mask|=1<<(2*ab.index(q)+read)
        mark,dx,q=rules[q,read]
        (tape.add if mark else tape.discard)(p)
        dt+=1;p+=dx
        lo=min(lo,p);hi=max(hi,p)
    return list(map(str,[dt,q,p,lo,hi,len(tape),mask,''.join('01'[i in tape] for i in range(lo,hi+1))]))

def suite():
    g=Random(940824)
    def alphabet(n):
        return [''.join(x) for x in product('01','LR',ab[:n]+'Z')]+['---']
    for a,b in product(alphabet(1),repeat=2):
        for k in [0,1,2,7,8,9,15,16,17,31,32,33,63,64,65,257]:
            yield a+b, 'A', k
    for n in range(2,7):
        choices=alphabet(n)
        for i in range(250):
            amp=choices if i%3 else [x for x in choices if x[-1] in ab]
            t='_'.join(g.choice(amp)+g.choice(amp) for _ in range(n))
            q=g.choice(ab[:n])
            for m in [g.randrange(1200,3300),g.randrange(120),g.randrange(130,1200)]:
                yield t,q,m
    for i,s in enumerate(rows):
        yield s, 'A', 512+i

def assert_clock(a):
    assert int(a[1])==sum(int(a[i]) for i in [10,12,13])
    assert 0<=int(a[15])<=int(a[12])

def small():
    inputs=[(i,*arg) for i,arg in enumerate(suite())]
    expected=[literal(*r[1:]) for r in inputs]
    for d in [None,0,1,2,3]:
        results,_=measured(inputs,full=True,depth=d)
        for a,b,c in zip(results,expected,inputs):
            assert a[0]==str(c[0]) and a[1:9]==b,(d,a,b,c)
            assert_clock(a)
        print('Full literal matches',len(results),'depth',d,flush=True)
    records=(base/'frontier/small.txt').read_text().splitlines()
    limits=[(1,1),(6,4),(21,5),(14,6),(107,13),(47176870,4098)]
    inputs=[(i,r,'A',10**9) for i,r in enumerate(records)]
    for d in (None,0,1,2,3):
        results,_=measured(inputs,work=30000000,depth=d)
        for a,(n,ones) in zip(results,limits):
            assert (int(a[1]),a[2],int(a[6]))==(n,'Z',ones)
            assert_clock(a)
    print('Matched records BB(1) through BB(5) and both 3-state objectives')
    n=1<<60
    # A finite test of a confined cycle plus a growing one-way tape.
    loop=[(0,'1RB1RB_1LA1LA','A',n)]
    for d in (None,0,1,2,3):
        a=measured(loop,depth=d)[0][0]
        assert a[1:9]==[str(n),'A','0','0','1','2','15','11'],a
        assert_clock(a)
    a=measured([(1,'1RA1RA','A',n)])[0][0]
    assert a[1:8]==[str(n),'A',str(n),'0',str(n),str(n),'1'],a
    assert_clock(a)
    for d in (None,0,1,2,3):
        pair=[(0,'1RA1RA','A',n),(1,'1RA1RA','A',1)]
        a,b=measured(pair,cap=600,work=6,depth=d)[0]
        assert a[1]=='LIMIT' and b[1:9]==literal('1RA1RA','A',1)
    print('2^60-step cycle, one-way writes and resource cutoffs passed')

def whole(reference=None):
    if reference is None:
        start=time.monotonic()
        text=subprocess.check_output([base/'.tools/run-ref','10000000','full'],input='\n'.join(rows)+'\n',text=True)
        print('Raw interpreter seconds',round(time.monotonic()-start,4))
    else:text=Path(reference).read_text()
    raw=[x.split('\t') for x in text.splitlines()]
    assert [x[0] for x in raw]==rows and len(rows)==515
    print('Raw full-output SHA256',hashlib.sha256(text.encode()).hexdigest())
    index,_=collect()
    runs=[];info={}
    for i,rep,_,perm,q,f,_ in sorted(index,key=lambda a:(a[1],a[0])):
        runs.append((i,rows[rep-1],q.lower() if f else q,10000000))
        info[i]=(perm,f)
    for d in [3,2,1,0]:
        answers,elapsed=measured(runs,cap=1000000,work=30000000,full=True,depth=d)
        checked=0;written=0
        for ans,task in zip(answers,runs):
            i=task[0];expected=raw[i-1]
            assert ans[0]==str(i) and ans[1]!='LIMIT',task
            a=translate(ans,*info[i])
            assert_clock(a)
            assert a[1:9]==expected[1:7]+expected[10:12],(d,i)
            assert len(a[8])==int(a[5])-int(a[4])+1
            assert a[8].count('1')==int(a[6])
            checked+=1;written+=len(a[8])
        print('Matched whole tapes',checked,'cells',written,'depth',d,'seconds',round(elapsed,4),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--whole',action='store_true')
    p.add_argument('--reference')
    args=p.parse_args()
    small()
    if args.whole:whole(args.reference)
