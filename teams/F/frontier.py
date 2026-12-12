"""Test local counter behavior on the exact 515 listed representatives,
including both directions. A local match implies no conclusion about the
blank computation of the machine.
"""
from collections import Counter
from pathlib import Path
from proof import read
from itertools import product
D='ABCDEF'
def convert(s,mirror,complement):
    return {(q,b^complement):(w^complement,1 if (d=='R')!=mirror else -1,v)
            for (q,b),(w,d,v) in read(s.replace('---','1RZ')).items()}

def walk(t,q,p,b,n):
    # Entire window is part of the equality test, even outside the read span.
    start=(q,p,b);next=1;time=0
    while 0<=p<n:
        w,d,q=t[q,(b>>p)&1]
        if q=='Z':return None
        b=(b&~(1<<p))+(w<<p)
        p+=d;time+=1
        if (q,p,b)==start:return None
        if time==next:
            next*=2;start=(q,p,b)
    return q,p,b,time

def check(s,flip=0,width=12):
    flags=set();answers=[]
    for m in [False,True]:
        t=convert(s,m,flip)
        shift={}
        for l in D:
            res=walk(t,l,0,1,2)
            if res and res[:3]==(l,-1,2):
                shift[l]=res[3]
        if not shift:continue
        flags.add('shift')
        for k in range(1,width+1):
            u=(1<<k)-1
            for r,beta in product(D,(0,1)):
                v=walk(t,r,1,beta+2*u,k+1)
                if not v:continue
                state,p,b,cost=v
                if state!=r or p!=k+1 or b>>k!=beta or b&u==u:continue
                flags.add('shift+pass')
                for l,t0 in shift.items():
                    a=walk(t,l,k-1,b&u,k+1)
                    if a and a[:3]==(r,k+1,u+(beta<<k)):
                        flags.add('three')
                        word=''.join(str(b>>j&1) for j in range(k))
                        answers.append((int(m),flip,l,r,beta,word,t0,cost,a[3]))
    return flags,answers

if __name__=='__main__':
    from proof import M
    import hashlib
    src=Path('../../sources/515.txt').read_bytes()
    assert hashlib.sha256(src).hexdigest()=='7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca'
    tables=src.decode().split()
    assert len(tables)==len(set(tables))==515
    flags,rows=check(M)
    assert (0,0,'E','C',1,'100',3,3,4) in rows
    print('positive control',rows)
    for flip in (0,1):
        tally=Counter()
        for i,s in enumerate(tables,1):
            flags,rows=check(s,flip)
            for record in rows:print(i,s,*record)
            tally.update(flags)
        print('complement',flip,'counts',sorted(tally.items()))
