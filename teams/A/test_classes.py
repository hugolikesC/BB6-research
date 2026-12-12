#!/usr/bin/env python3
"""Check moving dyadic prefixes in §4 of window.md, without logarithmic approximations."""
from collections import Counter, defaultdict
from test_words import orbit, minus, poly
from itertools import product
from functools import lru_cache

if not __debug__:
    raise SystemExit('Run without -O')

def credit(bits):
    b=0
    for z in bits:
        b+=2-3*z
        yield b

@lru_cache(None)
def fair_fails(l,u):
    return sum(any(b+u<0 for b in credit(w)) for w in product((0,1),repeat=l))

def classes():
    nclass=cases=bonus=witness=0
    for m in range(1,10):
        for X in sorted(set((1<<m, (5<<m)//4, (2<<m)-1))):
            for D in range(m):
                M=1<<D
                k=m-D
                l=k//2
                n=k+(35*k+99)//100
                stop=(258*k)//100
                r=max(1,stop-n)
                assert D+stop==m+158*k//100
                for x0 in range(1,M+1):
                    nclass+=1
                    p,z,u=orbit(x0,D)
                    live=all(b>=0 for b in credit(p))
                    N=(X-x0)//M+1
                    assert (1<<k)-1<=N<=2<<k
                    full=Counter()
                    first=Counter()
                    buckets=defaultdict(list)
                    early=0
                    for j,x in enumerate(range(x0,X+1,M)):
                        cases+=1
                        assert orbit(x,D)==(p,z+3**D*j,u)
                        w=orbit(z+3**D*j,stop+max(u,0))[0]
                        full[w[:k]]+=1
                        first[w[:l]]+=1
                        c=list(credit(w))
                        if live:
                            early+=any(t+u<0 for t in c[:l])
                            if any(t+u<0 for t in c[k:]):
                                assert min(c[k:stop])<0
                                if any(t+u<0 for t in c[stop:]):
                                    bonus+=1
                                    assert c[stop-1]<0
                        h,y,_=orbit(z+3**D*j,n)
                        bucket=buckets[y%(1<<r)]
                        if bucket:
                            i,f=bucket[0]
                            diff=minus(h,f)
                            v=3**(D+n)*(j-i)-poly(diff)
                            assert v and v%(1<<(n+r))==0
                            witness+=1
                        bucket.append((j,h))
                    assert max(full.values())<=2
                    assert all(N//(1<<l)<=f<=(N+(1<<l)-1)//(1<<l) for f in first.values())
                    assert len(first)==1<<l
                    if live:
                        assert abs((early<<l)-N*fair_fails(l,u))<=1<<(2*l)
    assert bonus and witness
    print('Growing prefixes, seeds, failures in extra time, conditional collisions:',
          nclass,cases,bonus,witness)

if __name__=='__main__':
    classes()
