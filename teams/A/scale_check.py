#!/usr/bin/env python3
"""Exact checks for scales.md. The external interval theorem is an assumption."""
from fractions import Fraction as R
from itertools import product
from check_bounds import log_hi, log_lo
from test_words import poly

if not __debug__:
    raise SystemExit('Run without -O')

def bounds():
    k=10**7
    grid=10**6
    inv=15*10**6
    slack=R(1,80000)
    unit=R(1,grid)
    assert R(5,k)-slack==-12*unit
    for r in [2,3]:
        assert (R(-12)+3*(r-1))*unit/r<=-R(30,inv)
        assert 30*k>inv*log_hi(r)
        assert 6*r*inv<2**29 and 6*r<2**5
        assert inv*5<2**27
    a=20*grid+1
    cap=28*(a**3+a**6)*10**5*64*3**10*inv**2*29
    assert cap<10**73
    b0,b1=log_lo(3),log_hi(3)
    eps=R('0.00001')
    assert R('.35')-b1*(1-R('.77919'))>2*eps
    assert 2*eps-b1/k>slack
    assert b0*eps-(2*b1-1)/k>slack
    assert log_hi(4*k)<R('.0000599')*k
    assert 2**3<3**2  # 2 sqrt(2) < 3
    assert R('.32580')-R('.32578')==R('0.00002')
    assert R('.00006')-R('.0000599')==R(1,10**7)
    print('Upper bound on dyadic blocks:',cap)

def shapes():
    trials=0
    for k in range(1,41):
        for start in range(k):
            for length in range(k+1):
                keep={(i+start)%k for i in range(length)}
                for skip in (0,1,k):
                    lost=[i not in keep for i in range(k+skip)]
                    assert sum(lost)==k+skip-length
                    assert sum(v and (i==0 or not lost[i-1]) for i,v in enumerate(lost))<=2
                    trials+=1
    print('All cyclic strips and skipped tails through 40:',trials)

def v3(x):
    assert x!=0
    e=0
    while x%3==0:
        e+=1
        x//=3
    return e

def separation():
    trials=merged=removed=0
    # All short signed digit differences, using the maximal support
    # intervals. A gap includes at least one integer position.
    for n in range(1,6):
        for a in product(range(-2,3),repeat=n):
            starts=[i for i,x in enumerate(a) if x and (not i or a[i-1]==0)]
            ends=[i+1 for i,x in enumerate(a) if x and (i+1==n or a[i+1]==0)]
            assert len(starts)==len(ends)
            if len(starts)>2:
                continue
            v=[-(2**i)*3**(n-j)*poly(a[i:j]) for i,j in zip(starts,ends)]
            for D,d in product((0,1,n),(-2,-1,0,1,2)):
                terms=[3**(n+D)*d,*v]
                if D==0 and starts[:1]==[0]:
                    terms[:2]=[sum(terms[:2])]
                    merged+=1
                assert sum(terms)==3**(n+D)*d-poly(a)
                removed+=terms.count(0)
                vals=list(map(v3,filter(None,terms)))
                assert all(i>j for i,j in zip(vals,vals[1:]))
                trials+=1
    assert merged and removed
    print('Valuation checks, including leading merges and discarded zeros:',trials,merged,removed)

if __name__=='__main__':
    bounds()
    shapes()
    separation()
