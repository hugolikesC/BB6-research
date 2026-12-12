"""Enumerate complete affine cylinders of the arithmetic orbit.
A code of length m has x = r + 2^m y, 0 <= r < 2^m.
The result has width d+g and right value 2^(d+g-1)+2y - c.
"""
from functools import lru_cache
from collections import Counter
from map14 import era

def arcs(c,h,m):
    # bits consumed, low value, gain, fee, next, h', add 1 on entry
    if c=='S':
        for k in range(m):yield k+1,1<<k,0,(4<<k)-2,'D',k,0
        return
    if c=='E':
        yield 1,1,1,1,'D',0,0
        yield 2,2,1,5,'D',1,0
        for k in range(2,m):yield k+1,1<<k,1,(4<<k)-3,'D',k,0
        return
    if c=='F':
        yield 1,0,2,4,'D',0,0
        for k in range(1,m):yield k+1,(1<<k)-1,2,4<<k,'D',k,0
        return
    p,e=divmod(4*(h+1),3)
    b=1<<(p-1)
    if c=='B':
        if e==2:
            yield 0,0,p,b+2,'E',0,0
        else:
            if e==1:yield 1,1,p+1,2*b+2,'T',0,0
            for k in range(e,m):yield k+1,1<<k,p,b+(2<<k)-1-e,'BC'[e],k,0
        return
    if c=='C':
        if e==1:yield 0,0,p,b+1,'T',0,0
        if e==2:yield 0,0,p,b+2,'D',0,1
        if e==0:
            for k in range(m):yield k+1,(1<<k)-1,p,b+(2<<k)-1,'C',k,0
        return
    assert c=='D'
    if e==1:
        for k in range(m-1):yield k+2,(2<<k)-1,p+1,2*b+(2<<k),'C',k,0
        yield 2,2,p+2,4*b+4,'E',0,0
        for k in range(2,m):yield k+1,1<<k,p,b+(2<<k)-4,'B',k,0
        return
    yield 1,0,p,b+(1 if e==0 else 2),'D' if e==0 else 'F',0,0
    for k in range(m-1):
        if e==0:yield k+2,1+(2<<k),p+1,2*b+(2<<k)-2,'B',k,0
        else:yield k+2,1+(2<<k),p+2,4*b+(4<<k)-1,'D',k,0

@lru_cache(None)
def num(c,h,m):
    if m<0:return 0
    if c=='T':return int(m==0)
    return sum(num(k,i%3,m-j) for j,r,g,w,k,i,o in arcs(c,h%3,m))

def codes(c,h,m):
    if c=='T':
        if m==0:yield 0,0,-4
        return
    for l,r,g,w,k,i,o in arcs(c,h,m):
        if not num(k,i%3,m-l):continue
        for z,p,a in small(k,i,m-l):
            assert z>=o  # every accepted D_0 suffix includes a one
            yield (((z-o)<<l)|r),g+p,(w<<p)+a

@lru_cache(None)
def cached(c,h,m):
    return tuple(codes(c,h,m))
def small(c,h,m):
    if m<=10:return cached(c,h,m)
    return codes(c,h,m)
def tags(k,check=False):
    m=3*k+3
    for r,g,w in codes('S',0,m):
        assert g==4*k+3 and w>0
        a=r+(w<<(m-1))
        assert 7*k+7<=a.bit_length()<=10*k+8
        if check:
            for q in (0,3,23):
                d=max(12,a.bit_length()+1)
                assert era(d,(q<<m)+r)==(d+g,(1<<(d+g-1))+2*q-w)
            if w%2==0:
                d=max(12,a.bit_length()+1)
                assert era(d,a)==(d+g,1<<(d+g-1))
        yield a,w%2
def counts(n):
    seq=[1,11,80]
    while len(seq)<n:
        seq.append(9*seq[-1]-19*seq[-2]+8*seq[-3])
    return seq[:n]

if __name__=='__main__':
    assert __debug__
    import sys
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 5
    seq=counts(50)
    assert all(num('S',0,i)==(seq[i//3-1] if i%3==0 else 0) for i in range(1,151))
    print('150 count coefficients match')
    for k in range(limit+1):
        m=3*k+3
        n=num('S',0,m)
        a=Counter(b for _,b in tags(k,k<=4))
        assert sum(a.values())==n and a[1]==(seq[k-1] if k else 0)
        print('m',m,'gain',4*k+3,'codes',n,'gate inputs',a[0],'odd',a[1])
