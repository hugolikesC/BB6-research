#!/usr/bin/env python3
"""Adversarial tests for the guarded affine argument. No simulation proves safety."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, prod
from random import Random

if not __debug__:
    raise SystemExit("Run without -O")

def guard(x,y):
    assert x>0 and y>0
    return 'A' if x>y else 'B' if y>x+1 else '-'

def apply(a,x,y,linear=False):
    if a=='A':
        return x-y,3*y
    assert a=='B'
    return 3*x+(0 if linear else 1),y-x

def diff(x,y,k,m):
    # Reduce only the power, modulo 4m before division by four.
    t=pow(3,k,4*m)*(2*x+1)
    q=3*t-2*x-3-4*y-2*k
    assert q%4==0
    return (q//4)%m

@lru_cache(None)
def factors(m):
    out={}
    p=2
    while p*p<=m:
        while m%p==0:
            out[p]=out.get(p,0)+1
            m//=p
        p+=1
    if m>1:
        out[m]=1
    return out

def period(m):
    return 2*m*prod(p-1 for p in factors(m) if p>=5)

def lift(x,y,m,target,lo):
    # Construct a solution recursively, lifting one digit at a time.
    g=factors(m)
    assert lo>=g.get(3,0)
    p=max((p for p in g if p!=3),default=None)
    if p is None:
        k=lo+2*(diff(x,y,lo,m)-target)%m
    else:
        k=lift(x,y,m//p,target,lo)
        K=period(m)//p
        t=p**(g[p]-1)
        assert K%period(m//p)==0 and (K//2)%t==0
        assert gcd(K//2//t,p)==1
        d=(diff(x,y,k,m)-target)%m
        assert d%(m//p)==0
        k+=K*((d//t)*pow(K//2//t,-1,p)%p)
    assert lo<=k<lo+period(m) and diff(x,y,k,m)==target%m
    return k

def moduli():
    n=cycles=0
    for m in range(1,65):
        e=factors(m).get(3,0)
        L=period(m)
        for x in range(-m,0):
            # One y suffices. Changing y translates all differences by a constant.
            y=2*x-1
            a,b=x,y
            counts=[0]*m
            for k in range(e+L):
                if k>=e:
                    counts[(a-b)%m]+=1
                if k<e+4 or k==e+L-1:
                    assert diff(x,y,k,m)==(a-b)%m
                if k==e:
                    start=a,b
                a,b=(3*a+1)%m,(b-a)%m
            assert counts==[L//m]*m
            assert (a-b)%m==(start[0]-start[1])%m
            # Independently find the first-coordinate cycle and then
            # the first return of the pair. Its length is also the
            # minimal eventual period of the output differences.
            a,b=start[0]%m,start[1]%m
            a0,b0=a,b
            P=J=0
            while True:
                a=(3*a+1)%m
                P+=1
                J+=a
                assert P<=m
                if a==a0:
                    break
            g=gcd(J,m)
            assert m==1 or g<m
            small=P*m//g
            assert L%small==0 and P%g==0 and small<=m*m
            counts=[0]*m
            for j in range(small):
                assert j==0 or (a,b)!=(a0,b0)
                counts[(a-b)%m]+=1
                a,b=(3*a+1)%m,(b-a)%m
            assert (a,b)==(a0,b0) and counts==[P//g]*m
            cycles+=1
            n+=L
    print("Least-period checks:",cycles)
    print('Full B periods at all x residues for M=1..64:',n,'output residues')
    rng=Random(446468)
    mods=list(range(1,257))+[2**32,3**21,5**12,2**8*3**5*5**3*7*11*13,17*19*23*29*31*37]
    trials=0
    for m in mods:
        for _ in range(20):
            x,y,d=(rng.randint(-10**30,10**30) for j in range(3))
            lo=rng.randrange(50,10**14)
            k=lift(x,y,m,d,lo)
            # Independent matrix exponentiation of B over Z/mZ.
            mat=((3,0,1),(-1,1,0),(0,0,1))
            v=(x,y,1)
            while k:
                if k%2:
                    v=tuple(sum(i*j for i,j in zip(r,v))%m for r in mat)
                mat=tuple(tuple(sum(i*j for i,j in zip(r,t))%m for t in zip(*mat)) for r in mat)
                k//=2
            assert (v[0]-v[1]-d)%m==0
            trials+=1
    print('Independent matrix checks of arbitrary B targets and lower bounds:',trials)

def prefix(lo,hi):
    # Follow an interior direction. Use the two columns of the product
    # of scaled inverse matrices to check the WHOLE closed cylinder.
    target=(lo+hi)/2
    x,y=target.numerator,target.denominator-target.numerator
    a,b,c,d=1,0,0,1
    word=''
    while not lo<Q(b,b+d)<=Q(a,a+c)<hi:
        if x>=y:
            word+='A'
            a,b,c,d=3*a,a+b,3*c,c+d
            x,y=x-y,3*y
        else:
            word+='B'
            a,b,c,d=a+b,3*b,c+d,3*d
            x,y=3*x,y-x
        assert a*d-b*c==3**len(word)
        assert Q(a,a+c)-Q(b,b+d)<=Q(3,4)**len(word)
    return word

def ray(s,m,lo,hi):
    word=prefix(lo,hi)
    x,y=s
    for a in word:
        x,y=apply(a,x,y)
    k=lift(x,y,m,0,max(1,factors(m).get(3,0)))
    word+='B'*k
    p,q,c=1,1,0
    for a in reversed(word):
        if a=='A':
            q=p+3*q
        else:
            p,c=3*p+q,c+p
        assert p%3==q%3==1
    assert gcd(p,q)==1
    v=m*q,m*p
    assert lo<Q(q,p+q)<hi
    e=c+p*s[0]-q*s[1]
    assert e%m==0
    r=-(e//m)
    h=r*pow(p,-1,q)%q
    z=s[0]+m*h,s[1]+m*((p*h-r)//q)
    assert p*z[0]-q*z[1]+c==0
    # Intersect each strict affine constraint exactly, even the +1 on B.
    def need(offset,slope):
        assert slope>0
        return (-offset)//slope+1
    x,y=z
    a,b=v
    j=max(need(x-lo*(x+y),a-lo*(a+b)),need(hi*(x+y)-x,hi*(a+b)-a))
    for letter in word:
        j=max(j,need(x,a),need(y,b),need(x-y,a-b) if letter=='A' else need(y-x-1,b-a))
        x,y=apply(letter,x,y)
        a,b=apply(letter,a,b,True)
        assert a>0 and b>0
    assert x==y and a==b
    j=max(j,need(x,a))
    def valid(i):
        x,y=z[0]+i*v[0],z[1]+i*v[1]
        assert (x-s[0])%m==(y-s[1])%m==0
        if min(x,y)<=0 or not lo<Q(x,x+y)<hi:
            return False
        for letter in word:
            if guard(x,y)!=letter:
                return False
            x,y=apply(letter,x,y)
        return x==y and x>0
    assert not valid(j-1)
    assert valid(j) and valid(j+1) and valid(j+1009)
    return len(word)

def cones():
    assert [guard(*xy) for xy in [(1,1),(1,2),(1,3),(2,1)]]==['-','-','B','A']
    intervals=[(Q(1,100000),Q(1,99000)),(Q(4999,10000),Q(5001,10000)),
               (Q(1,5),Q(1,4)),(Q(399,400),Q(999,1000)),(Q(5,8),Q(2,3))]
    lengths=[ray(s,m,*I) for m in list(range(1,25))+[30,36,60,72,105]
             for s in ((1,9),(4,2),(-13,-12),(0,0),(27,-309)) for I in intervals]
    print('Strict cone rays (3 valid samples + last invalid sample each):',len(lengths),
          'maximum word length',max(lengths))

def eigen():
    count=0
    for k in range(1,13):
        for word in product('AB',repeat=k):
            a,b,c,d=1,0,0,1
            for letter in word:
                if letter=='A':
                    a,b,c,d=3*a,a+b,3*c,c+d
                else:
                    a,b,c,d=a+b,3*b,c+d,3*d
            assert a*d-b*c==3**k and (a+d)%3==1
            assert 2**k<=min(a+c,b+d)<=max(a+c,b+d)<=3**k
            assert (max(a+c,b+d)==3**k)==(len(set(word))==1)
            assert (a+d==3**k+1)==(len(set(word))==1)
            count+=1
    print('Scaled inverse products, all nonempty words through length 12:',count)

def returns():
    trials=returns=switches=0
    for x,y in product(range(1,25),repeat=2):
        last={}
        a='-'
        run=0
        for i in range(121):
            S=x+y
            g=guard(x,y)
            for u,v in ((1,0),(0,1),(1,1),(1,2),(2,1),(3,4),(5,7)):
                # Same line, choose a nonnegative offset with smallest coordinates.
                j=min([x//u] if not v else [y//v] if not u else [x//u,y//v])
                p,q=x-j*u,y-j*v
                key=u,v,p,q
                if key in last:
                    n,z=last[key]
                    C=(2*max(p,q)+1)*(1+(u+v)**2)
                    assert z<=C*3**(i-n)
                    returns+=1
                last[key]=i,S
            if g=='-':
                break
            if a not in ('-',g):
                assert 5*S>=6*prev
                switches+=1
            run=run+1 if a==g else 1
            prev,a=S,g
            x,y=apply(g,x,y)
            assert x+y>=3**run and x+y>prev and x>0 and y>0
            trials+=1
    print('Live steps, switches and same-ray returns:',trials,switches,returns)

if __name__=='__main__':
    moduli()
    cones()
    eigen()
    returns()
