"""Exact spot checks for the simultaneous digit-frequency obstruction."""
from collections import Counter
from math import lcm
from random import Random


def H(x):
    return x+x//2


def advance(x,t):
    for _ in range(t):
        x=H(x)
    return x


def valuation(x,p):
    assert x
    k=0
    while x%p==0:
        x//=p
        k+=1
    return k


def progression(n,j,M,z):
    l=valuation(M,2)
    m=M>>l
    a=advance(z,l)
    q=3**(l+j)
    v0=(3**j*a-2**j)*pow(2**(n+j),-1,m*q)%(m*q)
    h=2**j-3**j*a+2**(n+j)*v0
    assert h%(m*q)==0
    x0=z+2**l*(h//q)
    step=m*2**(n+j+l)
    def point(p):
        v=v0+p*m*q
        x=x0+step*p
        assert x%M==z%M
        assert advance(x,l)*3**j==2**j*(1+2**n*v)
        assert (q*x-(z*q+2**l*(2**j-3**j*a)))%2**(n+j+l)==0
        return x,v
    return x0,step,point


def low_binary_periods():
    cases=terms=0
    for a in range(1,5):
        for block in range(1,5):
            base=2**a
            width=base**block
            r=valuation(width**2-1,3)
            for e in range(r+1,9):
                Q=3**e
                residue=-1
                seen=set()
                counts=Counter()
                while residue not in seen:
                    seen.add(residue)
                    value=residue*pow(Q,-1,width)%width
                    counts[value]+=1
                    residue=(residue-Q*value)//width
                    assert -Q<residue<0
                assert residue==-1
                classes=len(set(x%3**r for x in seen))
                assert len(seen)==classes*3**(e-r)
                mn=0 if len(counts)<width else min(counts.values())
                assert max(counts.values())-mn<=classes
                cases+=1
                terms+=len(seen)
    return cases,terms


def low_ternary_windows():
    cases=terms=0
    n,j,M,z=62,3,60,2
    _,_,point=progression(n,j,M,z)
    for base in (3,9,27):
        for t in range(2,12):
            S=base**(t+1)
            u=3
            assert 3**t<S and 3**(n+t)%(S*base**u)==0
            seen=set()
            counts=Counter()
            for p in range(1,2**t+1):
                _,v=point(p)
                y=advance(1+3**n*v,t)
                c=2**t*y-3**(n+t)*v
                assert 2**t<=c<=3**t
                d,rem=divmod((y%S)*2**t-c,S)
                assert rem==0 and 0<=d<2**t
                assert (d+2**t*(y//S))%base**u==0
                seen.add(d)
                counts[y//S%base**u]+=1
            assert len(seen)==2**t
            mn=0 if len(counts)<base**u else min(counts.values())
            assert max(counts.values())-mn<=1
            cases+=1
            terms+=len(seen)
    return cases,terms


def digit_vector(x,base):
    counts=[0]*base
    place=1
    while x:
        x,d=divmod(x,base)
        counts[d]+=1
        place*=base
    return counts,place


def high_interval(n,z,bases):
    # Intersect leading-word intervals by integers alone.
    powers={b:1 for b in bases}
    for j in range(6*n,6*n+5000):
        lo,hi=z<<j,(z+1)<<j
        for b in bases:
            while z*powers[b]*b<hi:
                powers[b]*=b
            lo=max(lo,z*powers[b])
            hi=min(hi,(z+1)*powers[b])
        if hi-lo>=2**(j-3):
            return lo,hi
    raise AssertionError('no simultaneous prefix among the example intervals')


def example(n,j,T):
    rng=Random(33+n)
    bases=(2,3,5,10)
    z=2
    M=lcm(*(digit_vector(z,b)[1] for b in bases))
    l=valuation(M,2)
    x0,step,point=progression(n,j,M,z)
    L,U=high_interval(n,z,bases)
    p=rng.randrange((L-x0+step-1)//step,(U-x0+step-1)//step)
    x,v=point(p)
    assert L<=x<U
    y0=1+3**n*v
    assert advance(x,l+j)==1+2**n*v
    assert advance(x,l+j+n)==y0
    balance=0
    current=x
    checkpoints=[0]
    table=[0]
    for t in range(l+j+n+2*T):
        e=current%2
        if l<=t<l+j:assert e==0
        if l+j<=t<l+j+n:assert e==1
        balance+=2-3*e
        current=H(current)
        if e==1 and current%2==0:
            checkpoints.append(t+1)
        # A concrete lower-bounded edge score is the binary weight.
        table.append(bin(current).count('1')-bin(x).count('1')-balance)
    assert current==advance(y0,2*T)
    crossings=[u for u in checkpoints if l+j+n+T<u<=l+j+n+2*T]
    assert len(crossings)*16>=T
    stop=crossings[0]
    y=advance(x,stop)
    assert y%2==0 and table[stop]>stop//2
    stats=[]
    for b in bases:
        sx,px=digit_vector(x,b)
        sy,_=digit_vector(y,b)
        _,pz=digit_vector(z,b)
        assert x//(px//pz)==z and x%pz==z
        mx=max(abs(b*c-sum(sx))*1000//(b*sum(sx)) for c in sx)
        my=max(abs(b*c-sum(sy))*1000//(b*sum(sy)) for c in sy)
        stats.append((b,mx,my))
    # Find indices satisfying (4) with epsilon=1/2 simultaneously
    # for one through three steps, in either clock.
    def violations(clock):
        return sum(all(2*(table[t]-table[r])>t-r for t in clock[i+1:i+4])
                   for i,r in enumerate(clock[:-3]))
    ordinary=violations(list(range(len(table))))
    paired=violations(checkpoints)
    assert ordinary and paired
    return x.bit_length(),y.bit_length(),len(crossings),stats,(ordinary,paired)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    print('Binary periods (cases, residues)',low_binary_periods())
    print('Ternary windows (cases, residues)',low_ternary_windows())
    print('Example fields: endpoint bit lengths, available pair endings,')
    print('max digit-frequency error in thousandths rounded down (base,x,y),')
    print('simultaneous 1-to-3-step violations (ordinary,paired).')
    for n,j,T in [(256,2,48),(1024,3,96),(4096,4,192)]:
        print(n,example(n,j,T))
