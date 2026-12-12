"""Finite identity tests for scales.md, independent of any cutoff."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from random import Random

rho=F(2,3)

def weight(w):
    val=0
    for j,a in enumerate(w):
        val=3*val+(a<<j)
    return F(val,3**len(w))

def verify_description(segments,M):
    """Segments are literal tuples or (distance, length) lists."""
    word=[]
    records=[]
    cost=0
    for desc in segments:
        i=len(word)
        if isinstance(desc,tuple):
            d=0
            length=len(desc)
            cost+=length
            word.extend(desc)
        else:
            d,length=desc
            assert 1<=d<=i
            for j in range(length):
                word.append(word[-d])
        records.append((i,length,d))
    N=len(word)
    assert sum(bool(d) for _,_,d in records)<=M and len(records)<=2*M+1
    kinds={}
    start={N}
    exponents=[N]
    charged=cost
    Q=F(1)
    raw_lengths={}
    for i,length,d in records:
        start.add(i)
        exponents.append(i)
        if not d:
            kinds[i]=0
            raw_lengths[i]=length
        else:
            exponents.append(d)
            if length>d and 100*M*d<N:
                kinds[i]=1
                Q*=1-rho**d
                raw_lengths[i]=d
                charged+=d
            else:
                kinds[i]=2
                start.add(i-d)
    assert Q>=F(1,3**M) and Q.numerator%2 and Q.denominator%2
    assert 100*charged<=100*cost+N and len(start)<=3*M+2
    terminals=defaultdict(set)
    visits=[0,0,0]
    @lru_cache(None)
    def total(t):
        if not t:return F(0)
        i,length,d=next(row for row in records if row[0]<t<=row[0]+row[1])
        kind=kinds[i]
        visits[kind]+=1
        a=total(i)
        if kind==0:
            terminals[i].add(t-i)
            a+=rho**i*weight(word[i:t])
        elif kind==1:
            s,u=divmod(t-i,d)
            exponents.append(s*d)
            terminals[i].add(u)
            a+=rho**i*((1-rho**(s*d))/(1-rho**d)*weight(word[i:i+d])
                         +rho**(s*d)*weight(word[i:i+u]))
        else:
            s=(t-i+d-1)//d
            assert 1<=s<=100*M
            a=((1-rho**(s*d))/(1-rho**d)*(a-rho**d*total(i-d))
                   +rho**(s*d)*total(t-s*d))
        assert a==weight(word[:t])
        return a
    for t in sorted(start):
        total(t)
    assert visits[0]+visits[1]<=len(start)
    pieces=[]
    for i,l in raw_lengths.items():
        cuts=sorted(terminals[i]|{0,l})
        for a,b in zip(cuts,cuts[1:]):
            pieces.append((i+a,b-a))
            exponents.append(a)
        for s in cuts:
            accum=sum(rho**(j-i)*weight(word[j:j+t]) for j,t in pieces if i<=j<i+s)
            assert accum==weight(word[i:i+s])
    assert sum(l for _,l in pieces)==charged
    assert len(pieces)<=5*M+3
    assert len(exponents)<=20*(M+1) and 0<=min(exponents)<=max(exponents)<=N
    return visits

def test_partition():
    rng=Random(135)
    totals=[0,0,0]
    for trial in range(120):
        l=rng.randrange(1,20)
        stack=[tuple(rng.randrange(2) for _ in range(l))]
        n=l
        M=8
        for t in range(M):
            if t==3 and trial%8==0:
                d=1
                s=1000+trial
            else:
                d=rng.randint(1,n)
                s=rng.randint(1,35)
            stack.append([d,s])
            n+=s
            if rng.randrange(2):
                l=rng.randint(1,8)
                stack.append(tuple(rng.randrange(2) for _ in range(l)))
                n+=l
        totals=[a+b for a,b in zip(totals,verify_description(stack,M))]
    assert min(totals)>0
    print("120 descriptions, prefix evaluations by literal, periodic, ordinary",totals)

def test_constants():
    assert 3**5<2**8
    ratio=F(11,10)*(F(8,5)*F(26,100)+F(1,10))-1+F(1,11)+F(1,16)
    assert ratio<=-F(1,4)
    assert -F(1,8)+F(3,64)<=-F(1,16)
    assert 100*180*81000<2**31
    assert 6*182*(125+12)<2**18
    print("Upper bound in (15) in units of r' N",ratio)

def test_seed_separation():
    n=0
    for seed in range(2,258):
        x=seed
        w=[]
        for j in range(128):
            w.append(x%2)
            x=3*x//2
            if j+1 in (8,16,32,64,128):
                y=seed-weight(w)
                assert y==x*rho**(j+1) and y>=F(seed,2)
                assert y.numerator%(1<<(j+1))==0 and y.denominator%2
                n+=1
    print("Seed and prefix checks of (4)",n)

def main():
    if not __debug__:raise RuntimeError("Keep assertions enabled")
    test_partition()
    test_constants()
    test_seed_separation()
    print("Passed finite checks only")

if __name__=="__main__":
    main()
