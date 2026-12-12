#!/usr/bin/env python3
"""Finite counterexample searches for parity arguments. Exact integer arithmetic."""
from itertools import product,combinations
from collections import defaultdict

if not __debug__:
    raise SystemExit('Run without -O')

def orbit(x,n):
    bits=[]
    bal=0
    for _ in range(n):
        bits.append(x%2)
        bal+=2-3*(x%2)
        x+=x//2
    return tuple(bits),x,bal

def poly(c):
    v=0
    for i,x in enumerate(c):
        v=3*v+(x<<i)
    return v

def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))

def bijections():
    for n in range(1,11):
        assert len({orbit(x,n)[0] for x in range(1,2**n+1)})==2**n
        seen=set()
        for c in product((-1,0,1),repeat=n):
            v=poly(c)
            assert abs(v)<=3**n-2**n and v%3**n not in seen
            seen.add(v%3**n)
        assert len(seen)==3**n
    print('Binary and signed bijections through length 10 passed')

def collisions():
    total=conditions=small=zeroD=0
    example=None
    for m in range(1,9):
        X=(2<<m)-1
        for d in (0,(35*m+99)//100):
            n=m+d
            seeds={x:orbit(x,n) for x in range(1,X+1)}
            for r in range(1,(158*m)//100-d+1):
                T=n+r
                bins=defaultdict(list)
                for x,(c,y,b) in seeds.items():
                    assert (3**n)*x==(y<<n)+poly(c) and b==3*c.count(0)-n
                    bins[y%2**r].append(x)
                diff={}
                mass=0
                for group in bins.values():
                    mass+=len(group)**2
                    for x,y in product(group,repeat=2):
                        c=minus(seeds[x][0],seeds[y][0])
                        assert (3**n*(x-y)-poly(c))%2**T==0
                        diff.setdefault(c,(x,y))
                assert mass<=4*sum(2**c[:m].count(0) for c in diff)
                total+=mass
                if d==0:
                    k=5*r//8
                    if 3**k*((4<<m)+2)<2**T:
                        assert len({c[k:] for c in diff})==len(diff)
                # For every pair of differences, compare actual support with
                # the exponential inequality. Small-size failures of the
                # asymptotic statement are expected and recorded, never hidden.
                if m>6:
                    continue
                # A difference is encoded as disjoint +1 and -1 masks.
                # XOR/OR gives exact disagreement positions, even for sign flips.
                records=[(x,y,x-y,poly(c),
                          sum(1<<i for i,v in enumerate(c) if v==1),
                          sum(1<<i for i,v in enumerate(c) if v==-1))
                         for c,(x,y) in diff.items()]
                modulus=1<<T
                pow3=3**n
                bound=1<<(T-m)
                large=(10*r>=9*m and modulus>=4*pow3)
                size=[3**max(d,bin(i).count("1")) for i in range(1<<n)]
                for (x,y,l,p,a,b),(z,w,j,q,f,g) in combinations(records,2):
                    A=(l-j)*pow3
                    U=p-q
                    assert A-U and (A-U)%modulus==0
                    if not A:
                        zeroD+=1
                    if large:
                        assert abs(A)>=modulus//2
                    mask=(a^f)|(b^g)
                    if size[mask]<bound:
                        small+=1
                        if not example or (m,d,r,x,y,z,w)<=example[:-1]:
                            support=tuple(i for i in range(n) if (mask>>i)&1)
                            example=(m,d,r,x,y,z,w,support)
                    conditions+=1
    print('Ordered collisions:',total,'distinct difference comparisons:',conditions,'D=0:',zeroD)
    print('Small collisions violating the all-sizes overclaim:',small)
    print('First witness (m,skip,r,x,y,z,w,support):',example)
    assert small and zeroD and example==(2,0,2,1,1,1,6,(0,))

def invalid_extension():
    # Deleting n-m from the generalized projection bound for arbitrary
    # congruence words fails even with a uniform linear amount of slack.
    for m in range(4,19):
        n=2*m
        for x in range(1,2**n):
            c=minus(orbit(x+1,n)[0],orbit(x,n)[0])
            if not c[-1]:
                continue
            y=x+2**(n-1)
            h=minus(orbit(y+1,n)[0],orbit(y,n)[0])
            assert c[:-1]==h[:-1] and c[-1]==-h[-1]
            assert (3**n-poly(c))%2**n==(3**n-poly(h))%2**n==0
            assert 3**2<2**m
            break
        else:
            raise AssertionError(m)
    print('Invalid unrestricted shift rejected for T=n=2m, m=4..18')

def tails():
    # Class sizes are not exactly fair for arbitrary X. Verify the factor
    # three for all compatible words and all small classes in the stated regime.
    count=0
    for m in range(3,10):
        for d in range(m-1):
            for X in (2**m,2**m+1,3*2**(m-1)+1,2**(m+1)-1):
                words=defaultdict(lambda:defaultdict(int))
                for x in range(1,X+1):
                    words[x%(2**d)][orbit(x,m)[0]]+=1
                for freq in words.values():
                    assert len(freq)==2**(m-d)
                    assert max(freq.values())<=2
                    assert max(freq.values())*2**(m-d)<=3*sum(freq.values())
                    count+=1
    print('Fixed-class frequency tests:',count)

if __name__=='__main__':
    bijections()
    collisions()
    invalid_extension()
    tails()
