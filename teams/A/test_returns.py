#!/usr/bin/env python3
"""Arithmetic checks for returns.md. All comparisons are integral."""
from collections import Counter
from itertools import product
from math import gcd
from random import Random

if not __debug__:
    raise SystemExit('Run without -O')


def oriented(letter, z):
    return z if letter == 'A' else z[::-1]


def step(z, letter, affine=True):
    x,y = z
    if letter == 'A':
        return x-y, 3*y
    assert letter == 'B'
    return 3*x, y-x+int(affine)


def walk(z, word, affine=True):
    for letter in word:
        z = step(z, letter, affine)
    return z


def normal(word):
    """The input coordinates are ordered as for an A run before word."""
    assert not word or word[0] == 'B'
    # The scaled inverse is the adjugate of the forward product.
    a,c = walk((1,0), word, False)
    b,d = walk((0,1), word, False)
    assert a*d-b*c == 3**len(word)
    s,t = (d,-c) if word.endswith('B') else (-b,a)
    assert s+t <= 3**len(word) and s >= 0 and t > 0
    g = 2*s+t
    while g % 3 == 0:
        g //= 3
    return s,t,g


def normals():
    types = set()
    count = 0
    for n in range(14):
        for tail in product('AB',repeat=max(n-1,0)):
            w = 'B'+''.join(tail) if n else ''
            s,t,g = normal(w)
            x,y = (1,1) if n else (0,1)
            for op in w[-2::-1]:
                x,y = (3*x+y,y) if op=='A' else (x,x+3*y)
                assert x%3 == y%3 == 1 and gcd(x,y) == 1
                assert ((x%4 == y%4 and x%2 == 1) or (x%4 == 0 and y%2 == 1)
                        or (y%4 == 0 and x%2 == 1))
            assert (x,y) == (s,t)
            assert t%3 == 1 and g%4 and gcd(g,t) in (1,2)
            assert (g==1) == (n<=1) and (g==2) == (n==2)
            if n <= 7:
                types.add((g,t))
            count += 1
    print('Inverse products and mod 3, mod 4 restrictions:', count)
    return types


def relations(types):
    # Test the exact integer equality with every possible intervening
    # product from this finite set. Include the last G only once.
    tt = {t for _,t in types}
    gg = {g for g,_ in types}
    inside = {1}
    edges = set()
    count = hits = lookups = 0
    for length in range(1,6):
        for start,(g,end) in product(tt, types):
            count += len(inside)
            lookups += 1
            x,rem = divmod(2**length*end, start*g)
            if rem or x not in inside:
                continue
            hits += 1
            edges.add((start, end))
            assert start != 1 and end in (1,4) and g in (1,2)
            if start == end == 4:
                assert x*g == 2**length
        if length < 5:
            inside = {x*g for x in inside for g in gg}
    # Check that the product itself forces all factors to be two.
    for length in range(1,6):
        for factors in product(sorted(g for g in gg if g <= 2**length),repeat=length):
            result = 1
            for g in factors:
                result *= g
            if result == 2**length:
                assert set(factors) == {2}
    assert (4,1) in edges and (4,4) in edges
    paths = [list(e) for e in edges]
    for _ in range(3):
        paths = [path+[u] for path in paths for t,u in edges if path[-1] == t]
    assert paths and all(p[1:4] == [4,4,4] for p in paths)
    print('Candidate products, relation lookups, equalities, four-edge chains:',
          count, lookups, hits, len(paths))


def drift():
    count = 0
    # In both orientations compare one letter at a time. No branch
    # hypotheses are needed for the lower congruences.
    for d in range(1,10):
        mod = 3**d
        for (x,y),a,b in product(((1,2),(13,4),(-35,9),(10**40+1,2**70)),
                                 (d,d+1,d+7),(d,d+2,d+11)):
            X,Y = walk((x,y),'A'*a+'BA'+'B'*b+'AB')
            assert (2*X+Y-(2*x+y)+2*(b+2)) % mod == 0
            assert (4*X+3*Y-3) % mod == 0
            X,Y = walk((x,y),'B'*b+'AB'+'A'*a+'BA')
            assert (2*Y+X-(2*y+x)-2*(b+2)) % mod == 0
            assert (4*Y+3*X-9) % mod == 0
            count += 2
    print('Independent checks of both signs of the drift:', count)


def ceiling_log3(n):
    z,k = 1,0
    while z < n:
        z *= 3
        k += 1
    return k


def separations():
    # Synthetic run lengths in the scale regime of the contradiction.
    # Check exponents without ever expanding 3**s.
    rand = Random(125)
    total = 0
    for R in (11, 14, 17, 23, 36, 64):
        s = 11**(R+6)
        for _ in range(150):
            F = rand.randrange(2,10**10)
            r0 = s-ceiling_log3(3*F)
            base = 10+R+ceiling_log3(s+1)+ceiling_log3(3*F)
            assert 10*11**R*base <= s
            lengths = [r0]*6 + [rand.choice((1, rand.randrange(1,base),
                       rand.randrange(1,s), 5**rand.randrange(R))) for _ in range(R-6)]
            W = 0
            for v in sorted(lengths):
                if v >= 10*(base+W):
                    break
                W += v
            d = 10*(base+W)
            assert d <= r0 and d <= s
            assert 3**base >= W+s+2*R+1
            assert 5*R+3*W-d <= -2 and 3*R+3*W+base-s <= -2
            assert R*(s+2*R+2) < 3**base
            total += 1
    print('Synthetic lists for scale separation and error bounds:', total)


def runs(x,y,limit):
    rows = []
    while len(rows) < limit and y-x not in (0,1):
        op = 'A' if x > y else 'B'
        start = (2*x+1,2*y)
        h,p = oriented(op, start)
        n = 0
        while (x>y if op=='A' else y>x+1):
            x,y = (x-y,3*y) if op=='A' else (3*x+1,y-x)
            n += 1
        end = (2*x+1,2*y)
        assert oriented(op,end) == (h-(3**n-1)//2*p + n*(op=='B'), 3**n*p)
        assert sum(start) < sum(end) < 4*sum(start)
        assert sum(end) <= 2*3**n*p+1
        rows.append((op,h,p,n))
    return rows


def transfers():
    checks = count = visits = 0
    for x,y in product(range(1,19),repeat=2):
        rows = runs(x,y,60)
        count += len(rows)
        visits = max(visits,max(Counter((op,p) for op,h,p,n in rows).values(),default=0))
        for d in (1,2,4,6):
            indices = [i for i,row in enumerate(rows) if row[-1]>=d]
            for i,j in zip(indices,indices[1:]):
                op,h,p,n = rows[i]
                _,H,P,_ = rows[j]
                w = ''.join(('A' if q==op else 'B')*r for q,_,_,r in rows[i+1:j])
                s,t,g = normal(w)
                m = 3**len(w)
                assert abs(t*H-3**n*m*p) <= m*(P+len(w))
                assert abs(2*m*h-(2*s+t)*H) <= m*(2*(P+len(w))+p+2*n)
                checks += 1
    assert visits >= 3
    print('Actual maximal runs, adjacent transfers, most equal starts in sample:',
          count, checks, visits)


def shadowing():
    count = 0
    for v,p in product(product(range(1,9), repeat=2), ((2,1),(1,4))):
        t = 12
        scale = 3**(2*t)
        a,b = v
        x,y = a*scale+p[0],b*scale+p[1]
        for j in range(t):
            assert max(abs(x-scale*a), abs(y-scale*b)) <= 5*3**j
            if a == b:
                break
            assert (x>y) == (a>b) and (y>x+1) == (b>a)
            x,y = (x-y,3*y) if x>y else (3*x+1,y-x)
            a,b = (a-b,3*b) if a>b else (3*a,b-a)
            count += 1
    print('Strict branches shadowing an integral direction:', count)


if __name__ == '__main__':
    relations(normals())
    drift()
    separations()
    transfers()
    shadowing()
