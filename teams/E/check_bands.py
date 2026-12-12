#!/usr/bin/env python3
"""Finite tests of the interval decomposition and sweep count in bands.md."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import gcd
import json

from check_packing import floor_log


def vp(n, p):
    assert n > 0
    if p == 2:
        return (n & -n).bit_length()-1
    h = 0
    while n % p == 0:
        n //= p
        h += 1
    return h


def flog(num, den, B):
    if B == 2:
        return floor_log(num,den)
    k = 0
    while num >= den * B:
        k += 1
        den *= B
    while num < den:
        k -= 1
        num *= B
    return k


def factors(B):
    out = {}
    n = B
    for p in range(2, B+1):
        if n % p == 0:
            out[p] = vp(n,p)
            n //= p**out[p]
            if n == 1:
                break
    return out


def direct(U, B, W, R):
    raw = defaultdict(lambda:defaultdict(list))
    active = set()
    ties = 0
    num,den = U.numerator,U.denominator
    for t in range(R):
        top = flog(2*num,den,B)
        last = None
        count = 0
        for k in range(top-W+1,top+1):
            a, r = num*B**max(-k,0), den*B**max(k,0)
            assert r <= 2*a < B**W*r
            z = (2*a+r)//(2*r)
            distance = abs(a-z*r)*16*B
            if distance >= r:
                ties += distance == r
                active.add((t,k))
                last = None
                continue
            q = Q(z*(2**t)*B**max(k,0), 3**t*B**max(-k,0))
            if q != last:
                assert last is None
                count += 1
            raw[q][t].append(k)
            last = q
        assert count <= 1+sum((t,k) in active for k in range(top-W+1,top+1))
        num *= 3
        den *= 2
    return raw,active,ties


def decode(q, U, B, W, R, primes, raw, active):
    vals = {p:vp(q.numerator,p)-vp(q.denominator,p) for p in {2,3}|set(primes)}
    lo = max(0,-vals[3]) if 3 not in primes else 0
    hi = min(R-1,vals[2]) if 2 not in primes else R-1
    bound = max(2*U/B**W, 16*B*abs(U-q))
    height = {}
    core = {}
    for t in range(R):
        actual = raw.get(t,[])
        if not lo <= t <= hi:
            assert not actual
            continue
        v = vals.copy()
        v[2] -= t
        v[3] += t
        L = bound*Q(3,2)**t
        first = flog(L.numerator,L.denominator,B)+1
        last = min(v[p]//e for p,e in primes.items())
        assert list(range(first,last+1)) == actual
        # A real width of at least one digit is stronger than having a cell.
        is_core = all(Q(B)**v[p] >= (B*L)**e for p,e in primes.items())
        if is_core:
            assert actual
            core[t] = (first,last)
            height[t] = len(actual)
        else:
            assert len(actual) <= 1
    if core:
        end = max(core)
        start = min(core)
        assert len(core) == end-start+1
        if 2 in primes:
            if end < R-1:
                assert max(height.values()) <= 4*len(core)
        elif 3 in primes:
            if start:
                assert max(height.values()) <= 4*len(core)
        else:
            assert start == lo and height[start] == max(height.values())
            if start > 0:
                assert all((start-1,k) in active for k in raw[start])
    return core


def sweep(cores, top, s, m):
    selected = [i for i,c in enumerate(cores) if len(c) >= s]
    J = len(selected)
    alpha = Q(1,128*m)
    mu = Q(1,2*m)
    pairs = Counter()
    intervals = long_gaps = total_gap = 0
    for t,edge in enumerate(top):
        blocks = sorted((*cores[i][t],i) for i in selected if t in cores[i])
        intervals += len(blocks)
        blocks.append((edge+1,edge+1,-1))
        for (_,last,i),(first,_,j) in zip(blocks,blocks[1:]):
            gap = first-last-1
            assert gap >= 0
            total_gap += gap
            pairs[i,j] += 0
            if gap >= alpha*s:
                long_gaps += 1
            else:
                pairs[i,j] += 1
    assert len(pairs) <= 3*J
    assert max(pairs.values(),default=0) <= 3*(1+(alpha*s+2)/mu)
    if s >= 256*m:
        assert 2*long_gaps >= intervals
        assert 2*total_gap >= alpha*s*intervals
    return intervals, long_gaps


def trial(U, B, W, R):
    primes = factors(B)
    m = (B-1).bit_length()
    raw,active,ties = direct(U,B,W,R)
    cores = [decode(q,U,B,W,R,primes,rows,active) for q,rows in raw.items()]
    F = len(active)
    total = sum(map(len,cores))
    core_cells = sum(e-h+1 for c in cores for h,e in c.values())
    assert total <= F+R and W*R-core_cells <= 2*F+R
    if gcd(B,6) == 1:
        assert sum(c[min(c)][1]-c[min(c)][0]+1 for c in cores if c) <= F+W
    top = [flog(2*U.numerator*3**t,U.denominator << t,B) for t in range(R)]
    checks = 0
    for s in (1,2,3,5,10,16):
        P,_ = sweep(cores,top,s,m)
        assert P == sum(len(c) for c in cores if len(c) >= s)
        checks += P
        small = [c for c in cores if 0 < len(c) < s]
        small_cells = sum(e-h+1 for c in small for h,e in c.values())
        if gcd(B,6) == 1:
            assert small_cells <= s*(F+W)
        else:
            assert small_cells <= 2*s*W+4*sum(len(c)**2 for c in small)
    return Counter(strips=1,cells=R*W,active=F,labels=len(raw),ties=ties,
                   nonempty_cores=sum(bool(c) for c in cores),core_cells=core_cells,
                   swept_intervals=checks)


def large_gaps():
    # A genuine subset of labels, with large overlapping lifetimes.
    # The gap lemma holds for any selection of disjoint core intervals.
    U = sum(1 << (1700*j) for j in range(5))
    W, R = 7000, 1300
    top = [floor_log(2*U*3**t,1 << t) for t in range(R)]
    cores = []
    for j in range(5):
        q = sum(1 << (1700*i) for i in range(j,5))
        L = max(Q(2*U,1 << W), Q(32*(U-q)))
        c = {}
        for t in range(R):
            last = vp(q,2)-t
            boundary = floor_log(L.numerator*3**t,L.denominator << t)
            if last >= 1+boundary:
                # Equality of integer endpoints can have real width below 1.
                if L.numerator * 3**t << 1 > L.denominator << (last+t):
                    continue
                c[t] = (boundary+1,last)
                assert c[t][0] <= last <= top[t]
        assert len(c) == max(c)-min(c)+1
        cores.append(c)
    assert sum(len(c) >= 512 for c in cores) >= 3
    return [sweep(cores,top,s,1) for s in (256,512,700,900,1024)]


def constants():
    for m in range(1,101):
        mu,alpha = Q(1,2*m),Q(1,128*m)
        c,delta = alpha/2,Q(1,8192*m)
        assert 8/c == 2048*m and c/(2*delta) == 16
        assert 2**(8+m) >= 256*m and 8+m <= 8192*m
        for s in (256*m,512*m,4096*m):
            assert 9*(1+(alpha*s+2)/mu)*2 <= s
        assert 64/alpha+1 <= 8193*m
    return 100


def main():
    assert __debug__
    sums = Counter()
    for B in (2,3,4,5,6,7,10,12,15,18,20,25,30,35):
        for U in (Q(1),Q(16*B+1,16*B),Q(16*B-1,16*B), Q(2**17,3**9),
                  Q(2**27*5**3,3**6*7),Q(1,11**30),Q(B**36+B**20+1)):
            sums.update(trial(U,B,16,36))
    assert sums["ties"] and sums["nonempty_cores"]
    print(json.dumps({"geometry":dict(sums),"large_intervals_and_long_gaps":large_gaps(),
                      "constant_checks":constants()},indent=2))


if __name__ == "__main__":
    main()
