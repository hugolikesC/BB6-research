"""Construct integer bounds excluding the middle range in PACKING.md.

The only search heuristic here chooses integer potentials for a finite sum.
The inequality is directly checked for each potential found, and the output
can be checked again by audit32.py without running the search algorithm.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError('Run without Python optimization so assertions are active.')


@lru_cache(None)
def tail(n, k):
    return sum(comb(n, i) for i in range(max(0, k), n+1))


def inverse_L(z, w):
    return (1+3*z)/4, (3*w+max(4+12*z, 2+18*z))/4


@lru_cache(None)
def leading_L(run):
    """Upper bounds on the direction and relative spread before L^run R."""
    z, w = Fraction(1,4), Fraction(5)
    for _ in range(run):
        z, w = inverse_L(z, w)
    return z, w


def large():
    """The analytical bound in PACKING.md for 52 <= n <= 300."""
    for n in range(52, 301):
        for k in range(n+1):
            m = 1 if k == 0 else 2*3**(k-1)
            if 19*m*tail(n,k) <= 4**n:
                continue
            for j in range(21):
                w = leading_L(j)[1] if j < 20 else Fraction(20)
                h = min(tail(n,k), tail(n,k+1)+tail(n-j,k-j))
                assert 3*h*m*(Fraction(4,3)+w/4) <= 4**n, (n,k,j)
    print('Leading L runs exclude n = 52 through 300.')


@lru_cache(None)
def penalties(k, starts_L):
    """Coefficients of the optimistic penalty polynomial for k L letters."""
    if k == 0:
        return (1,)
    if k == 1:
        return (1,1)
    if starts_L and k == 2:
        return (1,2,1,1)
    prev = penalties(k-1, starts_L)
    row = [0]*(len(prev)+3)
    for j, count in enumerate(prev):
        for delta in (0,1,3):
            row[j+delta] += count
    return tuple(row)


@lru_cache(None)
def capacity(k, starts_L):
    return sum(penalties(k, starts_L))


@lru_cache(8000)
def loss(k, starts_L, d, N):
    """Penalty of the N cheapest slots with multiplicity d."""
    total = 0
    for j, count in enumerate(penalties(k, starts_L)):
        taken = min(N, count*d)
        total += j*taken
        N -= taken
        if not N:
            return total
    raise ValueError('Infeasible slot request')


@lru_cache(None)
def prefix_bounds(n):
    """Weights, first letters and spread bounds of all short prefixes."""
    r = n if n <= 11 else 7
    result = []
    for word in product((0,1), repeat=r):
        # No cyclic direction word can have n+1 consecutive L letters.
        z, w = leading_L(n-r if all(word) else n)
        for symbol in reversed(word):
            z, w = inverse_L(z,w) if symbol else (z/4,w/4)
        result.append((sum(word),word[0],w))
    return r, result


def histogram(n, hi):
    """Counts indexed by (number of L, first letter, offset multiplicity)."""
    r, data = prefix_bounds(n)
    prefixes = Counter()
    for k, b, w in data:
        d = 1+int(hi*w/4**(n+1))
        prefixes[k,b,d] += 1
    hist = Counter()
    for (k,b,d), count in prefixes.items():
        for j in range(n-r+1):
            hist[k+j,b,d] += count*comb(n-r,j)
    assert sum(hist.values()) == 2**n
    return hist


def potentials(n, N, D, groups, unit):
    """Find potentials and evaluate them. Optimality is unnecessary.

    A group is (k, first letter, d, count, minimum allowed successor d).
    The extra slot at index zero is unused. Each round adds an integer to
    the suffix of the potential vector above a cut. Find the change by a
    weighted median of breakpoints of the piecewise linear bound.
    """
    phi = [0]*(D+1)
    scores = {}
    for k,b,v,count,f in groups:
        if (k,b) not in scores:
            scores[k,b] = {d: (1 if unit else 3*n*N-loss(k,b,d,N))
                           for d in range(f,D+1)}
    for _ in range(2):
        for cut in range(1,D):
            parts = {}
            for item, scores_d in scores.items():
                low = [s-phi[d] for d,s in scores_d.items() if d <= cut]
                high = [s-phi[d] for d,s in scores_d.items() if d > cut]
                parts[item] = (max(low) if low else None, max(high))
            points = Counter()
            target = 0
            for k,b,v,count,f in groups:
                low, high = parts[k,b]
                high += phi[v]
                if low is not None:
                    low += phi[v]
                if v > cut:
                    if low is not None:
                        points[max(0,high)-low] += count
                else:
                    points[high-(max(0,low) if low is not None else 0)] += count
                    target += count
            if not target:
                continue
            for delta in sorted(points):
                target -= points[delta]
                if target <= 0:
                    break
            for i in range(cut+1,D+1):
                phi[i] += delta

    # Use the resulting potential only through this inequality.
    adjusted = {item: max(s-phi[d] for d,s in scores_d.items())
                for item,scores_d in scores.items()}
    bound = sum(count*max(0,phi[v]+adjusted[k,b]) for k,b,v,count,f in groups)
    return bound, phi[1:]


def interval(n, lo, hi):
    """Cover lo < q <= hi, or return None to request finer subdivision."""
    hist = histogram(n,hi)
    D = max(v for k,b,v in hist)
    thresholds = {capacity(k,b)*d for k,b,v in hist for d in range(1,D+1)}
    witnesses = {}
    min_k = n
    for N in sorted(thresholds, reverse=True):
        while min_k and capacity(min_k-1,0)*D >= N:
            min_k -= 1
        if tail(n,min_k) <= 24 or 3*tail(n,min_k)*N <= lo:
            continue
        groups = [(k,b,v,count,(N+capacity(k,b)-1)//capacity(k,b))
                  for (k,b,v),count in hist.items() if capacity(k,b)*D >= N]
        # Unit potentials of value 0 or 1 are often enough.
        h = sum(count for k,b,v,count,f in groups)
        arg = D
        for cut in range(1,D):
            h1 = sum(count*((v>cut)+(f<=cut)) for k,b,v,count,f in groups)
            if h1 < h:
                h, arg = h1, cut
        if h <= 24 or 3*N*h <= lo:
            if arg != D:
                witnesses[N] = ['h',*[int(i>arg) for i in range(1,D+1)]]
            continue
        total, phi = potentials(n,N,D,groups,False)
        if total <= n*lo:
            witnesses[N] = ['g',*phi]
            continue
        h, phi = potentials(n,N,D,groups,True)
        if h <= 24 or 3*N*h <= lo:
            witnesses[N] = ['h',*phi]
            continue
        return None
    return witnesses


def split(n, lo, hi, depth=0):
    witnesses = interval(n,lo,hi)
    if witnesses is not None:
        yield [lo,hi,witnesses]
        return
    if depth >= 16 or hi <= lo+1:
        raise ValueError(('Need a better bound',n,lo,hi))
    mid = (lo+hi)//2
    yield from split(n,lo,mid,depth+1)
    yield from split(n,mid,hi,depth+1)


def main(filename):
    large()
    result = {}
    for n in range(9,52):
        result[n] = list(split(n,3*4**(n-1),3*4**n))
        print(n, 'intervals', len(result[n]), 'potentials',
              sum(len(x[2]) for x in result[n]), flush=True)
    Path(filename).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('Integer potentials constructed for n = 9 through 51.')


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv)>1 else '.build/pack32.json')
