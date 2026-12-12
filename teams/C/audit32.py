"""Independent numerical checker for the inequalities in PACKING.md.

Only the generated potentials and interval endpoints are read. This file
does not import pack32.py, assume optimal potentials or rely on its pruning.
"""
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError('Run without Python optimization so assertions are active.')


def left(x, y, u):
    """Prepend L to upper bounds z <= x/u, W <= y/u."""
    return (u+3*x, 3*y+max(4*u+12*x,2*u+18*x), 4*u)


@lru_cache(None)
def leading(j):
    if j == 0:
        return (1,20,4)
    return left(*leading(j-1))


def big_check():
    # C[n][k] counts n-bit strings with at least k ones.
    C = [[1,0]]
    for n in range(1,301):
        C.append([2**n]+[C[-1][i-1]+C[-1][i] for i in range(1,n+1)]+[0])
    for n in range(52,301):
        for k in range(n+1):
            M = 2*3**(k-1) if k else 1
            # j = 20 covers all leading runs of length at least 20.
            for j in range(21):
                x,y,u = leading(j) if j < 20 else (1,20,1)
                h = min(C[n][k],C[n][k+1]+C[n-j][max(k-j,0)])
                assert (16*u+3*y)*h*M <= 4**(n+1)*u
    print('Leading-run inequalities passed for n = 52 through 300.')


def classes(n, hi):
    """All possible n-windows, grouped by initial data and multiplicity."""
    r = n if n < 12 else 7
    results = Counter()
    for mask in range(1<<r):
        length = n-r if mask == (1<<r)-1 else n
        x,y,u = leading(length)
        for bit in range(r):
            if mask & (1<<bit):
                x,y,u = left(x,y,u)
            else:
                u *= 4
        slots = 1+(hi*y)//(u*4**(n+1))
        ones = bin(mask).count('1')
        initial = mask >> (r-1)
        for extra in range(n-r+1):
            j = ones+extra
            # Kind = number of L letters covered by the initial collision.
            kind = 2 if initial and j >= 2 else min(j,1)
            results[j,kind,slots] += comb(n-r,extra)
    assert sum(results.values()) == 2**n
    return results


def M(j, kind):
    return (1,2,5)[kind]*3**(j-kind)


@lru_cache(None)
def costs(j, kind):
    # Choose the remaining L letters with penalties 1 and 3 by the
    # multinomial formula, then include the initial slot penalties.
    base = ((0,), (0,1), (0,1,1,2,3))[kind]
    rest = j-kind
    hist = Counter()
    for a in range(rest+1):
        for b in range(rest-a+1):
            number = comb(rest,a)*comb(rest-a,b)
            for c in base:
                hist[c+a+3*b] += number
    assert sum(hist.values()) == M(j,kind)
    return sorted(hist.items())


def reward(n,j,kind,d,N):
    total = 0
    for penalty, number in costs(j,kind):
        take = min(N,number*d)
        total += take*(3*n-penalty)
        N -= take
        if N == 0:
            return total
    raise ValueError('capacity exceeded')


def verify(n,lo,hi,data):
    terms = classes(n,hi)
    D = max(d for j,c,d in terms)
    limits = sorted({M(j,c)*d for j,c,_ in terms for d in range(1,D+1)})
    assert set(data) <= {str(N) for N in limits}
    for N in limits:
        mode,*phi = data.get(str(N), ['h']+[0]*D)
        assert mode in ('g','h') and len(phi) == D
        assert all(type(t) is int for t in phi)
        # No guess about the actual permutation. Maximize independently
        # over every possible destination label and over nonparticipation.
        total = 0
        best = {}
        for (j,c,v), count in terms.items():
            if M(j,c)*D < N:
                continue
            if (j,c) not in best:
                first = (N-1)//M(j,c)+1
                if mode=='h':
                    value = 1-min(phi[first-1:])
                else:
                    value = max(reward(n,j,c,d,N)-phi[d-1] for d in range(first,D+1))
                best[j,c] = value
            total += count*max(0,phi[v-1]+best[j,c])
        if mode == 'g':
            assert total <= n*lo, (n,lo,hi,N,total)
        else:
            assert total <= 24 or 3*N*total <= lo, (n,lo,hi,N,total)
    return len(limits)


def main(filename):
    big_check()
    cert = json.loads(Path(filename).read_text())
    assert set(cert)=={str(i) for i in range(9,52)}
    intervals = numbers = potentials = 0
    for n in range(9,52):
        previous = 3*4**(n-1)
        for lo, hi, data in cert[str(n)]:
            assert type(lo) is int and type(hi) is int and previous==lo < hi <= 3*4**n
            numbers += verify(n,lo,hi,data)
            intervals += 1
            potentials += len(data)
            previous = hi
        assert previous == 3*4**n
    print('All integer inequalities passed for n = 9 through 51.')
    print('Intervals',intervals,'thresholds',numbers,'explicit potentials',potentials)


if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else '.build/pack32.json')
