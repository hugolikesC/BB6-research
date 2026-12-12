#!/usr/bin/env python3
"""Exact symbolic size data for line 295. See SIZE.md for the derivation.

python3 extent.py               # verify numbers and print bit lengths, top bits
python3 extent.py --terms       # also emit the sparse numerator of A
No exponentiation with enormous outputs is attempted.
"""

from collections import defaultdict
from fractions import Fraction
from sys import argv
from source import B, SEED, Source
from bounds import N
from verify import check

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')


class Offsets(Source):
    """Keep the signed constants of each non-batched writer operation."""

    def __init__(self):
        self.g0 = 0
        self.offsets = {}
        super().__init__()

    def put(self, kind, d, constant, correction=0):
        if self.anchor is None:
            self.g0 += d.bit_length()
        else:
            self.offsets[self.i] = (d, constant, correction, self.x)
        super().put(kind, d, constant, correction)


def sparse(s):
    """Return terms representing A in the form 49 A = sum terms[e] * 2^e.

    Each pair at level n has q' = 8q + 2b+a+3x-4 and increments x by 2.
    In k pairs, the additive part is
      ((7*(2b+a+3x-4)+6)*(8^k-1) - 42*k)/49.
    """
    stop = s.runs[-2]
    E = stop.exponent
    terms = defaultdict(int)
    terms[E] += 49*s.anchor
    delta = sum(SEED)+sum(s.prefix)-s.anchor
    assert delta == 768
    e = 0
    for j, r in enumerate(s.runs):
        assert r.exponent == e
        if r == stop:
            break
        if r.pairs:
            prev = s.runs[j-1]
            assert prev.kind == 'return' and prev.level == r.level
            x = s.offsets[prev.index][3]+2
            a, b = B(r.level-1), B(r.level)
            assert 2 <= x <= b and x+2*r.pairs in (b+1,b+2)
            h = 7*(2*b+a+3*x-4)+6
            terms[E-e] += h
            terms[E-e-r.bits] -= h + 42*r.pairs
        else:
            d, h, change, _ = s.offsets[r.index]
            assert r.d == d
            terms[E-e-r.bits] += 49*(h+change)
            delta -= change
        e += r.bits
    assert e == E and abs(delta) < N**2
    terms[0] += 49*delta
    return {k: v for k, v in terms.items() if v}


def sparse_mod(terms, m):
    if m > 1 and (m & (m-1)) == 0:
        units = sum(c << e for e,c in terms.items() if e < m.bit_length()-1)
        return (units*pow(49,-1,m)) % m
    z = sum(c*pow(2, e, 49*m) for e,c in terms.items()) % (49*m)
    assert z % 49 == 0
    return z//49


def fib_mod(n, m):
    a,b = 0,1
    for bit in bin(n)[2:]:
        a,b = (a*(2*b-a))%m, (a*a+b*b)%m
        if bit == '1':
            a,b = b,(a+b)%m
    return a


def length_mod(terms, n, L, g0, m):
    """G, the score bit length and time bit length modulo any positive m."""
    c2 = (fib_mod(n+4, 2*m) - n - 7 - sparse_mod(terms, 2*m) - 2*L) % (2*m)
    assert c2 % 2 == 0
    G = (n-1+L+3*(c2//2)) % m
    return G, (G-g0+3072)%m, (2*(G-g0)+6146)%m


def late_sum_mod(n, bits):
    """Sum after the final up, assuming at least ceil(bits/3) preceding pairs."""
    modulus = 1 << bits
    b = fib_mod(n+2, modulus)-2  # B_(n-1)
    a = fib_mod(n+1, modulus)-2  # B_(n-2)
    return ((9-21*b-14*a)*pow(49,-1,modulus)) % modulus


def score_mod(terms, n, L, bits=2048):
    """The low bits of the score. The last pair-run erases earlier sum bits."""
    assert 1 <= bits <= 10**6    # sufficient here, far below the proved run
    modulus = 1 << bits
    total = late_sum_mod(n,bits)
    length = fib_mod(n+4,modulus)-4-sparse_mod(terms,modulus)-2*L
    b, a = (fib_mod(n+k,modulus)-2 for k in (3,2))
    return (16*total+length-3*b+a+n+n%2+21)%modulus


def leading(lo, hi, bits, take=2048):
    """Take an identical leading block throughout [lo,hi] of given bit length."""
    assert (1 << (bits-1)) <= lo <= hi < (1 << bits)
    assert take % 4 == 0 and bits >= take
    shift = 1 << (bits-take)
    assert lo//shift == hi//shift
    return format(lo//shift, 'x')


def main():
    i, e, n, levels = check(False)
    s = Offsets()
    assert (i,e,levels[-1]) == (s.runs[-2].index, s.runs[-2].exponent, 1199)
    prev = s.runs[-3]
    assert (prev.d, prev.pairs, prev.exponent) == (1, 0, e-1)
    L = i+4
    assert n < N and L < N and 10**250 < e < N
    assert s.e == e+4 and s.i == i+2
    assert s.n == 1199 and s.x == 4 and 4+2*2048 <= B(s.n) < N//4
    assert s.anchor.bit_length() == 3068 and s.g0 < 10000
    terms = sparse(s)
    assert min(terms) >= 0 and max(terms) == e
    assert n % 6 == 4 and sparse_mod(terms,2) == 0
    # Relative error in A vs M=s.anchor*2^e. Check a second bound directly
    # from the sparse expression by triangle inequality.
    error = abs(terms[e]-49*s.anchor) + sum(abs(c) for k,c in terms.items() if k != e)
    assert error*10**6 < 49*s.anchor
    # 1.618 < phi < 1.619 and 1.895 < phi^(y-1) < 1.910.
    assert 1618**2 < 1000*1618+1000**2 and 1619**2 > 1000*1619+1000**2
    assert 1618**1329 > 1895**1000 * 1000**329
    assert 1619**1341 < 1910**1000 * 1000**341
    # 3C/M bounds with room for all Fibonacci rounding and small counts.
    assert 3*(1895000-1000001-100) > 2*1342000
    assert 3*(1910000-999999+100) < 2*1366000
    assert (1 << 100) > 10**12*102
    # Endpoints bounding sigma / 2^(G-g0) and T / 2^(2(G-g0)).
    low, high = s.anchor-2*N, s.anchor+2*N
    sig = leading(16*low,16*high,3072)
    time = leading(Fraction(3200*low**2,3),Fraction(3200*high**2,3),6146)
    assert 2**3068*100 < 134*s.anchor < 137*s.anchor < 2**3069*100
    print('E =',e)
    print('g0 =',s.g0)
    print('A numerator terms =',len(terms),'(denominator 49)')
    print('bit_length(score) = G%+d' % (3072-s.g0))
    print('bit_length(time)  = 2G%+d' % (6146-2*s.g0))
    print('G, score length, time length modulo 10^18 =',length_mod(terms,n,L,s.g0,10**18))
    print('floor(log2(log2(score))) =',e+3068)
    print('floor(log2(log2(time)))  =',e+3069)
    print('score leading 2048 bits = 0x'+sig)
    print('time  leading 2048 bits = 0x'+time)
    print('score low     2048 bits = 0x%0512x' % score_mod(terms,n,L))
    if '--terms' in argv:
        print('# exponent  signed coefficient in 49*A')
        for k in sorted(terms, reverse=True):
            print(k, terms[k])


if __name__ == '__main__':
    main()
