"""Outward rounded integer bounds and a finite separation proof.

All returned logs are in base phi. No float or Decimal. Read RESULT.md
for why the small set of inhomogeneous linear forms here suffices.
"""

from math import isqrt
from functools import lru_cache

BITS = 2048
P = 1 << BITS
U = P << 64             # internal scale
N = 1 << 840            # exclusive upper bound on exponents
GAP = P >> 900

def ceildiv(a, b):
    return -(-a // b)

@lru_cache(None)
def reduced_log(a, b):
    """Enclose U ln(a/b) given 1 <= a/b <= 2, by the atanh series."""
    assert 0 < b <= a <= 2*b
    d = a+b
    z = (a-b)*U
    lo, hi = z//d, ceildiv(z, d)
    l2, h2 = lo*lo//U, ceildiv(hi*hi, U)
    left = right = 0
    for k in range(800):
        left += (2*lo)//(2*k+1)
        right += ceildiv(2*hi, 2*k+1)
        lo, hi = lo*l2//U, ceildiv(hi*h2, U)
    # z <= 1/3, so the omitted series is below 3*3^(-1601).
    assert 3**1600 > U
    return left, right+1

@lru_cache(None)
def ln_integer(x):
    assert x >= 1
    e = x.bit_length()-1
    a, b = reduced_log(x, 1 << e)
    l, h = reduced_log(2, 1)
    return a + e*l, b + e*h

def logphi(x):
    """Exact floor of P log_phi x for this proof's positive integer inputs."""
    assert x >= 1
    s = isqrt(5*U**2)
    bot = reduced_log(U+s, 2*U)[0]
    top = reduced_log(U+s+1, 2*U)[1]
    a, b = ln_integer(x)
    assert 0 < bot <= top
    assert P*a//top == P*b//bot
    return P*a//top

def floor_sum(count, den, step, base):
    """Sum floor((base + i*step)/den) for 0 <= i < count."""
    ans = 0
    while True:
        k, step = divmod(step, den)
        h, base = divmod(base, den)
        ans += k*(count*(count-1)//2) + h*count
        height, remainder = divmod(count*step+base, den)
        if not height:
            return ans
        count, den, step, base = height, step, den, remainder

def separate(offset, step):
    # Width 2*GAP+1 counts all residues at signed distance <= GAP.
    return (floor_sum(N,P,step,offset+GAP) -
            floor_sum(N,P,step,offset-GAP-1)) == 0

class Bounds:
    def __init__(self, q):
        assert q > (1 << 2900)
        D = {1: 0, 3: logphi(3), 7: logphi(7)}
        self.L = L = logphi(2)
        half5 = logphi(5)//2
        self.C = C = logphi(q) + half5 - 5*P
        self.cut = {}
        for d, z in D.items():
            # lower endpoints for k = 1,2,3,4,5. Only x >= 0 is used.
            if d == 1:
                cuts = [z+P, 0]
            elif d == 3:
                cuts = [z+P, z-P, 0]
            else:
                cuts = [z+P, z-P, z-P-L, z-2*P-half5, 0]
            self.cut[d] = cuts
            assert cuts == sorted(set(cuts), reverse=True)
            for k, low in enumerate(cuts,1):
                assert low+k*P >= d.bit_length()*L
            for shift in (z, z-L):
                assert separate(C+shift, L)
        assert separate(C+D[7]-half5, L)
        self.gate = {d: z-P-L for d, z in D.items()}
        assert self.gate[1] < self.gate[3] < 0 < self.gate[7]
        assert 5*P < D[7]+P < 6*P
