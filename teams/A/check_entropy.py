#!/usr/bin/env python3
"""Exact lower bounds for the recursive entropy proof and for overlap.md.

Only the choice of a cut uses a search. Every cut included in a bound
is checked in the necessary direction, regardless of the search strategy.
The number-theoretic projection is a separate mathematical hypothesis.
"""
from fractions import Fraction as Q
from functools import lru_cache

from check_bounds import F_lo, entropy_hi, log_hi, log_lo

if not __debug__:
    raise SystemExit('Run without -O')

BETA = Q('1.584963')
S = Q('.4994')
A = Q('.44')
END = Q('1.72')
G = (125, 124, 123, 120, 115, 109, 102, 95, 87, 80, 73, 67, 61, 56, 51, 47, 42, 39)
ROWS = (1892, 2365, 2837, 3308, 3777, 4242, 4702, 5156, 5603, 6041,
        6469, 6884, 7285, 7670, 8036, 8380, 8701, 4149, 8836)
COSTS = tuple(Q(i, 100) for i in G)
TIMES = tuple(Q(i, 20) for i in range(4, 21)) + (END,)
EPS = Q('0.00001')
LOSS = Q('0.000024')
STAGES = 32
INV_LN2 = Q('1.44269')
# A common bound for the finite-size calculations. The qualitative proof
# still has to wait for the projection lemma to take effect.
K = 10**8


def down(x, scale=10**12):
    return Q((x * scale) // 1, scale)


@lru_cache(maxsize=None)
def U_hi(g):
    # g log_2(1 + 2^(-1/g)).
    assert g > 0
    return (1+g)*(1-F_lo(g/(1+g)))


def overlap():
    """Independently verify the four displayed strict comparisons."""
    eps = Q('0.000001')
    a, w, u = map(Q, ('.366', '.388', '.0425'))

    def f(left, right):
        theta = 1 + left - right/BETA + eps
        assert 0 < theta < 1
        return F_lo(theta) - eps

    g = Q(1, 2)
    simple = [S + 3*g*f(0, t) - t*(1+3*U_hi(g)) for t in (S, Q(1))]
    pref = sum(u*f(0, Q(i, 20)) - U_hi(w+(21-i)*u)/20 for i in range(1, 21))
    mixed = [
        S - t + 3*(w*(f(0, a)+f(a, t)) + pref - (t-1)*U_hi(w))
        for t in (Q(1), Q('1.645'))
    ]
    lower = [449024, 303425, 221265, 152]
    assert all(10**6*x > y for x, y in zip(simple+mixed, lower))
    print('Overlap review, strict credit bounds in millionths:', *lower)


def info(d):
    """Truncated even series for the information of a revealed bit."""
    assert 0 <= d <= Q(1, 2)
    return INV_LN2*sum((1-2*d)**i/(2*i*(2*i-1)) for i in range(1, 7))


def one_stage(r, tau, following, next_bound):
    """Return a certified lower bound in units of the original length."""
    size = r/tau
    assert 0 < r <= tau < 1 and size > following >= 0
    baseline = size*F_lo(1-tau)
    if not following:
        return down(baseline)
    best = baseline
    denom = 1 << 21
    lo, hi = 1, denom//2
    while lo <= hi:
        j = (lo+hi)//2
        d = Q(j, denom)
        # G(tau, x) is increasing to the right of d only in this case.
        if (1-tau)*log_hi((1-d)/d) > tau:
            lo = j+1
            continue
        high_disagreement = size + r*d - (size-r)*entropy_hi(d)
        reveal = next_bound + (size-following)*info(d)
        best = max(best, min(high_disagreement, reveal))
        if high_disagreement < reveal:
            lo = j+1
        else:
            hi = j-1
    return down(best)


def bound(left, right):
    """One lower bound before deducting entropy defect and integer errors."""
    r = right/BETA-left-EPS
    assert 0 <= left < right <= 2 and 0 < r < 1
    assert log_hi(3)*(r+left) + Q(1, K) + Q(1, 80000) < right
    ans = following = Q(0)
    for i in range(STAGES, -1, -1):
        tau = r + (1-r)*i/(2*STAGES)
        ans = one_stage(r, tau, following, ans)
        following = r/tau
    assert following == 1
    return ans


def longer():
    assert len(TIMES) == len(COSTS) == 18
    assert all(x <= y for x, y in zip(TIMES, TIMES[1:]))
    assert all(x >= y for x, y in zip(COSTS, COSTS[1:]))
    assert TIMES[-2] == 1 and TIMES[-1] == END and A < 1
    assert Q(2*STAGES+3, 2*K) + 2*EPS < LOSS
    assert Q('1.721') - END + Q(1, K) < Q('.00115')
    terms = [(0, t) for t in TIMES[:-1]] + [(0, A), (A, END)]
    certified = [bound(x, y) for x, y in terms]
    assert len(ROWS) == len(certified) == 19
    assert all(0 < row < 10000*x for row,x in zip(ROWS, certified))
    print('Recursive entropy lower bounds in ten-thousandths:', *ROWS)
    usable = [Q(x, 10000)-LOSS for x in ROWS]
    g = COSTS[-1]
    assert 1/g < 3 and 1 + 3*g*log_lo(Q(9, 8)) > 3*g
    short = S - 1 + 3*(g*usable[-3] - U_hi(g))
    weights = [a-b for a,b in zip(COSTS, COSTS[1:])] + [g, g]
    assert len(weights) == len(usable) and min(weights) > 0
    assert sum(weights) == Q('1.64')
    total = sum(w*v for w,v in zip(weights, usable))
    penalty = sum((b-a)*U_hi(h) for a,b,h in zip((0,)+TIMES, TIMES, COSTS))
    long = S - END + 3*(total - penalty)
    print('Credit lower bounds in millionths:', int(short*10**6), int(long*10**6))
    assert total == Q('.99874964') and penalty < Q('.5914995')
    assert S - END + 3*(total-Q('.5914995')) > Q('.00115')
    assert short > Q('.25368') and long > Q('.00115')


def scales():
    """Explicit constants for at most 35 discarded intervals and D <= k."""
    slack, grid, inverse = Q(1, 80000), 20*10**6, 2*10**8
    dim = STAGES + 4
    assert dim == 36
    assert Q(dim+2, K) < slack
    for r in range(2, dim+1):
        avg = (Q(dim+2, K) - slack + Q(3*(r-1), grid))/r
        assert avg < -Q(30, inverse)
        assert 30*K > inverse*log_hi(r)
        assert 6*r < 2**8 and inverse*8 < 2**31
        assert 6*r*inverse < 2**36
    # The initial blocks below K, then at most 32 blocks per interval.
    count = sum((20*grid+1)**(3*(r-1))*10**5*2**(2*r)*r**10*inverse**2*36
                for r in range(2, dim+1))
    assert K < 2**27 and 27 + 32*count < 10**970
    assert log_hi(4*K) < (EPS-Q(1, 10**7))*K
    print('35-interval projection, exceptional dyadic blocks < 10^970')


def main():
    assert log_hi(3) < BETA and log_lo(3) > Q('1.58')
    assert entropy_hi((1+S)/3) < 1-Q(11, 10**8)
    # log(1+x) <= x. No transcendental constants enter the checker.
    assert INV_LN2 < 2**20*log_lo(1+Q(1, 2**20))
    overlap()
    longer()
    scales()


if __name__ == '__main__':
    main()
