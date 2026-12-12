#!/usr/bin/env python3
"""Exact rational checks of all logarithmic inequalities in horizon.md.

No floating point and no third-party packages. Run using python3 check_horizon.py.
"""
from fractions import Fraction as Q


def ln12(z):
    # ln z = 2 atanh((z-1)/(z+1)), 1 <= z <= 2.
    assert 1 <= z <= 2
    t = (z - 1) / (z + 1)
    # First omitted power is 41. Bound by a geometric series.
    s = 2 * sum(t ** j / j for j in range(1, 41, 2))
    return s, s + 2 * t ** 41 / (41 * (1 - t * t))


def log2q(x):
    x = Q(x)
    assert x > 0
    j = 0
    while x < 1:
        x *= 2
        j -= 1
    while x > 2:
        x /= 2
        j += 1
    u, v = ln12(x)
    c, d = ln12(Q(2))
    return j + u/d, j + v/c


def entropy_upper(x):
    assert 0 < x < 1
    return -x * log2q(x)[0] - (1-x) * log2q(1-x)[0]


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    s = Q(499, 1000)
    assert entropy_upper((1+s)/3) < 1 - Q(3, 10**7)
    b = log2q(3)[1]
    assert b < Q(8, 5)
    assert entropy_upper((1 - s/Q(9,10))/3) < Q(61,100)
    print("Low credit and short windows passed.")
    # Numerators for endpoints, proportion of kept coordinates,
    # upper bound on bad-word exponent, lower bound on collision exponent.
    rows = [
        (900, 1020, 1, 2, 6720, 7070),
        (1020, 1115, 2, 5, 7690, 8240),
        (1115, 1200, 1, 3, 8540, 8920),
        (1200, 1290, 1, 4, 9430, 9570),
        (1290, 1324, 1, 5, 9760, 9820),
        (1324, 1340, 1, 6, 9916, 9926),
    ]
    for a0, a1, kept, blocks, bad, good in rows:
        lo, hi = Q(a0, 1000), Q(a1, 1000)
        theta = Q(kept, blocks)
        assert lo - b*(1-theta) > Q(3,1000)
        assert hi * entropy_upper((1-s/hi)/3) < Q(bad, 10000)
        # In the fractional row, 2^(1-1/theta)=1/sqrt(8) < 354/1000.
        if kept == 1:
            a = Q(1, 2 ** (blocks-1))
        else:
            assert theta == Q(2,5)
            a = Q(354, 1000)
            assert 8*a*a > 1
        assert 1-theta*log2q(1+a)[1] > Q(good, 10000)
        assert good - bad >= 10
        print(f"Interval [{lo}, {hi}] passed with theta={theta}")
    print("All rational certificate checks passed.")


if __name__ == "__main__":
    main()
