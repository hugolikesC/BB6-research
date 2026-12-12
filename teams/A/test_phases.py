#!/usr/bin/env python3
"""Finite arithmetic probes of the reductions in phase.md. No floating point."""
from fractions import Fraction as Q
from itertools import product
from math import floor, isqrt

if not __debug__:
    raise SystemExit('Run without -O')


def frac(x):
    return x - floor(x)


def sign(x):
    return int(x > 0) - int(x < 0)


def half_order():
    # Include both signs of a half-turn, wraparound at 0 and negative inputs.
    values = [Q(i, 32) for i in range(-32, 65)]
    for x, y in product(values, repeat=2):
        u, v = frac(x), frac(y)
        a, b = u < Q(1, 2), v < Q(1, 2)
        below = a if a != b else frac(x - y) > Q(1, 2)
        assert below == (u < v)
        assert (frac(x - y) == 0) == (u == v)
    print('Pair comparisons including half turns and ties:', len(values)**2)


def boxes():
    # Clear a rational normal's denominators, then use the sign of the
    # fractional part only in boxes whose closure intersects the boundary.
    trials = near = ties = 0
    data = [Q(-3, 2), Q(-1, 5), Q(0), Q(1, 7), Q(1, 2), Q(3, 4), Q(11, 6)]
    for a, b in product(range(-3, 4), repeat=2):
        n = 2 * (abs(a) + abs(b)) + 1
        for x, y in product(data, repeat=2):
            u, v = frac(x), frac(y)
            p = a * floor(n*u) + b * floor(n*v)
            low = Q(p + min(a, 0) + min(b, 0), n)
            high = Q(p + max(a, 0) + max(b, 0), n)
            value = a*u + b*v
            for c in (Q(-1, 3), Q(0), Q(1, 2), value, low, high):
                trials += 1
                if c < low:
                    answer = 1
                elif c > high:
                    answer = -1
                else:
                    near += 1
                    assert abs(value - c) < Q(1, 2)
                    r = frac(a*x + b*y - c)
                    answer = 0 if r == 0 else 1 if r < Q(1, 2) else -1
                ties += int(value == c)
                assert answer == sign(value - c)
    print('Rational box comparisons, boundary boxes, ties:', trials, near, ties)


def quadratic_floor(a, b, d):
    """Exact floor of (a + b*sqrt(2))/d, for integer inputs and d>0."""
    assert d > 0
    t = isqrt(2*b*b)
    return (a + (t if b >= 0 else -t - 1)) // d


def nonnegative(a, b):
    # Compare a + b*sqrt(2) with zero using only signs and squares.
    if b >= 0:
        return a >= 0 or a*a <= 2*b*b
    return a >= 0 and a*a >= 2*b*b


def slopes():
    # Work in Q(sqrt(2)). Compare both coefficients of each reduction.
    n = nested = 0
    for x in (*range(1, 36), 10**80 + 3):
        q = isqrt(2*x*x)
        # floor(sqrt(2)*floor(sqrt(2)*x)) = 2x + floor(-sqrt(2)*{sqrt(2)*x}).
        # The correction is -2 or -1 according as 2x - q*sqrt(2) exceeds 1 or not.
        correction = -2 if (2*x - 1)**2 > 2*q*q else -1
        assert isqrt(2*q*q) == 2*x + correction
        nested += 1
        for d in (1, 2, 3, 7, 16):
            j = x % d
            base = quadratic_floor(0, x, d)
            for u, v in product(range(-4, 5), repeat=2):
                # Direct numerator and the branch formula u*z + v*j/d,
                # where z = {sqrt(2)*x/d}. The irrational term is u*x in both.
                a, b = v*x, u*x
                r = v*j - d*u*base
                assert (a - r) % d == 0
                num = a - d*quadratic_floor(a, b, d)
                assert nonnegative(num, b) and not nonnegative(num - d, b)
                assert num == r - d*quadratic_floor(r, b, d)
                n += 1
    print('Irrational slope reductions and nested floors:', n, nested)


if __name__ == '__main__':
    half_order()
    boxes()
    slopes()
