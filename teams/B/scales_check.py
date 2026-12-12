#!/usr/bin/env python3
"""Finite checks for scales.md. No test assumes Schlickewei's theorem."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as Q
from random import Random
from runs_check import require, lift, inspect
from collections import Counter


def val2(x):
    def power(n):
        return (n & -n).bit_length()-1
    return power(x.numerator)-power(x.denominator)


def stats(poly):
    if not poly:
        return (float("inf"), None, None)
    lo = min(map(val2, poly.values()))
    supp = [s for s, x in poly.items() if val2(x) == lo]
    return lo, min(supp), max(supp)


def poly(*terms):
    acc = defaultdict(Q)
    for c, s, b in terms:
        for t, v in b.items():
            acc[t+s] += c*v
    return {t: v for t, v in acc.items() if v}


def propagate(prev, cur, a, e, v, d, affine=True):
    """v_i is the minor recurrence gap. a_i is the exponent of the monomial.
    e_i and the power-of-three scalar together supply its actual coefficient.
    """
    polys = [prev, cur]
    for i in range(1, len(a)-1):
        h = Q(1, 2*(2*v[i]-1))
        x, y = polys[-2:]
        polys.append(poly(
            (h*e[i], a[i], y), (h*(6*v[i-1]-1), 0, y),
            (-2*h*e[i-1], a[i-1], x),
            (-h*(d[i] if affine else 0), 0, {0: Q(1)})))
    return polys


def samples():
    rng = Random(468446)
    trials = 0
    for k in range(3, 16):
        for _ in range(50):
            a = [rng.randint(1, 9) for _ in range(k)]
            e = [Q(3)**rng.randint(-2, 3) for _ in range(k)]
            v = [rng.randint(0, 1) for _ in range(k)]
            d = [2*rng.randint(-50, 50) for _ in range(k)]
            x, y = [{t: Q(rng.randrange(1, 300), 2**rng.randrange(8))
                     for t in range(rng.randint(1, 9))} for _ in range(2)]
            if stats(x)[0] < stats(y)[0]:
                x, y = y, x
            h = propagate(x, y, a, e, v, d, False)
            z = propagate(x, y, a, e, v, d)
            for i in range(1, k-1):
                lo, b, t = stats(h[i])
                require(stats(h[i+1]) == (lo-1, b, t+a[i]), "forward support")
                m = sum(a[1:i+1])
                require(all(z[i+1].get(u) == h[i+1].get(u)
                            for u in h[i+1].keys() | z[i+1].keys() if u >= m),
                        "high terms of affine evolution")
            trials += 1
    # A large difference in valuations can defeat simple iteration of the
    # homogeneous valuation rule. The high term is still undisturbed.
    x, y = {0: Q(2**70)}, {1: Q(2**60)}
    a, e, v, d = [3]*10, [Q(1)]*10, [1]*10, [4]*10
    z = propagate(x, y, a, e, v, d)
    require(stats(z[2])[0] == 1 and stats(z[1])[0] == 60, "valuation jump")
    require(1+sum(a[1:-1]) in z[-1], "high term after jump")
    print("polynomial samples", trials, "adversarial valuation jump", 60, "to", 1)


def backwards():
    # Solve the homogeneous equation in the opposite direction. Degrees can
    # be negative here. Multiplication by a monomial only translates support.
    rng = Random(3003)
    trials = 0
    for _ in range(300):
        a = [rng.randrange(1, 11) for _ in range(12)]
        e = [Q(3)**rng.randrange(-3, 4) for _ in range(12)]
        v = [rng.randrange(2) for _ in range(12)]
        y = {0:Q(2), 2:Q(3), 7:Q(5)}
        z = {1:Q(8)}
        for i in range(10, 0, -1):
            h = Q(1, 2*e[i-1])
            x = poly((h*e[i],a[i]-a[i-1],y),
                     (h*(6*v[i-1]-1),-a[i-1],y),
                     (-2*h*(2*v[i]-1),-a[i-1],z))
            lo, b, t = stats(y)
            require(stats(x) == (lo-1, b-a[i-1], t+a[i]-a[i-1]), "backward support")
            z, y = y, x
        trials += 1
    print("backward support checks", 10*trials)


def words():
    # All gap shapes on six long runs. Check the lifted affine data and
    # the leading coefficient of the expanding coordinate at each cut.
    count = checks = 0
    for e, *gaps in product(range(2), repeat=6):
        word = ""
        for i, g in enumerate(gaps+[0]):
            word += "AB"[e]*(i+4)
            if g:
                word += "AB"[1-e]
            else:
                e = 1-e
        for d in (0,1):
            m = inspect(*lift(word, d), word, Counter(), 4)
            require(len(m) == 6, "run count")
            for i in range(1, 5):
                x, E, r, U, Z, P, c = m[i]
                lhs = (3**(r+gaps[i]) - (1-6*gaps[i-1]))*c
                rhs = 2*3**gaps[i-1]*m[i-1][4]+2*(2*gaps[i]-1)*m[i+1][6]
                rhs += 6*gaps[i-1]*(1-E)+2*E*r-2*gaps[i]*(1-E)
                require(lhs == rhs, "run equation")
                checks += 1
            count += 1
        # Symbolic computation for every possible cut, treating each long
        # run or partial long run as a positive integral shift in degree.
        x, y = ({}, {0:Q(1)}) if word[0] == "A" else ({0:Q(1)}, {})
        deg = 0
        from itertools import groupby
        for letter, letters in groupby(word):
            r = len(list(letters))
            major, minor = (x,y) if letter == "A" else (y,x)
            for s in range(1,r+1):
                if r == 1:
                    u,z = poly((1,0,major),(-1,0,minor)),poly((3,0,minor))
                    degree = deg
                else:
                    u,z = poly((1,0,major),(Q(1,2),0,minor),(-Q(1,2),s,minor)),poly((1,s,minor))
                    degree = deg+s
                require(z and max(z) == degree, "leading coefficient at cut")
                checks += 1
            x,y = (u,z) if letter == "A" else (z,u)
            deg = degree
    print("integer paths", count, "run and polynomial cut checks", checks)


def boxes():
    # A finite-rank example with one generator 1/60 and an irrational
    # generator sqrt(2). Only the cell counts are checked, with exact
    # integer comparisons against the irrational via the integer root.
    from math import isqrt
    for m in (1,3,12,99):
        cells = [0]*45
        for k in range(-m,m+1):
            floor = isqrt(2*(60*k)**2) if k>=0 else -isqrt(2*(60*k)**2)-1
            for t in range(-floor,270-floor):
                cells[(t+floor)//6] += 1
        require(set(cells)=={6*(2*m+1)}, "cell count")
        require(sum(c*i for i,c in enumerate(cells))>20*sum(cells), "saving")
    print("balanced shift boxes", 4)


if __name__ == "__main__":
    samples()
    backwards()
    words()
    boxes()
    print("OK")
