#!/usr/bin/env python3
"""Exact verifier for Theorem A in aligned.md. No symbolic packages."""
import itertools
import json
from collections import Counter
from fractions import Fraction
from check import direct, Q, score, v2


def polynomial_product(p, r):
    c = [0]*(len(p) + len(r) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            c[i+j] += a*b
    return c


def evaluate(p, z):
    y = 0
    for c in reversed(p):
        y = y*z+c
    return y


def cross(u, v):
    return [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]


def make_pade(schedule):
    u = polynomial_product([1,-1], schedule)
    x, y = [[u[r-j] for j in range(3)] for r in (3,4)]
    q = cross(x, y)
    if not any(q):
        for e in ([1,0,0], [0,1,0], [0,0,1]):
            q = cross(x if any(x) else y, e)
            if any(q):
                break
        else:
            q = [1,0,0]
    p = polynomial_product(q, u)
    assert p[3] == p[4] == 0 and max(map(abs, q)) <= 2 and max(map(abs, p)) <= 6
    s = next(j for j, a in enumerate(q) if a)
    return s, q[s:], p[s:3]


def verify_pade(schedule, s, q, p):
    # Independent convolution test for the post-division approximation.
    assert len(q) <= 3-s and len(p) <= 3-s and q[0] != 0
    assert max(map(abs, q)) <= 2 and max(map(abs, p)) <= 6
    for k in range(5-s):
        coeff = sum(q[j]*(schedule[k-j] - (schedule[k-j-1] if k > j else 0))
                    for j in range(min(k+1, len(q))))
        assert coeff == (p[k] if k < len(p) else 0)


def check_scaled(schedule, s, q, p, block0, block1):
    # Synthetic words usually do not come from seed 8. Verify (26) as a
    # rational identity, then prove its candidate final state nonintegral.
    n = len(block0)
    assert n == len(block1) and n >= 20
    a, b = score(block0), score(block1)
    z = Q**n
    w = b''.join((block0,block1)[j] for j in schedule)
    state = (8-score(w))/z**5
    Y, V = 8*(1-z)-a, b-a
    assert Y - V*(1-z)*evaluate(schedule, z) == z**5*((1-z)*state-a)
    A = 3**((3-s)*n)*(Y*evaluate(q,z) - V*evaluate(p,z))
    assert A.denominator == 1 and 0 < abs(A) < 25*3**((3-s)*n) < 2**((5-s)*n)
    assert v2(abs(A.numerator)) < (5-s)*n and state.denominator != 1


def first_three(n):
    # Successive low n bits agree exactly at equal length-n factors.
    z = 8
    seen = {}
    mask = (1 << n)-1
    for j in range(1, 8):
        seen.setdefault(z & mask, j)
        if len(seen) == 3:
            return j
        for _ in range(n):
            z = (3*z)//2
    return None


def main():
    assert __debug__
    assert Q**20 < Fraction(1,10) and 32**20 > 25*27**20
    assert Fraction(22,9) < 7-Fraction(8,10) and Fraction(220,9) < 25
    stats = Counter()
    checked = 0
    for schedule in itertools.product(range(2), repeat=5):
        cert = make_pade(schedule)
        verify_pade(schedule, *cert)
        stats[cert[0]] += 1
        for n in [20,21,63,103]:
            for u,v in [(bytes(n), b'\1'*n),
                        (direct(8,n)[0], direct(9,n)[0]),
                        (b'\1'*n, b'\1'*n)]:
                check_scaled(schedule, *cert, u, v)
                checked += 1
    small = {}
    for n in range(1, 257):
        j = first_three(n)
        bits = direct(8, n*7)[0]
        literal = [bits[i*n:(i+1)*n] for i in range(7)]
        assert j == next((a for a in range(3,8) if len(set(literal[:a])) >= 3), None)
        if n <= 19:
            small[n] = j
        if n >= 3:
            assert j <= 5
    assert small[1] is None and small[2] == 7 and small[4] == 4
    assert all(small[n] == 3 for n in range(3,20) if n != 4)
    print(json.dumps({
        'schedules': sum(stats.values()), 'orders_of_Q': dict(stats),
        'synthetic_state_tests': checked, 'seed8_blocks_through_width': 256,
        'first_appearance_of_third_type': small
    }, indent=2))


if __name__ == '__main__':
    main()
