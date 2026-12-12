#!/usr/bin/env python3
"""Exact row costs and ordered register updates modulo eight.

This calculation uses the integer row polynomials checked in
teams/G/clock_check.py. It is separate from the Lean duration proof.
"""

from functools import lru_cache
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "teams/G"))
from clock295 import Level
from clock_check import FORM
sys.path.insert(0, str(ROOT / "review/family"))
from replay import TAU

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def compose(f, g):
    """First f, then g. Bits 4 and 3 indicate moment flip and moment cost."""
    return ((f ^ g) & 24) | ((f + g + (((f >> 4) & (g >> 3)) << 2)) & 7)


MUL = tuple(bytes(compose(f, g) for g in range(32)) for f in range(32))
INV = bytes(row.index(0) for row in MUL)


def powers(f):
    p = [0]
    for j in range(8):
        p.append(MUL[p[-1]][f])
    assert p[-1] == 0
    return bytes(p[:-1])


POW = tuple(powers(f) for f in range(32))


def act(g, m, t):
    return m ^ (g >> 4), (t + g + 4*m*((g >> 3) & 1)) & 7


def levels():
    out = {}
    lev = Level()
    for _ in range(24):
        out[lev.n % 24] = (lev.a & 7, lev.b & 7, lev.previous & 7, lev.climb & 7)
        lev = lev.up()
    assert out[1] == (lev.a & 7, lev.b & 7, lev.previous & 7, lev.climb & 7)
    return [out[n] for n in range(24)]


LEVEL = levels()
WIDTH = [b for a, b, c, d in LEVEL]
POLY = {k: [(int(c) & 7, v) for c, v in re.findall(r'(-?\d+)([a-z]*)', value)
            if int(c) & 7] for k, value in FORM.items()}


@lru_cache(None)
def step(kind, n, x, v, q, l):
    """Input length l is used only modulo 2. Output is (new sum, action)."""
    a, b, c, d = LEVEL[n]
    env = dict(a=a, b=b, c=c, d=d, x=x, q=q, v=v, l=l, m=0)
    fee = 0
    for coefficient, word in POLY[kind]:
        for key in word:
            coefficient *= env[key]
        fee += coefficient
    if kind == 'up':
        mass = 2*q + x - 1
        parity = q
    elif kind == 'take':
        mass = 2*q + 2*b + a + 4 - v
        parity = q - l*v
    elif kind == 'pair':
        mass = 8*q + 2*b + a + 3*x - 4
        parity = 3*q + b + x - 3
    elif kind == 'small':
        mass = 8*q + 2*b + a - 4*v
        parity = l + 1 + q + b
    elif kind == 'mid':
        mass = 8*q + a - 2*v
        parity = l + 1 + q
    elif kind == 'large':
        mass = 64*q + a - 14*b - 8*v - 22
        parity = l + q
    else:
        assert kind == 'gate'
        mass = q
        parity = 0
    return mass & 7, ((parity & 1) << 4) | ((kind != 'large') << 3) | (fee & 7)


def pair_run(n, x, q, l, count):
    """An initial pair fixes the sum. Each further four pairs cost zero."""
    g = 0
    for _ in range((count-1) % 4+1 if count else 0):
        q, f = step('pair', n, x, 0, q, l)
        g = MUL[g][f]
        x = (x+2) & 7
    return x, q, g


def start_mass(n, t):
    """The last crossing contained a pair and ended t levels before n."""
    a, b, _, _ = LEVEL[(n-t) % 24]
    x = b + 1 + int(t > 0)
    q = 2*b + a + 3*x - 10
    return ((2*q+x-1) if t else q) & 7


@lru_cache(None)
def event(n, t, v, k, tests, offset):
    """A complete late reader event on residues only."""
    q = start_mass(n, t)
    g = 0
    for i, kind in enumerate(tests):
        j = (n-t+1+i) % 24
        l = (j+offset) & 1
        b = WIDTH[j]
        q, f = step(kind, j, 1, (v+i) & 7, q, l)
        g = MUL[g][f]
        x = 4 if kind == 'large' else 2
        x, q, f = pair_run(j, x, q, l, ((b+2-x)//2-1) % 4+1)
        g = MUL[g][f]
        if i+1 < t:
            assert x == (b+2) & 7
            q, f = step('up', j, x, 0, q, l)
            g = MUL[g][f]
        else:
            assert x == (b+1) & 7
    assert len(tests) == t
    b = WIDTH[n]
    q, f = step('take', n, (b+1) & 7, (v+t) & 7, q, (n+offset) & 1)
    g = MUL[g][f]
    x = (v+t+b+3) & 7
    for _ in range(k):
        q, f = step('up', n, x, 0, q, (n+offset) & 1)
        g = MUL[g][f]
        x = (x-WIDTH[n]-1) & 7
        n = (n+1) % 24
    b = WIDTH[n]
    x, q, f = pair_run(n, x, q, (n+offset) & 1, ((b+2-x)//2-1) % 4+1)
    g = MUL[g][f]
    if x == (b+2) & 7:
        q, f = step('up', n, x, 0, q, (n+offset) & 1)
        g = MUL[g][f]
        t1 = 1 + int(n % 3 == 2)
    else:
        assert x == (b+1) & 7
        t1 = 0
    assert q == start_mass(n+t1, t1)
    return t1, g


def classify(y, f, t, bits):
    return tuple('small' if y >= f.D[bits]+(t+1-j)*f.M else
                 'mid' if y >= f.D[bits]+(t-1-j)*f.M else 'large' for j in range(t))


def crossing(y, f, bits):
    return 1 + sum(y < cut for cut in f.cut[bits])


def delay(n, parity):
    return TAU[(n+3*parity) % 6]


def verify_finite():
    for a in range(32):
        for b in range(32):
            for m in range(2):
                assert act(b, *act(a, m, 0)) == act(MUL[a][b], m, 0)
    for n in range(24):
        for l in range(2):
            for q in range(8):
                for x in range(8):
                    z, r, _ = pair_run(n, x, q, l, 1)
                    assert pair_run(n, z, r, l, 4) == (z, r, 0)



if __name__ == '__main__':
    verify_finite()
    print('Checked the finite action and the four-pair reduction.')
