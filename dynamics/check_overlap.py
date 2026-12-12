#!/usr/bin/env python3
"""Directed rational proof of the constants in overlap.md. No package imports."""
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def low(x):
    """Return a lower bound for log base two using downward squaring."""
    x = Q(x)
    assert x > 0
    h = x.numerator.bit_length()-x.denominator.bit_length()
    if x < Q(2)**h:
        h -= 1
    d = 1 << 112
    u = int(d*x/Q(2)**h)
    assert d <= u < 2*d
    for _ in range(64):
        v = u*u//d
        h *= 2
        if v >= 2*d:
            v //= 2
            h += 1
        u = v
    return Q(h, 1 << 64)


def high(x):
    return -low(1/Q(x))


@lru_cache(maxsize=None)
def L(r):
    """Return an upper bound for log_2(1+2^r), r<=0."""
    assert r <= 0
    a,b = Q(0),Q(1)
    for _ in range(42):
        m = (a+b)/2
        if low(m) >= r:
            b = m
        else:
            a = m
    assert low(b) >= r
    return high(1+b)


s, a, w, u, eps, b0 = map(Q, ('.4994', '.366', '.388', '.0425', '.000001', '1.584963'))
assert low(3) > Q('1.58') and high(3)<b0
p = (1+s)/3
entropy = -p*low(p) - (1-p)*low(1-p)
assert p < Q(1,2) and entropy < 1-Q(11,10**8)


def f(left,right):
    t = 1+left-right/b0+eps
    assert 0<t<1
    return 1-t*L(1-1/t)-eps


def penalty(g):
    return g*L(-1/g)


def short(t):
    g = Q(1,2)
    return s+3*g*f(0,t)-3*t*penalty(g)-t


def long(t):
    z = w*(f(0,a)+f(a,t))-(t-1)*penalty(w)
    for i in range(1,21):
        g = w+(21-i)*u
        z += u*f(0,Q(i,20))-penalty(g)/20
    return s+3*z-t


if __name__ == '__main__':
    print('Lower bounds in millionths of m')
    for t in s,Q(1):
        v = short(t)
        print('single',t,int(v*10**6))
        assert v>Q('.3')
    for t in Q(1),Q('1.645'):
        v = long(t)
        print('overlap',t,int(v*10**6))
        assert v>Q('.00015')
