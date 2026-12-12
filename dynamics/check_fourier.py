#!/usr/bin/env python3
"""Exact directed verification for fourier.md, using only Python integers."""
from fractions import Fraction as Q
from check_overlap import low, high, L, penalty, s, entropy

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

B0, B1, eps, h = map(Q, ('1.584962', '1.584963', '.000001', '.22'))
assert B0 < low(3) and high(3) < B1
assert s == Q('.4994')
assert entropy < 1-Q(11,10**8)
tau = h/((1+h)*B0)+eps
assert 0 < tau < Q(1,8)


def prefix(b):
    theta = b/B0+eps
    assert 0 < b and theta < Q(1,2)
    assert B0*theta >= b+eps
    return b-theta*L(1-2/theta)-eps


def shifted(a,b):
    theta = (1+a-b/B1)/(1+h)+eps
    assert h <= a < b < 2
    assert Q(1,8) < theta < Q(1,2)
    # For the signed projection we retain theta times (1+h) m digits.
    assert B1*max(a,1+a-theta*(1+h)) <= b-eps
    assert B0*tau*(1+h) >= h+eps
    # The expression is increasing in both variables z and log_2(3).
    z = L(1-1/theta)
    r = 1+(theta/tau)*(B1-1/theta-z)
    return 1-(1+h)*(theta*z+tau*L(r))-eps


# Exact thousandths.  Each entry gives the split, endpoint, and combined
# weight on the elementary interval starting at the previous endpoint.
data = [
    (  0, 150,30000), (  0, 200,26764), (  0, 250,8276),
    (  0, 300, 3853), (  0, 350, 2266), (  0, 400,1536),
    (  0, 450, 1142), (  0, 500,  903), (  0, 550, 747),
    (  0, 600,  638), (  0, 650,  558), (220,1100, 534),
    (220,1200,  492), (240,1300,  428), (300,1400, 413),
    (360,1500,  407), (410,1600,  396), (460,1700, 383),
    (510,1800,  368), (540,1860,  356), (560,1900, 352),
    (570,1925,  344), (580,1935,  342), (580,1940,  340),
]

prev, score, g_last, F_last = Q(0), s, Q(31), Q(0)
print('        b   combined g   entropy F   credit C  reaches b+C')
for i,(aa,bb,gg) in enumerate(data):
    a,b,g = (Q(z,1000) for z in (aa,bb,gg))
    assert 0 <= a < b and prev < b and 0 < g <= g_last
    assert prev+score > b+Q('.0002'), (prev,score,b)
    F = prefix(b) if not a else prefix(a)+shifted(a,b)
    score += 3*(g*(F-F_last)-(b-prev)*penalty(g))-(b-prev)
    assert F > F_last and score > 0
    def dec(x):
        k = x*10**6
        assert k > 0
        return f'{int(k)//10**6}.{int(k)%10**6:06}'
    print(f'{dec(b):>9} {dec(g):>12} {dec(F):>11} {dec(score):>10} {dec(b+score):>12}')
    prev, g_last, F_last = b, g, F

assert prev == Q('1.94') and score > Q(".00235")
print('PASS. All margins above .0002. Displayed quantities rounded down.')
