#!/usr/bin/env python3
"""Rational certificates for both windows, using directed binary squaring."""
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run without -O")

def log_lo(x, digits=60):
    """Flooring at every step gives a lower bound. No library logs."""
    x = Q(x)
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Q(2)**k
    if y < 1:
        k -= 1
        y *= 2
    assert 1 <= y < 2
    scale = 1 << (digits + 32)
    z = int(y * scale)
    # k + log2(z / scale) <= 2^i log2(x) after i iterations.
    for _ in range(digits):
        z = (z*z) // scale
        k *= 2
        if z >= 2*scale:
            z //= 2
            k += 1
        assert scale <= z < 2*scale
    return Q(k, 1 << digits)

def log_hi(x):
    return -log_lo(1/Q(x))

def entropy_hi(x):
    assert 0 < x < 1
    return -x*log_lo(x) - (1-x)*log_lo(1-x)

def G_hi(u, s):
    return u*entropy_hi((1-s/u)/3)

def F_lo(t):
    # Bisect [0,2] for an upper bound for 2^(1-1/t).
    assert 0 < t <= 1
    l, h = Q(0), Q(2)
    for _ in range(42):
        mid = (l+h)/2
        if log_lo(mid) >= 1-1/t:
            h = mid
        else:
            l = mid
    assert log_lo(h) >= 1-1/t
    return 1 - t*log_hi(1+h)

def under(label, lhs, rhs):
    assert lhs < rhs, (label, lhs, rhs)
    print(f"{label}: strict margin >= {int((rhs-lhs)*10**12)} / 10^12")

def main():
    b0, b1 = log_lo(3), log_hi(3)
    under('short projection', b1, Q(8,5))
    s = Q('0.499')
    under('original entropy', entropy_hi((1+s)/3), 1-Q(3,10**7))
    under('short windows', entropy_hi((1-s/Q('.9'))/3), Q('.61'))
    rows = [
        (900, 1020, 1, 2, 6720, 7070), (1020, 1115, 2, 5, 7690, 8240),
        (1115, 1200, 1, 3, 8540, 8920), (1200, 1290, 1, 4, 9430, 9570),
        (1290, 1324, 1, 5, 9760, 9820), (1324, 1340, 1, 6, 9916, 9926)]
    assert all(l[1] == r[0] for l,r in zip(rows,rows[1:]))
    assert rows[0][0] == 900 and rows[-1][1] == 1340
    for i,(a,b,c,d,e,f) in enumerate(rows,1):
        t = Q(c,d)
        under(f'row {i} slack', b1*(1-t)+Q('.003'), Q(a,1000))
        under(f'row {i} G', G_hi(Q(b,1000),s), Q(e,10000))
        under(f'row {i} F', Q(f,10000), F_lo(t))
        assert f-e >= 10
    print('Original table OK')
    s, a, v = map(Q, ('.4994','.35','.5131'))
    t, eps = Q('.77919'),Q('.00001')
    under('initial entropy', entropy_hi((1+s)/3), 1-Q(11,10**8))
    under('first projection', b1*(1-t)+2*eps, a)
    under('first entropy', a*entropy_hi((1+(v-s)/a)/3), Q('.32578'))
    under('first F', Q('.32580'), F_lo(t))
    under('slack after rounding', eps, b0*eps)
    u = Q('1.23')
    assert 1+a+u == Q('2.58')
    under('theta min', 0, 1+a-(a+u)/b0+eps)
    under('theta max', 1+a-(a+v)/b1+eps, 1)
    under('theta end', 1+a-(a+u)/b1+eps, Q('.35315'))
    under('zero fraction', (1-v/u)/3, Q(1,5))
    under('F growth', 3/(2*b0), Q('.95'))
    under('G growth', Q('.95'), log_lo(Q(125,16))/3)
    under('last G', G_hi(u,v), Q('.87373'))
    under('last F', Q('.87385'), F_lo(Q('.35315')))
    under('prefix tail entropy', entropy_hi(Q(1,3)), Q('.92'))
    print('Shifted window OK')

if __name__ == '__main__':
    main()
