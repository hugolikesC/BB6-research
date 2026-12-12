#!/usr/bin/env python3
"""Exact tests for the strip and orbit maps in packing.md.

These are small finite tests. The asymptotic strip estimate uses Eggleston's
triangle theorem and the proof in packing.md, not an extrapolation of the data.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from random import Random
import json

from check_counter import BAND, ELL, G, K, PARAMETERS


def floor_log(num, den, m=1):
    """Floor of log base 2^m, with arbitrarily signed result."""
    assert num > 0 and den > 0 and m >= 1
    d = num.bit_length() - den.bit_length()
    if (num << max(-d, 0)) < (den << max(d, 0)):
        d -= 1
    return d // m


def ceil_log(num, den, m=1):
    return -floor_log(den, num, m)


def rows(W):
    """n = floor(64W/log_2 3)."""
    n, bound = 0, 1 << (64 * W)
    z = 1
    while z * 3 <= bound:
        z *= 3
        n += 1
    assert z <= bound < z * 3 and n < 43 * W
    return n


def cells(num, den, W, m):
    """Yield the exact selected X = a/r in each cell of the strip."""
    Q = 3**m
    for t in range(rows(W)):
        k_max = floor_log(2 * num, den, m)
        for k in range(k_max, k_max - W, -1):
            a, r = num << max(-k*m, 0), den << max(k*m, 0)
            assert r <= 2*a < r << (W*m)
            yield t, k, a, r
        num *= Q


def distance(a, r):
    z = (2*a + r) // (2*r)
    return z, abs(a - z*r)


def shape(W, m, A0ceil, u, v, a, r, error, n):
    """Predict the cell count and rounded triangle for one origin."""
    Q = 3**m
    # Compute Z = A^L from the two bounds, as a rational f/g.
    f, g = r << (m*W), 2*a
    if error and (3*r)*g < f*(16*Q*error):
        f, g = 3*r, 16*Q*error
    birth = ceil_log(f, g, m)
    assert 1 <= birth <= W
    x = ceil_log(3**u, 1)
    y = 3 + ceil_log((r*g) << (m*W), 2*a*f, m)
    slope = W + v - A0ceil
    count, d = 0, g
    for _ in range(u, n):
        if f <= d:
            break
        count += ceil_log(f, d, m)
        d *= Q
    side = max(0, slope-x-y)
    assert birth - 6 <= side <= birth and y >= 3
    assert x <= 64*W
    if side:
        assert y + side <= W
    short = max(0, x + side - 64*W)
    area2 = side**2 - short**2
    # b * count <= clipped area + 9*ceil(L) + 2, on the integer grid.
    assert 3**(2*count) <= 1 << (area2 + 18*birth + 4)
    return dict(x=x, y=y, side=side, area2=area2, short=short,
                predicted=count, observed=0, birth=birth)


def strip(num, den, W, m):
    Q, n, R = 3**m, rows(W), 64*W
    A0ceil = ceil_log(2*num, den, m)
    pieces = {}
    active = ties = edge = births = 0
    for t, k, a, r in cells(num, den, W, m):
        z, error = distance(a, r)
        if 16*Q*error >= 3*r:
            active += 1
            ties += 16*Q*error == 3*r
            continue
        assert z >= 1
        h = ((z & -z).bit_length() - 1) // m
        z >>= h*m
        j = 0
        while j < t and z % Q == 0:
            z //= Q
            j += 1
        u, v = t-j, k+h
        assert z % (2**m) and (u == 0 or z % Q)
        if j == h == 0:
            assert (u,v) not in pieces
            piece = shape(W, m, A0ceil, u, v, a, r, error, n)
            pieces[u,v] = piece
            births += piece["birth"]
        if j == 0 and u > 0:
            if 2*a < Q*r:
                edge += 1
            else:
                _, old_error = distance(a, Q*r)
                assert 16*Q*old_error >= 3*Q*r
        pieces[u,v]["observed"] += 1

    assert edge <= 2*n and births <= W + active + edge
    assert sum(i["observed"] for i in pieces.values()) + active == W*n
    # Check disjoint closed edges on integer x. All boundaries have
    # integer intercepts, so intersections would have an integer vertex.
    sections = defaultdict(list)
    widths = []
    height = area2 = retained = 0
    for i in pieces.values():
        assert i["observed"] == i["predicted"]
        if not i["side"]:
            continue
        retained += 1
        x, y, side = i["x"], i["y"], i["side"]
        for j in range(side+1):
            sections[x+j].append((y, y+side-j))
        area2 += i["area2"]
        if i["short"]:
            w, h = R - x, i["short"]
            assert w > 0 and h > 0 and w*w + 2*w*h == i["area2"]
            widths.append(w)
            height += h
            # Integer Euclidean tiling used at the last cut.
            sqarea = 0
            while w and h:
                if w < h:
                    h, w = w, h
                sqarea += (w//h)*h*h
                w %= h
            assert sqarea == (R-x)*i["short"]
    for intervals in sections.values():
        end = -1
        for y, y2 in sorted(intervals):
            assert end < y <= y2 <= W
            end = y2
    assert height <= W
    for i,w in enumerate(sorted(widths, reverse=True),1):
        assert i*w <= W
    assert 0 <= 2*R*W - area2 <= 26*(active + 2*n + W)
    # Check the claimed power lower bound also at these smaller test sizes
    # with W a power of 2, where W^b is exactly integral.
    if W & (W-1) == 0:
        assert 6*active >= 3**(W.bit_length()-1)
    return Counter(strips=1, cells=n*W, active=active, origins=len(pieces),
                   retained=retained, clipped=len(widths), exact_threshold=ties)


def orbit(count):
    xs = [8]
    for _ in range(count):
        xs.append((3*xs[-1])//2)
    return xs


def binary():
    # Replace beta by the rational x_end*(2/3)^end. The rounding error for
    # earlier states is still between 0 and 1, by the finite telescoping sum.
    W = 24
    n, T = rows(W), 2*(W+K)
    end = T+n+BAND
    xs = orbit(end)
    den = 3**(end-T)
    num = xs[end] << (end-T)
    counts = Counter()
    largest = 0
    for value, (M,D) in enumerate(PARAMETERS):
        hits = Counter()
        discarded = Counter()
        for t,k,a,r in cells(D*num, den, W, 1):
            s, p = T+t, k-t
            assert p >= K
            assert 0 <= D*r*xs[s] - (a << p) <= D*r
            if p > xs[s].bit_length():
                discarded[t] += 1
                continue
            _, err = distance(a,r)
            if 16*err < r:
                continue
            # Test a stronger statement than just finding the word.
            # Look for the precise open-interval witness from counter.md.
            found = False
            for u in range(M+1):
                for v in range(u+1):
                    y = ((a << (u-v))*3**v) % (D*r)
                    if (value*G+1)*D*r < (G*y << ELL) < ((value+1)*G-1)*D*r:
                        idx = p-u
                        assert ELL <= idx <= xs[s+v].bit_length()
                        assert ((xs[s+v] >> (idx-ELL)) & 7) == value
                        hits[s+v,idx] += 1
                        found = True
                        break
                if found:
                    break
            assert found
        assert max(discarded.values(), default=0) <= ceil_log(2*D,1)
        assert hits and max(hits.values()) <= (M+1)**2
        largest = max(largest, max(hits.values()))
        counts.update(verified_inputs=sum(hits.values()), distinct_outputs=len(hits),
                      discarded=sum(discarded.values()))
    counts["max_multiplicity"] = largest
    return counts


def other_bases():
    W, M, D = 4, 3, 7
    n = rows(W)
    total = 0
    for a,d in [(1,0),(0,1),(1,1),(2,1),(1,2),(0,3)]:
        m, B = a+d, 2**a*3**d
        S = 53
        L = 2*m*(W+K)
        T = S+L
        end = T + 2*L + 70*m*W + 50
        xs = orbit(end)
        P0 = 0
        while B**(P0+1)*3**(end-S) <= xs[end] << (end-S):
            P0 += 1
        num, den = D*xs[end] << (end-T), B**P0 * 3**(end-T)
        discarded = Counter()
        seen = set()
        for t,k,y,r in cells(num, den, W, m):
            s, p = T + a*t + d*k, P0 - t + k
            assert p >= K and S <= s and s+M < end
            assert (s,p) not in seen
            seen.add((s,p))
            assert y*3**(end-s)*B**p == D*r*xs[end] << (end-s)
            if B**p > B*xs[s]:
                assert y < D*r
                discarded[t] += 1
            total += 1
        assert max(discarded.values(),default=0) <= ceil_log(2*D,1,m)
        assert len(seen) == n*W
    return total


def main():
    assert __debug__
    assert Fraction(7,26) - 87*Fraction(2,3)**17 >= Fraction(1,6)
    assert Fraction(3,2)**24 >= 12*21*43
    assert 12*(BAND+1)**2 == 6348
    rng = Random(0xE8)
    total = Counter()
    for m in (1,2,3,5):
        Q = 3**m
        for W,num,den in [(16,1,1), (24,1,2**201), (8,16*Q+3,16*Q),
                          (12,16*Q-3,16*Q), (8,2**123+1,19),
                          (16,rng.randrange(10**9),rng.randrange(1,10**9))]:
            total.update(strip(num,den,W,m))
    # The first full-sized exact triangle begins shortly before the cut.
    # Its origin must have a nearest integer indivisible by 3.
    W = 32
    total.update(strip(1, 3**(rows(W)-7), W, 1))
    assert total["exact_threshold"] and total["clipped"] and total["retained"]
    print(json.dumps({"geometry":dict(total), "binary_words":dict(binary()),
                      "other_base_map_cells":other_bases()}, indent=2))


if __name__ == "__main__":
    main()
