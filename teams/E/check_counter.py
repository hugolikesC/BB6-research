#!/usr/bin/env python3
"""Closed interval certificates for binary three-digit words in counter.md."""
import json

# The reflected words have the same parameters. All eight are checked.
PARAMETERS = [(22,695520), (11,48), (10,240), (11,384)]
PARAMETERS += PARAMETERS[::-1]
G, ELL, BAND, K = 256, 3, 22, 33


def merge(intervals):
    # All endpoints closed. Adjacent distinct integers on the scaled
    # grid leave a real gap and must not be merged.
    out = []
    for x, y in intervals:
        assert x <= y
        if out and x <= out[-1][1]:
            assert out[-1][0] <= x
            out[-1] = (out[-1][0], max(y, out[-1][1]))
        else:
            out.append((x,y))
    return out


def intersection(left, right):
    out = []
    i = j = 0
    while i < len(left) and j < len(right):
        a,b = left[i]
        c,d = right[j]
        if max(a,c) <= min(b,d):
            out.append((max(a,c), min(b,d)))
        if b < d:
            i += 1
        else:
            j += 1
    return merge(out)


def pull(intervals, n, base):
    # Lift the denominator n to 6n while taking full preimages.
    assert intervals[0][0] == 0 and intervals[-1][-1] == n
    s = 6//base
    return merge(((a+h*n)*s, (b+h*n)*s)
                 for h in range(base) for a,b in intervals)


def covered(intervals, n, d):
    # Require the whole real interval inside a single open component.
    for a,b in intervals:
        j = (d*a+n//2)//n
        if not (-n < 16*(d*a-j*n) <= 16*(d*b-j*n) < n):
            return False
    return True


def test_member(intervals, u):
    return any(x <= u <= y for x,y in intervals)


def verify(r, m, d):
    n = (1 << ELL)*G
    base = [(0,r*G+1), ((r+1)*G-1,n)]
    old = None
    survivors = base
    for depth in range(m+1):
        if depth <= 4:
            # Endpoints at shallow depths, compared against the definition.
            for a,b in survivors:
                for x in (a,b):
                    for v in range(depth+1):
                        for h in range(depth+1-v):
                            y = x*2**h*3**v % n
                            assert y <= base[0][1] or y >= base[1][0]
            # Sample complementary gaps as well as closed intervals.
            for x in range(0,n,1+n//2500):
                exact = all((lambda y: y <= base[0][1] or y >= base[1][0])(
                            x*2**h*3**v % n)
                            for v in range(depth+1) for h in range(depth+1-v))
                assert test_member(survivors,x) == exact
        if depth == m:
            assert covered(survivors,n,d)
            assert n == G*2**ELL*6**m
            assert 2**K >= 16*d and 2**(K-m) >= G*2**ELL
            return survivors, n, old, len(survivors)
        old = covered(survivors,n,d)
        base = [(6*a,6*b) for a,b in base]
        survivors = intersection(base,intersection(pull(survivors,n,2),
                                                   pull(survivors,n,3)))
        n *= 6
    raise AssertionError


def check_orbit():
    # A band hit in row t means one or more words with top p-u, u=0..22.
    x = [8]
    for _ in range(2304):
        x.append(3*x[-1]//2)
    steps = blanks = tests = 0
    local_zero = 0
    latest = 0
    for p in [33,34,35,41,61,80,99,126,174,224]:
        size = 1 << p
        row = [0]*len(x)
        for t,y in enumerate(x):
            for u in range(BAND+1):
                row[t] |= 1 << ((y >> (p-u-ELL)) & 7)
        for r,(m,d) in enumerate(PARAMETERS):
            z = [(d*y+size//2)//size for y in x]
            # Use the word-specific width. Check the local implication even
            # where time t is too small for the lower bound z[t] >= 1.
            hit = [any(((y >> (p-u-ELL)) & 7) == r for u in range(m+1)) for y in x]
            gap = 0
            for t in range(len(x)-1,-1,-1):
                gap = 0 if hit[t] else gap+1
                if gap > m:
                    assert 8*abs(d*x[t]-size*z[t]) < size
                    blanks += 1
                if t+1 == len(x):
                    continue
                a = 3*z[t]-2*z[t+1]
                assert abs(a) <= 2
                if gap > m+1:
                    assert a == 0
                    local_zero += 1
                steps += 1
        for t in range(1,1200):
            if 8*3**t < 1 << (p+t):
                continue
            # 3^t is never a power of 2 when t>0.
            L = (3**t).bit_length()-t
            assert len(x) > t+L+BAND
            mask = 0
            for h in range(L+BAND+1):
                mask |= row[t+h]
                if mask == 255:
                    break
            assert mask == 255
            latest = max(latest,h)
            tests += 1
    assert blanks > 0 and local_zero > 0
    return dict(recurrence_steps=steps, missing_in_nearby_rows=blanks,
                forced_zero_digits=local_zero, windows=tests, latest_row_offset_observed=latest)


def main():
    assert __debug__
    assert merge([(0,1),(1,2),(3,3)]) == [(0,2),(3,3)]
    assert not covered([(0,1)],16,1)
    assert not covered([(0,16)],16,1)
    assert covered([(0,1),(16,17)],17,1)
    tested = [verify(r,m,d) for r,(m,d) in enumerate(PARAMETERS)]
    cert = []
    for r,(f,n,previous,count) in enumerate(tested):
        opposite = [(n-b,n-a) for a,b in reversed(tested[7-r][0])]
        assert f == opposite
        m,d = PARAMETERS[r]
        cert.append(dict(word=format(r,"03b"), M=m, D=d, intervals=count,
                         previous_depth_passes=previous))
    print(json.dumps({"K": K, "M": BAND, "width": BAND+ELL, "certificates": cert,
                      "orbit": check_orbit()}, indent=2))


if __name__ == "__main__":
    main()
