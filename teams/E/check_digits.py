#!/usr/bin/env python3
"""Exact arithmetic checks for digits.md and its delicate boundary cases."""
from fractions import Fraction as F
from itertools import combinations, permutations
from random import Random
import json

from check import direct, v2, scaled_score

Q = F(2, 3)


def clusters(i, mask):
    M = len(mask)
    cut = min(j for j in range(M) if not mask[j])
    m = cut*i//M
    groups = []
    for j in range(cut+1, M):
        if mask[j]:
            if groups and groups[-1][1] == j:
                groups[-1] = (groups[-1][0], j+1)
            else:
                groups.append((j, j+1))
    return m, groups


def bin_checks():
    count = with_leading = 0
    for k in range(1, 17):
        M = 4*k
        state0, state1 = [1] + [0]*M, [0]*(M+1)
        x = F(1, 10)
        z0, z1 = 1, 1+4*x
        for j in range(1, M+1):
            state0, state1 = ([a+b for a,b in zip(state0, state1)],
                               [0]+[4*a+b for a,b in zip(state0, state1)][:M])
            exact = sum(a*x**d for d,a in enumerate(map(sum, zip(state0,state1))))
            assert z1 == exact and exact <= 2*F(133, 100)**j
            z0, z1 = z1, (1+x)*z1+3*x*z0
        assert sum((state0[j]+state1[j]) for j in range(k+1)) < 2*32**k
        if k > 5:
            continue
        mask_count = 0
        for h in range(k+1):
            for ones in combinations(range(M), h):
                mask = [int(j in ones) for j in range(M)]
                count += 1
                with_leading += mask[0]
                i = 1 << (4096*(k+1)**2).bit_length()
                m, groups = clusters(i, mask)
                u = mask.index(0)
                H = i // (4096*(k+1))
                stop = i-H
                assert 4*m <= i and u + sum(c-a for a,c in groups) == h
                mask_count += 4**len(groups)
                latest = m
                for a, c in groups:
                    earliest_last = (c-1)*i//M-H
                    assert 8*k*(earliest_last-latest) >= i
                    assert a > u and not mask[a-1]
                    latest = min(stop, c*i//M) - 1
                    assert M*(latest-m) <= (c-u)*i
        assert mask_count <= 2*32**k
    return count, with_leading


def signed_identity():
    rng = Random(827)
    tested = 0
    double_digits = 0
    for k in range(1, 9):
        M = 4*k
        for _ in range(20):
            # Use a smaller maximum here than the theorem needs to keep
            # these dense synthetic instances small. The next test checks
            # the full allowed lookahead in the sparse large instances.
            i = 1 << rng.randint(7, 10)
            a = [0]*i
            for j in rng.sample(range(M), k):
                row = range(j*i//M, (j+1)*i//M)
                for h in rng.sample(row, rng.randint(1, len(row))):
                    a[h] = rng.choice([-2, -1, 1, 2])
                    double_digits += abs(a[h]) == 2
            mask = [any(a[j*i//M:(j+1)*i//M]) for j in range(M)]
            m, groups = clusters(i, mask)
            d = 3*rng.randrange(1, 60) + rng.choice([1,2])
            # Synthetic signed words need not satisfy the magnitude
            # threshold. Force exact divisions in the identity.
            z0 = (d*scaled_score(a)*pow(3, -i, 1 << i)) % (1 << i) + (1 << i)
            z = [z0]
            for h in range(i):
                assert (3*z[h]-d*a[h]) % 2 == 0
                z.append((3*z[h]-d*a[h])//2)
            vals = []
            for s, e in groups:
                at = [j for j in range(s*i//M, e*i//M) if a[j]]
                y = d*sum(a[j]*Q**(j-m) for j in at)
                assert y.denominator == 3**(max(at)-m)
                assert v2(abs(y.numerator)) >= min(at)-m
                vals.append(y)
            residual = 3*z[m]-sum(vals)
            assert residual == 3*Q**(i-m)*z[i]
            assert v2(abs(residual.numerator)) == i-m+v2(z[i])
            tested += 1
    # The initial 2-adic valuation can jump, while the last 3-adic
    # valuation is exact. Excluding multiples of 3 is necessary here.
    assert 2-Q == F(4,3) and 2-3*Q == 0
    return tested, double_digits


def verify_lookahead():
    # An error a[t] may be caused by a hit at any t..t+H. Include the
    # final edge with a hit immediately outside the interval.
    rng = Random(531)
    examples = 0
    for k in range(1, 24):
        i = 1 << (4096*(k+1)**2).bit_length()
        M = 4*k
        H = i//(4096*(k+1))
        for _ in range(30):
            hits = rng.sample(range(M), k)
            support = {i-H, i-1}
            for b in hits:
                for h in (b*i//M, (b+1)*i//M-1):
                    for delay in (0, H, H//2):
                        if h >= delay:
                            support.add(h-delay)
            marks = [int(j in hits and any(j*i//M-H <= h < min((j+1)*i//M, i-H)
                                            for h in support)) for j in range(M)]
            m, groups = clusters(i, marks)
            intervals = [(a*i//M-H, min(c*i//M,i-H)) for a,c in groups]
            assert all(sum(lo <= h < hi for lo,hi in intervals) == 1
                       for h in support if m <= h < i-H)
            prev = m
            for lo,hi in intervals:
                assert 8*k*(lo-prev) >= i
                assert any(lo <= h < hi for h in support)
                prev = hi-1
            examples += 1
    return examples


def determinants():
    rng = Random(12381)
    count = 0
    for n in range(2, 8):
        for _ in range(10):
            k = n-1
            M = 4*k
            i = 1 << (4096*(k+1)**2).bit_length()
            valuations = []
            for row in range(n):
                vals = [-rng.randrange((2*j+1)*i//M, (2*j+2)*i//M)
                        for j in reversed(range(k))]
                vals.append(rng.randrange(1, 2*i+1))
                assert all(8*k*(y-x) >= i for x,y in zip(vals, vals[1:]))
                valuations.append(vals)
                i <<= (32*k-1).bit_length()
            # Independently enumerate all terms. Smallest valuation
            # must occur only at the reversal permutation.
            costs = [sum(valuations[r][c] for r,c in enumerate(perm))
                     for perm in permutations(range(n))]
            assert costs[-1] == min(costs) and costs.count(costs[-1]) == 1
            count += 1
    # Without the empty first bin both rows could have the same gap
    # even at different scales, so separation alone does not suffice.
    raw = [(0,1), (0,1)]
    assert raw[0][0] + raw[1][1] == raw[0][1] + raw[1][0]
    return count


def states_and_lags():
    bits, _, _, _, _ = direct(8, 1 << 14)
    vals, x = [], 8
    for _ in range(len(bits)+1):
        vals.append(x)
        x = x + (x >> 1)
    assert vals[:5] == [8, 12, 18, 27, 40]
    intervals = []
    paired = 0
    for t in range(14):
        i = 1 << t
        observed = int("".join(map(str, bits[:2*i])), 2)
        after = observed & ((1 << i)-1)
        deltas = []
        for h in range(1, i+1):
            dist = (after ^ ((observed >> h) & ((1 << i)-1))).bit_count()
            deltas.append(min(dist, i-dist))
        intervals.append([i, bits[i:2*i].count(0), min(deltas)])
        for h in sorted({1, i, (i+1)//2}):
            for j in sorted({0, i//2, i-1}):
                q = i+j
                for s, b in [(1, 0), (-1, 1)]:
                    z0 = vals[q] - s*vals[q-h] - b
                    z1 = vals[q+1] - s*vals[q+1-h] - b
                    a = bits[q] - s*bits[q-h] - b
                    assert z0 > 0 and z1 > 0 and abs(a) <= 1
                    assert 2*z1 == 3*z0-a
                    paired += 1
    # Check the sign and the denominator of the periodic comparison.
    for p in range(1, 9):
        for n in range(1 << p):
            word = [(n >> j) & 1 for j in range(p)]
            den = 3**p-2**p
            g = [scaled_score(word[j:]+word[:j]) for j in range(p)]
            assert all(0 <= a <= den for a in g)
            for j in range(p):
                assert 2*g[(j+1)%p] == 3*g[j]-den*word[j]
    return paired, intervals


def numeric():
    assert 3**200 < 2**317
    assert F(117,200) - 1 + F(317,800) + F(2,256) < -F(1,100)
    assert F(1,1600) > F(3,8192)
    assert F(133,100)**2 > F(11,10)*F(133,100)+F(3,10)
    assert 10*F(133,100)**4 < 32
    assert 10**6*2**(4+36+30) < 2**91
    for k in range(1, 2049):
        i = 4096*(k+1)**2
        assert 8*4096*(k+1) + 5*i < 16*i
        assert F(i,4*k)-1-F(i,4096*(k+1)) >= F(i,8*k)
        assert 16*i > (k+2).bit_length()*4096*(k+1)
        assert 3*4096*(k+1)*(k+4) <= 2**15*(k+2)**2
        P = (32*k-1).bit_length()
        assert k*P+1 <= 2**17*(k+2)**3
        assert i.bit_length() < 2**92*(k+2)**17


if __name__ == "__main__":
    assert __debug__
    numeric()
    count, starts = bin_checks()
    cases, doubled = signed_identity()
    paired, intervals = states_and_lags()
    print(json.dumps({
        "patterns_k_1_to_5": count, "occupied_initial_bin": starts,
        "lookahead_covers": verify_lookahead(),
        "signed_identity_cases": cases, "digits_of_magnitude_two": doubled,
        "determinant_examples": determinants(), "lag_identities": paired,
        "periodic_comparison_words": 510,
        "columns": ["dyadic_start", "zeros", "min_mismatches_over_lags_and_signs"],
        "empirical_only": intervals
    }, indent=2))
