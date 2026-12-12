#!/usr/bin/env python3
"""Finite adversarial tests for quantitative.md. Uses the standard library.

This tests the transformations and the numerical margins. The external
Subspace Theorem and the resulting lower bounds cannot be tested by a
finite sample.
"""
import itertools
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from random import Random

from check import Q, Rule, direct, partition, score, valid_rules

ONE = F(1)


def signed_score(w):
    # Deliberately independent evaluation at -1,+1 digits.
    z = F(0)
    for e in reversed(w):
        z = (e + 2*z) / 3
    return z


def centered_test(bits, rules, p):
    """Trace (15)-(16) and a polynomial expansion with a shared shift set."""
    v = tuple(2*x-1 for x in bits)
    length = len(bits)
    parts = partition(length, rules)
    r = len(parts)
    for rule in rules:
        a, b, dist, flip = rule
        if dist:
            assert all(v[i] == (1-2*flip)*v[i-dist] for i in range(a, b))
        else:
            assert set(v[a:b]) == {2*flip-1}
    literals = {}
    demands = defaultdict(set)
    denom = {}
    shifts = set()
    for i, (a, b, dist, flip) in enumerate(parts):
        shifts.add(a)
        if dist:
            shifts.add(dist)
        if dist is None:
            literals[i] = v[a:b]
        elif dist and p*dist <= length:
            literals[i] = tuple((1-2*flip)*x for x in v[a-dist:a])
            denom[i] = (1-2*flip, dist)

    terminals = set()
    paths = []
    visits = set()

    def call(t, coeff=1, mon=(), depth=0):
        if t == 0:
            return
        assert 0 < t <= length and depth <= p+r
        visits.add(t)
        i = next(i for i, ph in enumerate(parts) if ph.a < t <= ph.b)
        a, b, dist, flip = parts[i]
        sigma = 1-2*flip
        call(a, coeff, mon, depth+1)
        if dist and dist*p > length:
            call(t-dist, sigma*coeff, mon+(dist,), depth+1)
            call(a-dist, -sigma*coeff, mon+(dist,), depth+1)
            return
        terminals.add(t)
        shifts.add(t)
        if dist is None:
            demands[i].add(t-a)
            paths.append((coeff, mon+(a,), i, t-a, None))
        elif not dist:
            paths.append((-sigma*coeff, mon+(a,), None, 0, None))
            paths.append((sigma*coeff, mon+(t,), None, 0, None))
        else:
            j, h = divmod(t-a, dist)
            offset = j*dist
            shifts.add(offset)
            demands[i].update([dist, h])
            paths.extend([(coeff, mon+(a,), i, dist, i),
                          (-coeff*sigma**j, mon+(a, offset), i, dist, i),
                          (coeff*sigma**j, mon+(a, offset), i, h, None)])

    call(length, -1)
    paths.append((15, (), None, 0, None))
    assert len(terminals) <= 2*r+1
    assert len(visits) <= (2*r+1)*(p+1)
    atoms = {}
    for i, w in literals.items():
        cuts = sorted(demands[i] | {0, len(w)})
        for l, h in zip(cuts, cuts[1:]):
            atoms[i, l, h] = signed_score(w[l:h])
            shifts.add(l)
    assert len(atoms) <= 3*r+1
    literal_length = sum(h-l for _, l, h in atoms)
    free = sum(b-a for a, b, d, _ in parts if d is None)
    assert (literal_length - free)*p <= r*length
    assert len(shifts) <= 32*(r+1) and all(0 <= x <= length for x in shifts)
    assert all(abs(gg) <= 1 and (gg*3**(h-l)).denominator == 1
               for (_, l, h), gg in atoms.items())

    poly = Counter()
    for c, mon, idx, h, skip in paths:
        if idx is None:
            used = [(c, mon, None)]
        else:
            used = [(c, mon+(a,), (i, a, b)) for i, a, b in atoms if i == idx and b <= h]
        for j, (sign, dd) in denom.items():
            if j != skip:
                used += [(-sign*coef, key+(dd,), label) for coef, key, label in used]
        for coef, key, label in used:
            assert set(key) <= shifts and len(key) <= 16*(p+r+1)
            poly[tuple(sorted(key)), label] += coef
    assert max(abs(c).bit_length() for c in poly.values()) <= 100*(p+r+1)**2
    R = sum(c * Q**sum(mon) * atoms.get(k, 1) for (mon, k), c in poly.items())
    mult = ONE
    for sign, dd in denom.values():
        mult *= 1-sign*Q**dd
    assert mult >= F(1, 3)**r and mult.numerator % 2 and mult.denominator % 2
    assert R == mult * (15-signed_score(v))
    assert signed_score(v) == 2*score(bits) - 1 + Q**length
    return len(denom), len(terms_in_large(parts, length, p)), len(poly)


def terms_in_large(parts, length, p):
    return [ph for ph in parts if ph.distance and ph.distance*p > length]


def rank_basis(columns):
    """A subset of independent functions on a finite point set."""
    pivots = {}
    base = []
    for j, col in enumerate(columns):
        row = list(map(F, col))
        for i, earlier in pivots.items():
            k = row[i]
            if k:
                row = [a-k*b for a, b in zip(row, earlier)]
        p = next((i for i, a in enumerate(row) if a), None)
        if p is not None:
            pivots[p] = [a / row[p] for a in row]
            base.append(j)
    return base


def solve(rows, val):
    n = len(rows)
    M = [list(row)+[a] for row, a in zip(rows, val)]
    for j in range(n):
        k = next(i for i in range(j, n) if M[i][j])
        M[k], M[j] = M[j], M[k]
        M[j] = [a/M[j][j] for a in M[j]]
        for i in range(n):
            if i != j and M[i][j]:
                M[i] = [a-M[i][j]*b for a, b in zip(M[i], M[j])]
    return [line[-1] for line in M]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def linear_test(points, m):
    """Test rank growth, common-basis selection, pivot exchange, and flags.

    Use R = 1 + q^a - q^b + y, with y a deliberately dependent
    function of the two exponents in several batches. These are algebra
    stress tests, not alleged violations of (8).
    """
    l = len(points)
    rs = [ONE + Q**a - Q**b + f for a, b, f in points]
    assert all(rs)
    bases = []
    for k in (m, m+1):
        exps = [tuple(A*a+B*b for a, b, _ in points)
                for A, B in itertools.product(range(k+1), repeat=2)]
        funcs = [tuple(Q**s for s in ee) for ee in exps]
        base = rank_basis(funcs)
        bases.append([exps[i] for i in base])
    e0, e1 = bases
    assert len(e1)*(m+1)**2 <= len(e0)*(m+2)**2

    labels = [(a, y) for y in (0, 1) for a in e1]
    raw = [tuple(Q**s*(p[2] if yi else 1) for s, p in zip(a, points))
           for a, yi in labels]
    cols = rank_basis(raw)
    r = len(cols)
    z = [raw[i] for i in cols]
    tz = [labels[i][0] for i in cols]
    rows = list(zip(*z))
    spans = rank_basis(rows)
    assert len(spans) == r
    forms = []
    for exp in e0:
        val = [Q**s*h for s, h in zip(exp, rs)]
        form = solve([rows[i] for i in spans], [val[i] for i in spans])
        assert all(dot(form, row) == a for row, a in zip(rows, val))
        forms.append(form)
    assert len(rank_basis(forms)) == len(forms)
    flagged = ties = 0
    for j in range(l):
        order = sorted(range(len(forms)), key=lambda k: -e0[k][j])
        ties += int(len({e0[k][j] for k in order}) < len(order))
        pivots = []
        systems = []
        flags = set()
        for i, k in enumerate(order):
            row = forms[k][:]
            comb = [F(t == k) for t in range(len(forms))]
            for pivot, (old, coeff) in zip(pivots, systems):
                factor = row[pivot]/old[pivot]
                row = [a-factor*b for a, b in zip(row, old)]
                comb = [a-factor*b for a, b in zip(comb, coeff)]
            assert comb[k] == 1
            pivot = min((h for h, c in enumerate(row) if c), key=lambda h: tz[h][j])
            assert pivot not in pivots
            pivots.append(pivot)
            systems.append((row, comb))
            for start in range(i+1):
                suffix = order[start:i+1]
                value = sum(comb[t] * dot(forms[t], rows[j]) for t in suffix)
                if not value:
                    h = [sum(comb[t] * forms[t][u] for t in suffix) for u in range(r)]
                    assert any(h)
                    restricted = [v for v in rows if not dot(h, v)]
                    assert len(rank_basis(restricted)) < r
                    flags.add(tuple(h))
        new = [list(map(F, (int(i == k) for k in range(r)))) for i in range(r)]
        for pivot, k in zip(pivots, order):
            new[pivot] = forms[k]
        assert len(rank_basis(new)) == r
        flagged += int(bool(flags))
    return l, len(e0), r, ties, flagged


def margins():
    # Verify useful sufficient inequalities without floating-point logs.
    # Exponents below bound the margins of (9)-(12) by small integers.
    ntested = 0
    for N in [100, 101, 128, 200, 257, 512, 1024, 2048, 4096]:
        assert N*N*8 + N*N <= N**4
        assert N*N**4 + N*N <= N**6
        assert 4*N + 6*N.bit_length()+3 < N*N
        assert (16*N).bit_length() < N*N
        assert 3*N * F(1, 100*N*N) <= F(1, 6*N)
        assert (2000*N**3+3).bit_length() * 3*N <= N**3
        assert N**6 < 2**(20*N) // (2000*N*N)
        xi_inv = 2*10**5*N**3
        assert xi_inv*N.bit_length() < 100*N*2**(20*N)
        # For (9), use log(x) < x even for nested logs.
        count = 10**6*2**(2*N)*N**10*xi_inv**3*(9*xi_inv*N)**2
        assert count.bit_length() < N**3
        assert N*N+2*N**3+3 < 4*N**3
        assert 5*N**4 + N**3 < N**5
        ntested += 1
    return ntested


def main():
    assert __debug__
    rng = Random(331122)
    tests = with_large = with_small = both = max_terms = 0
    for n in range(1, 6):
        for w in map(bytes, itertools.product((0, 1), repeat=n)):
            choices = list(valid_rules(w))
            for case in [[], *[[r] for r in choices],
                         *[rng.choices(choices, k=2) for _ in range(4)]]:
                small, big, terms = centered_test(w, case, 16)
                tests += 1
                max_terms = max(terms, max_terms)
                with_large += int(bool(big))
                with_small += int(bool(small))
                both += int(bool(small and big))
    for sign1, sign2, sign3 in itertools.product(range(2), repeat=3):
        w = bytearray(direct(8, 50)[0])
        rules = []
        for dist, width, sign in [(1, 503, sign1), (43, 87, sign2), (87, 185, sign3)]:
            a = len(w)
            for _ in range(width):
                w.append(w[-dist] ^ sign)
            rules.append(Rule(a, len(w), dist, sign))
        small, big, terms = centered_test(bytes(w), rules, 64)
        assert small and big
        tests += 1
        max_terms = max(terms, max_terms)
        with_large += 1
        with_small += 1
        both += 1

    points = [(a, b) for a in range(3) for b in range(4)]
    rows = []
    for mode in range(4):
        def y(a, b):
            if mode == 0:
                return ONE
            if mode == 1:
                return Q**a
            if mode == 2:
                return Q**b - Q**a
            return F((2*a+b) % 3, 3)
        rows.append(linear_test([(a,b,y(a,b)) for a,b in points], 1))
    # With u=q^a and R=u+q, the eliminated row R-uR/q vanishes
    # exactly at a=1. That point has to leave the general case.
    rows.append(linear_test([(a, 0, Q) for a in range(5)], 1))
    assert any(t[3] for t in rows) and rows[-1][-1] == 1
    print(json.dumps({"centered_expansions": tests, "using_15": with_large,
                      "using_16": with_small, "mixed": both, "max_terms": max_terms,
                      "linear_columns": ["points", "shift_rows", "rank", "ties", "zero_suffix"],
                      "linear_tests": rows, "margin_checks": margins()}, indent=2))


if __name__ == "__main__":
    main()
