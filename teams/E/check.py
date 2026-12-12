#!/usr/bin/env python3
"""Recheck finite identities in the Team E proof. Standard library only.

The asymptotic Subspace Theorem argument is in proof.md. This file tests
its reduction to rational sums, not the asserted asymptotic lower bound.
"""
import hashlib
import itertools
import json
import sys
from collections import namedtuple
from fractions import Fraction
from pathlib import Path
from random import Random

ID = "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"
Q = Fraction(2, 3)
Rule = namedtuple("Rule", "a b distance flip")
# A distance of zero sets a constant bit equal to flip. Otherwise flip
# chooses copying or complementation. None is reserved for a free phrase.


def v2(x):
    assert x > 0
    return (x & -x).bit_length() - 1


def direct(seed, length):
    bits = bytearray()
    x, credit = seed, 0
    minimum, low_time = None, None
    for t in range(length):
        bit = x % 2
        bits.append(bit)
        credit += 2 - 3 * bit
        if minimum is None or credit < minimum:
            minimum, low_time = credit, t + 1
        x += x // 2
    return bytes(bits), x, credit, minimum, low_time


def paired(seed, length):
    assert seed >= 2 and seed % 2 == 0
    x, credit, bits = seed, 0, bytearray()
    checkpoints = []
    while len(bits) < length:
        r = min(v2(x), length - len(bits))
        y = 3**r * (x >> r)
        if r + len(bits) == length:
            s = 0
        else:
            assert y % 2 == 1
            s = min(v2(y - 1), length - len(bits) - r)
        z = 1 + 3**s * ((y - 1) >> s)
        credit += 2 * r - s
        bits.extend(b'\0' * r + b'\1' * s)
        if len(checkpoints) < 4:
            checkpoints.append((x, r, y, s, z, credit))
        if len(bits) < length:
            assert z % 2 == 0
        x = z
    return bytes(bits), x, credit, checkpoints


def scaled_score(w):
    """Integer 3^len(w) G(w), by divide and conquer."""
    if len(w) < 2:
        return w[0] if w else 0
    h = len(w) // 2
    return 3**(len(w)-h)*scaled_score(w[:h]) + (scaled_score(w[h:]) << h)


def score(w):
    return Fraction(scaled_score(w), 3**len(w))


def partition(length, rules):
    ends = {0, length}
    for a, b, _, _ in rules:
        ends.update([a, b])
    borders = sorted(ends)
    parts = []
    for i, j in zip(borders, borders[1:]):
        rule = next((r for r in rules if r.a <= i and j <= r.b), None)
        parts.append(Rule(i, j, None if rule is None else rule.distance,
                          0 if rule is None else rule.flip))
    return parts


def verify_expansion(w, rules):
    """Expand a copy description symbolically before inserting the bits.

    Terms during expansion are (coefficient, power, requested free interval
    or None for 1, already consumed denominator mask). Finally the requests
    are cut into disjoint atoms and all outstanding denominators expanded.
    """
    for a, b, d, flip in rules:
        assert 0 <= d <= a < b <= len(w) and flip in (0, 1)
        assert all(w[i] == (w[i-d] ^ flip if d else flip) for i in range(a, b))
    parts = partition(len(w), rules)
    denom = {i: 2*r.distance for i, r in enumerate(parts) if r.distance}
    terms = [(8, 0, None, 0)]

    def unit(c, h, mask):
        terms.append((c, h, None, mask))

    def resolve(a, b, c, h, mask):
        # Request c q^h G(w[a:b]), with the factors in mask to be canceled.
        for i, phrase in enumerate(parts):
            l, r = max(a, phrase.a), min(b, phrase.b)
            if l >= r:
                continue
            shift = h + l - a
            if phrase.distance is None:
                terms.append((c, shift, (l, r), mask))
            elif phrase.distance == 0:
                if phrase.flip:
                    unit(c, shift, mask)
                    unit(-c, shift + r - l, mask)
            else:
                repeat(i, l, r, c, shift, mask)

    def repeat(i, l, r, c, h, mask):
        a, _, d, flip = parts[i]
        assert not (mask >> i) & 1
        period = 2 * d

        def portion(left, right, sign, offset, used):
            # A subinterval of one period of [possibly complemented V] V.
            for side in (0, 1):
                lo, hi = max(left, side*d), min(right, (side+1)*d)
                if lo >= hi:
                    continue
                value_sign = sign
                pos = offset + lo - left
                if side == 0 and flip:
                    unit(sign, pos, used)
                    unit(-sign, pos + hi - lo, used)
                    value_sign = -sign
                start = a - d + lo - side*d
                assert 0 <= start < start + hi - lo <= a
                resolve(start, start + hi-lo, value_sign, pos, used)

        span = r - l
        phase = (l - a) % period
        head = min(span, (-phase) % period)
        if head:
            portion(phase, phase + head, c, h, mask)
        whole, tail = divmod(span - head, period)
        if whole:
            used = mask | (1 << i)
            portion(0, period, c, h + head, used)
            portion(0, period, -c, h + head + whole*period, used)
        if tail:
            portion(0, tail, c, h + head + whole*period, mask)

    resolve(0, len(w), -1, 0, 0)
    endpoints = sorted({p for _, _, interval, _ in terms if interval for p in interval})
    fine = []
    for c, h, interval, used in terms:
        if interval is None:
            fine.append((c, h, None, used))
            continue
        a, b = interval
        for l, r in zip(endpoints, endpoints[1:]):
            if a <= l < r <= b:
                fine.append((c, h+l-a, (l, r), used))
    atoms = sorted({interval for _, _, interval, _ in fine if interval})
    assert all(b <= x for (_, b), (x, _) in zip(atoms, atoms[1:]))
    lengths = sum(b-a for a, b in atoms)
    covered = {i for a, b, _, _ in rules for i in range(a, b)}
    assert lengths == len(w) - len(covered)
    assert all(i not in covered for l, r in atoms for i in range(l, r))
    y = {atom: score(w[slice(*atom)]) for atom in atoms}
    y[None] = 1
    assert all(0 <= y[a, b] < 1 and (3**(b-a)*y[a, b]).denominator == 1
               for a, b in atoms)
    multiplier = 1
    for j, distance in denom.items():
        multiplier *= 1-Q**distance
    assert multiplier >= Fraction(5, 9)**len(parts)
    assert multiplier.numerator % 2 and multiplier.denominator % 2

    # Fully expand the remaining binomials, combining equal monomials.
    coefs = {}
    for c, h, atom, used in fine:
        partial = [(c, h)]
        for j, distance in denom.items():
            if not (used >> j) & 1:
                partial += [(-val, e+distance) for val, e in partial]
        for val, e in partial:
            assert e >= 0
            coefs[e, atom] = coefs.get((e, atom), 0) + val
    val = sum(coeff * Q**e * y[atom] for (e, atom), coeff in coefs.items() if coeff)
    assert val == multiplier * (8-score(w)), (w, rules)
    return lengths, len(coefs)


def factor_check(w, n, signed):
    """Direct occurrences versus independently computed modular classes."""
    size = 1 << n
    seen, marks, residues = {}, [], {}
    x, mask = 8, size-1
    for j in range(len(w)-n+1):
        block = w[j:j+n]
        comp = bytes(1-u for u in block)
        canon = min(block, comp) if signed else block
        residue = min(x & mask, (1-x) & mask) if signed else x & mask
        assert residues.setdefault(residue, j) == seen.setdefault(canon, j)
        a = seen[canon]
        if a != j:
            marks.append(Rule(j, j+n, j-a, int(w[a] != w[j])))
        x = (3*x)//2
    if not marks:
        assert len(seen) == len(w)-n+1
        return 0
    picked = []
    for _, group in itertools.groupby(marks, key=lambda t: t.a // n):
        g = list(group)
        picked.append(g[0])
        if len(g) > 1:
            picked.append(g[-1])
    assert len(picked) <= 2*((len(w)+n-1)//n)

    def covered(rules):
        return {i for a, b, _, _ in rules for i in range(a, b)}

    assert covered(marks) == covered(picked)
    assert len(w) - len(covered(picked)) <= len(seen)
    return 1


def valid_rules(w):
    for a in range(len(w)):
        for d in range(a+1):
            flip = w[a] ^ w[a-d] if d else w[a]
            for b in range(a+1, len(w)+1):
                if w[b-1] != (w[b-1-d] ^ flip if d else flip):
                    break
                yield Rule(a, b, d, flip)


def test_expansion():
    count = paired_count = 0
    max_terms = 0
    rng = Random(20261212)
    for n in range(1, 7):
        for w in map(bytes, itertools.product((0, 1), repeat=n)):
            choices = list(valid_rules(w))
            for rule in choices:
                _, terms = verify_expansion(w, [rule])
                count += 1
                max_terms = max(terms, max_terms)
            pairs = (itertools.combinations(choices, 2) if n <= 4
                     else [rng.sample(choices, 2) for _ in range(5)])
            for pair in pairs:
                _, terms = verify_expansion(w, pair)
                paired_count += 1
                max_terms = max(terms, max_terms)
    # Force a partial period at both ends and nested calls across phrases.
    w = bytearray([1, 0, 0, 1, 1, 0, 1])
    rules = []
    for distance, count_bits, flip in [(3, 49, 1), (29, 68, 0), (97, 91, 1)]:
        a = len(w)
        for _ in range(count_bits):
            w.append(w[-distance] ^ flip)
        rules.append(Rule(a, len(w), distance, flip))
    nested = verify_expansion(bytes(w), rules)
    assert nested[0] == 7
    long_repeat = verify_expansion(bytes([0, 1])*4096, [Rule(1, 8192, 1, 1)])
    assert long_repeat[0] == 1
    return {"single_rule": count, "two_rules": paired_count, "max_terms_small": max_terms,
            "nested_free_and_terms": nested, "long_repeat_free_and_terms": long_repeat}


def first_unique(w, signed):
    def count(n):
        # Use full words, not fingerprints.
        top = (1 << n) - 1
        seen = set()
        key = 0
        for i, bit in enumerate(w):
            key = ((key << 1) | bit) & top
            if i >= n-1:
                seen.add(min(key, top ^ key) if signed else key)
        return len(seen)

    lo, hi = 0, 1
    while count(hi) < len(w)+1-hi:
        lo, hi = hi, min(len(w), hi*2)
    while lo + 1 < hi:
        mid = (lo+hi)//2
        if count(mid) == len(w)-mid+1:
            hi = mid
        else:
            lo = mid
    assert hi == 1 or count(hi-1) < len(w)-hi+2
    return hi


def main():
    assert __debug__, "run with Python assertions enabled"
    snapshot = Path(__file__).resolve().parents[2] / "sources/515.txt"
    if snapshot.is_file():
        tables = snapshot.read_text().splitlines()
        assert len(tables) == 515 and tables[32] == ID
    else:
        print("Snapshot absent. Skipped the optional line 33 lookup. "
              "The report uses the fixed table ID.", file=sys.stderr)
    assert v2(27-1) == 1 and v2(27+1) == 2
    N = 1 << 16
    w, x, credit, low, first = direct(8, N)
    w2, x2, c2, checks = paired(8, N)
    assert (w2, x2, c2) == (w, x, credit)
    assert checks[0] == (8, 3, 27, 1, 40, 5)
    assert low >= 0 and 2*N-3*sum(w) == credit
    assert (x << N) + scaled_score(w) == 8*3**N
    for length in range(1, 129):
        assert paired(8, length)[:3] == direct(8, length)[:3]
    for seed in range(2, 1025, 2):
        assert paired(seed, 137)[:3] == direct(seed, 137)[:3]
    all_factor_tests = with_copies = 0
    for L in list(range(1, 49)) + [65, 96, 129]:
        for n in range(1, L+1):
            for signed in (False, True):
                with_copies += factor_check(w[:L], n, signed)
                all_factor_tests += 1
    # Include state 0 and state 1. Their real gaps lie outside (1).
    residues_checked = 0
    for n in range(1, 9):
        first_seen = {}
        for u in range(1 << (n+1)):
            bits = direct(u, n)[0]
            z = min(bits, bytes(1-v for v in bits))
            res = min(u % (1 << n), (1-u) % (1 << n))
            assert first_seen.setdefault(z, res) == res
            residues_checked += 1
        assert len(first_seen) == (1 << (n-1))

    print(json.dumps({
        "id": ID, "snapshot_line": 33, "L": N, "credit_L": credit,
        "min_credit_for_t_positive": low, "first_positive_time_at_min": first,
        "first_pairs_x_r_y_s_z_credit": checks,
        "sha256_bits_one_byte_each": hashlib.sha256(w).hexdigest(),
        "first_unique_factor_order": first_unique(w, False),
        "first_unique_up_to_complement": first_unique(w, True),
        "additional_run_pairs_tests": 512 + 128,
        "factor_tests": all_factor_tests, "factor_tests_with_copies": with_copies,
        "signed_projection_examples": residues_checked, "expansion": test_expansion()
    }, indent=2))


if __name__ == "__main__":
    main()
