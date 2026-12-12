#!/usr/bin/env python3
"""Small finite probes of entropy.md with dependent and repeated inputs."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import prod
from itertools import product

from check_bounds import log_lo, log_hi
from check_entropy import info

if not __debug__:
    raise SystemExit('Run without -O')


def arcs(seq, length):
    # Occurrences have multiplicity, even for the full and empty arcs.
    for i in range(len(seq)):
        yield (seq+seq)[i:i+length]


def components(mask):
    """Connected components of true bits on a circle, including a full circle."""
    return int(all(mask)) + sum(b and not mask[i-1] for i,b in enumerate(mask))


def shapes():
    total = wraps = splits = 0
    for k in range(1, 10):
        for known in product((False, True), repeat=k):
            free = [i for i in range(k) if not known[i]]
            before = components(known)
            for size in range(len(free)+1):
                seen = Counter()
                for block in arcs(free, size):
                    seen.update(block)
                    wraps += int(any(i > j for i,j in zip(block, block[1:])))
                    fresh = tuple(i in block for i in range(k))
                    after = tuple(a or b for a,b in zip(known, fresh))
                    assert not any(a and b for a,b in zip(known, fresh))
                    assert components(after) <= before+1
                    assert components(fresh) <= before+1
                    splits += int(components(fresh) > 1)
                    for suffix in (0, 1, k):
                        lost = fresh + (True,)*suffix
                        assert sum(lost) == size+suffix
                        assert sum(b and (not i or not lost[i-1]) for i,b in enumerate(lost)) <= before+3
                        total += 1
                assert all(seen[i] == size for i in free)
    assert splits and wraps
    print('Reveal shapes, wraparound arcs, split arcs:', total, wraps, splits)


def trajectory(x, count):
    word = []
    for _ in range(count):
        word.append(x%2)
        x = 3*x//2
    return tuple(word)


def mass(counts):
    """N H(W) = N log2(N) - log2(mass(counts))."""
    return prod(n**n for n in counts)


def stage(data, k, free):
    """Compute an exact log argument for N times (A - 2*len(free))."""
    n = len(data)
    xs = Counter(x[:k] for x,y in data)
    known = [i for i in range(k) if i not in free]
    groups = defaultdict(list)
    zs = Counter()
    for x,y in data:
        z = tuple(x[i] for i in known)
        zs[z] += 1
        groups[z, y].append(x)
    ratio = Q(mass(xs.values())**2, mass(zs.values())*mass(map(len,groups.values())))
    mismatch = dict.fromkeys(free, Q(0))
    differences = set()
    # Sample the group in proportion to size, then two independent
    # members of it. The ordered-pair mass is 1/(N * group size).
    for rows in groups.values():
        for a,b in product(rows, repeat=2):
            diff = tuple(x-y for x,y in zip(a,b))
            differences.add(diff)
            for i in free:
                if diff[i]:
                    mismatch[i] += Q(1, n*len(rows))
    assert all(0 <= d <= Q(1, 2) for d in mismatch.values())
    return ratio, mismatch, differences


def investigate(data, k, stats):
    n = len(data)
    free = list(range(k))
    if len({x[:k] for x,y in data}) < n:
        stats['repeated'] += 1
    while free:
        ratio, rates, differences = stage(data, k, free)
        length = len(free)
        d = sum(rates.values()) / length
        entropy = Q(0) if not d else -d*log_hi(d)-(1-d)*log_hi(1-d)
        lower = 2*length + log_lo(ratio)/n
        # Only use a projection after checking injectivity for every rotation.
        # Tiny inputs can and do violate a projection's hypothesis.
        for size in range(length+1):
            if not all(len({tuple(c[i] for i in arc) for c in differences}) == len(differences)
                       for arc in arcs(free, length-size)):
                stats['excluded'] += 1
                continue
            assert lower >= length + size*d - (length-size)*entropy
            stats['admitted'] += 1
            stats['nontrivial'] += int(d > 0 and size > 0)
        take = (length+2)//3
        block = min(arcs(free, take), key=lambda a: sum(rates[j] for j in a))
        assert sum(rates[j] for j in block) <= take*d
        free = [i for i in free if i not in block]
        nxt = stage(data, k, free)[0]
        assert 2*take + log_lo(ratio/nxt)/n >= take*info(d)
        stats['reveals'] += 1


def samples():
    stats = Counter()
    for k in range(2, 8):
        for D,skip in product((0, 2), (0, k//2)):
            count = 2**k + 2**(k-2)
            words = [trajectory(1+(j << D), D+2*k+skip)[D:] for j in range(count)]
            for length in sorted({1, k//2, k}):
                data = [(x[:k+skip], x[k+skip:k+skip+length]) for x in words]
                investigate(data, k, stats)
                # Select a low-credit part of the distribution deliberately.
                subset = [(x,y) for x,y in data if 2*sum(y) >= len(y)]
                assert subset
                investigate(subset, k, stats)
                stats['populations'] += 2
    assert stats['repeated'] and stats['nontrivial'] and stats['excluded']
    print('Entropy test populations, repeated initial words, reveals:',
          stats['populations'], stats['repeated'], stats['reveals'])
    print('Admitted projections, nontrivial projections, rejected hypotheses:',
          stats['admitted'], stats['nontrivial'], stats['excluded'])


if __name__ == '__main__':
    shapes()
    samples()
