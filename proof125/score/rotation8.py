#!/usr/bin/env python3
"""Ordered products for piecewise constant labels along integer rotations.

Each point carries one or more of the 32 actions defined in residue8.py.
The algorithm does not commute those actions. It induces on [0, step)
and descends a Euclidean algorithm, treating an arbitrary number of
interval queries in parallel.
"""

from bisect import bisect_right
from itertools import groupby
from random import Random

from residue8 import MUL, INV, POW


def pack(values):
    return sum(v << (5*i) for i, v in enumerate(values))


class Actions:
    def __init__(self, size):
        self.one = pack([1]*size)
        self.low = self.one*7
        self.high = self.one*24

    def product(self, a, b):
        if not a or not b:
            return a | b
        t = (a & self.low) + (b & self.low) + (((a >> 4) & (b >> 3) & self.one) << 2)
        return ((a ^ b) & self.high) | (t & self.low)

    def power(self, a, n):
        if not a or not (n & 7):
            return 0
        v = 0
        n &= 7
        while n:
            if n & 1:
                v = self.product(v, a)
            a = self.product(a, a)
            n >>= 1
        return v


def reflect(modulus, cuts, labels):
    return [0] + [modulus-x for x in reversed(cuts[1:])], labels[::-1]


def induce(group, n, a, cuts, labels):
    """Return interval labels for complete blocks and their prefix tables.

    In the next section a block begun at u, 0 <= u < a, has the ordered
    entries u, u+a, ... below n. As u increases, its entry j changes only
    at a cut c with quotient j and new residue c mod a. The cut n replaces
    the last active entry by the identity on shorter blocks.
    """
    q, r = divmod(n, a)
    changes = [(0, -1, 0)]
    for c, value in zip(cuts[1:]+[n], labels[1:]+[0]):
        j, u = divmod(c, a)
        if u:
            changes.append((u, j, value))
    changes.sort()
    # For exceptionally large Euclidean quotients, split the sequence
    # of indices only at actual change sites and keep run lengths.
    sparse = q > 64
    if sparse:
        stops = {0, q+1}
        for c in cuts + [n]:
            j = c // a
            stops.update((j, j+1))
        stops = sorted(stops)
        slots = {j: i for i, j in enumerate(stops)}
        positions = [j*a for j in stops[:-1]]
    else:
        stops = None
        positions = [a*j for j in range(q+1)]
    row = [labels[bisect_right(cuts, x)-1] if x < n else 0 for x in positions]
    sections, prefixes, boundaries, values = [], [], [], []
    mul = group.product
    for u, batch in groupby(changes, key=lambda t: t[0]):
        for _, j, value in batch:
            if j != -1:
                row[slots[j] if sparse else j] = value
        prefix = [0]
        if sparse:
            for i, g in enumerate(row):
                width = stops[i+1] - stops[i]
                prefix.append(mul(prefix[-1], group.power(g, width)))
            prefixes.append((prefix, tuple(row)))
        else:
            for g in row:
                prefix.append(mul(prefix[-1], g))
            prefixes.append((prefix, None))
        sections.append(u)
        if not values or values[-1] != prefix[-1]:
            boundaries.append(u)
            values.append(prefix[-1])
    return q, r, stops, sections, prefixes, boundaries, values


def ordered_products(n, a, cuts, labels, size, queries, progress=None):
    """For (x,k,j), compose column j along x through x+(k-1)a mod n."""
    assert n > 0 and cuts[0] == 0 and cuts[-1] < n
    assert len(cuts) == len(labels) and all(l < h for l, h in zip(cuts, cuts[1:]))
    a %= n
    group = Actions(size)
    answer = [0] * len(queries)
    pending = []
    for i, (x, k, col) in enumerate(queries):
        assert 0 <= x < n and k >= 0 and 0 <= col < size
        if not k:
            continue
        turns, y = divmod(x+k*a, n)
        pending.append((i, x, y, k, turns, 5*col, 0, 0))
    if a > n-a:
        a = n-a
        cuts, labels = reflect(n, cuts, labels)
        pending = [(i, n-1-x, n-1-y, k, k-t, j, l, r) for i,x,y,k,t,j,l,r in pending]
    depth = 0
    while pending:
        if progress is not None:
            progress(depth, len(pending), len(cuts), n.bit_length())
        if not a or len(cuts) == 1:
            for i, x, _, k, _, shift, left, right in pending:
                label = labels[bisect_right(cuts, x)-1]
                word = POW[(label >> shift) & 31][k & 7]
                answer[i] = MUL[MUL[left][word]][right]
            break
        q, r, stops, sections, rows, newcuts, newlabels = induce(group, n, a, cuts, labels)
        flip = r and r < a-r
        todo = []
        for i, x, y, k, turns, shift, left, right in pending:
            dx, u = divmod(x, a)
            dy, w = divmod(y, a)
            px, rx = rows[bisect_right(sections, u)-1]
            py, ry = rows[bisect_right(sections, w)-1]
            if stops is None:
                front = (px[dx] >> shift) & 31
                back = (py[dy] >> shift) & 31
            else:
                j = bisect_right(stops, dx)-1
                h = bisect_right(stops, dy)-1
                front = MUL[(px[j] >> shift) & 31][POW[(rx[j] >> shift) & 31][(dx-stops[j]) & 7]]
                back = MUL[(py[h] >> shift) & 31][POW[(ry[h] >> shift) & 31][(dy-stops[h]) & 7]]
            left = MUL[left][INV[front]]
            right = MUL[back][right]
            if turns:
                left = MUL[left][(px[-1] >> shift) & 31]
            if turns <= 1:
                answer[i] = MUL[left][right]
                continue
            start = u-r if u >= r else u-r+a
            # Only the first and last blocks may have been incomplete.
            # Keep both the point count and wrap count to avoid solving
            # another large division for each query at every level.
            count = turns-1
            wraps = (q-dx+(u<r)) + dy + count*(q+int(r != 0)) - k
            assert 0 <= wraps <= count
            if flip:
                start, w, wraps = a-1-start, a-1-w, count-wraps
            todo.append((i, start, w, count, wraps, shift, left, right))
        n, a = a, (r if flip else (a-r if r else 0))
        if flip:
            newcuts, newlabels = reflect(n, newcuts, newlabels)
        cuts, labels, pending = newcuts, newlabels, todo
        depth += 1
    return answer


def check():
    rnd = Random(418907)
    for _ in range(240):
        n = rnd.randrange(1, 770)
        a = rnd.randrange(0, n)
        if n > 65 and rnd.randrange(3) == 0:
            a = rnd.choice((1, n-1))
        size = rnd.randrange(1, 11)
        cuts = [0] + sorted(rnd.sample(range(1,n), rnd.randrange(min(n, 25))))
        values = [pack(rnd.randrange(32) for j in range(size)) for c in cuts]
        req = [(rnd.randrange(n), rnd.randrange(1200), rnd.randrange(size)) for j in range(12)]
        results = ordered_products(n, a, cuts, values, size, req)
        for (x,k,col), result in zip(req, results):
            direct = 0
            for _ in range(k):
                direct = MUL[direct][(values[bisect_right(cuts, x)-1] >> (5*col)) & 31]
                x = (x+a) % n
            assert result == direct, (n,a,k,col,result,direct)
    print("Ordered products agree with 2,880 direct orbit segments.")


if __name__ == '__main__':
    check()
