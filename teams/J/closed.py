#!/usr/bin/env python3
"""Independent closed evaluation of the reader used by the chart certificates.

Inputs and outputs are integers. The returned level increments allow caller
checks against y = n*M - C - e*P without reconstructing n by division.
"""
from bisect import bisect_right
from collections import Counter

from charts import Params, TAU


class Lookup:
    def __init__(self, params, rows):
        self.lo = [params.ev(x) for x, _, _, _, _ in rows]
        self.leaves = []
        for _, _, r, h, t in rows:
            assert h.p == h.d == 0
            self.leaves.append((r, h.m, t))

    def at(self, y):
        i = bisect_right(self.lo, y) - 1
        assert i >= 0
        return self.leaves[i]


def period(p, u, r):
    """Cycle data for the first-crossing high region, or no cycle at this residue."""
    i, dn, need = r, 0, 5*p.m
    for n in (1, 2, 3):
        need = max(need, 5*p.m + 3*(n-1)*p.p - dn*p.m)
        for _ in (2, 1):
            t = TAU[(i+1+3*u) % 6]
            i = (i+1+3*u+t) % 6
            dn += t+1
        if i == r:
            return n, dn, t, need, dn*p.m-3*n*p.p
    return None


class Closed:
    def __init__(self, p):
        self.params = p
        self.m, self.p = p.m, p.p
        self.bits = p.p.bit_length() - 1
        assert p.p == (1 << self.bits)
        self.cap = 5*p.m
        self.modulus = 6*p.m
        self.drift = self.modulus-3*p.p
        self.gate = p.d7-p.m-p.p
        self.cuts = ((), (p.m,), (p.d+p.m, p.d-p.m),
                     (p.d7+p.m, p.d7-p.m, p.d7-p.m-p.p, p.d7-2*p.m-p.a))
        self.periods = [[period(p, u, r) for r in range(6)] for u in (0, 1)]
        assert self.cap >= p.d+p.m and self.cap >= 2*p.p and self.drift > 0
        # The generating script verifies a finite exact cover. The Lean proof
        # is independent of these Python checks.
        section = p.section()
        assert p.slices(section)
        self.even = Lookup(p, section)
        rows = [p.odd_rows(r) for r in range(6)]
        for r in range(6):
            assert p.odd_slices(rows, r)
        self.odd = [Lookup(p, row) for row in rows]
        self.work = Counter()

    @classmethod
    def line(cls, line):
        return cls(Params(line))

    def tick(self, s, b, u):
        """One ordinary cursor tick. None denotes an actual gate comparison."""
        r, y, t = s
        assert b in (1, 2, 3)
        if b == 3 and t > 0 and y < t*self.m+self.gate:
            return None, 0
        k = 1 + sum(y < h for h in self.cuts[b])
        j = (r+k+3*u) % 6
        d = TAU[j]
        return ((j+d) % 6, y+(k+d)*self.m-b*self.p, d), k+d

    def direct_pair(self, s, u):
        a, k = self.tick(s, 2, u)
        b, l = self.tick(a, 1, u)
        return b, k+l

    def run(self, s, u, n):
        """Return (cursor, level increment) after n copies of the indicated pair."""
        assert n >= 0 and u in (0, 1)
        start_y, length = s[1], n
        levels = steps = 0
        while n:
            steps += 1
            if steps > 80:
                raise ValueError("Reference Lean fuel exhausted in test")
            r, y, t = s
            assert 0 <= r < 6 and y >= 0
            if y >= self.cap:
                info = self.periods[u][r]
                if info:
                    size, k, nt, need, delta = info
                    if y >= need and n >= size:
                        reps = n//size
                        if delta < 0:
                            reps = min(reps, (y-need)//(-delta)+1)
                        assert reps > 0 and y+(reps-1)*delta >= need
                        s = r, y+reps*delta, nt
                        levels += reps*k
                        n -= reps*size
                        self.work["high"] += 1
                        continue
            elif not u and n >= 20:
                q, z = divmod(y-r*self.m-((3*n) << self.bits), self.modulus)
                r1, offset, t1 = self.even.at(z)
                levels += offset-r-6*q
                s = r1, z+offset*self.m, t1
                self.work["even"] += 1
                break
            elif u:
                nr, offset, rank = self.odd[r].at(y)
                if rank < n:
                    levels += 6*n+offset
                    s = nr, y+offset*self.m+n*self.drift, 2
                    self.work["odd"] += 1
                    break
            s, k = self.direct_pair(s, u)
            levels += k
            n -= 1
            self.work["single_pair"] += 1
        self.work["max_steps"] = max(self.work["max_steps"], steps)
        self.work["runs"] += 1
        assert s[1] == start_y+levels*self.m-((3*length) << self.bits)
        return s, levels
