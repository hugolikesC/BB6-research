"""Falsification and regression tests for the finite line 295 certificate.

All inputs are deterministic. These checks exercise alternative computations
and exact cut endpoints. The general proof is in RESULT.md.
"""

import unittest
from itertools import product
from collections import deque

from bounds import Bounds, P, N, floor_sum, separate
from source import ANCHOR, SEED, Source, B, H
from verify import CAP, WINDOW, Reader, hbit, delay, first_part, synchronize

if not __debug__:
    raise RuntimeError('Tests and certificate require assertions enabled.')


def literal(limit):
    """Produce uncompressed values using explicit tail removal and restoration.

    Unlike Source this uses a separate sum for the shorter tail and does
    not reuse the signed output offsets. No down/return pairs are elided.
    """
    live = deque(SEED)
    total = sum(live)
    n, x = 1, 4
    while limit > 0:
        if (limit & 255) == 0:
            assert total == sum(live)
        a, b, c, z = (B(n+j) for j in (-1, 0, 1, 2))
        level = n
        incoming = total
        if x > b+1:
            values = [(1, total+x-1)]
            n, x = n+1, x-(b+1)
        elif x == b+1:
            total -= live.popleft()
            values = [(1, incoming+z)]
            x = incoming-total+b+3
        elif x >= 2:
            v1 = 3*total+b+x-3
            values = [(3, v1), (1, total+v1+x+a+2)]
            x += 2
        else:
            v = live.popleft()
            tail = total-v
            if v < b:
                v1 = 3*tail+b+v-2
                values = [(3, v1), (1, tail+(v+1)+v1+a+2)]
                x = 2
            elif b+2 <= v <= z-2:
                values = [(1, incoming), (3, 3*(tail+incoming)+c+(v-b)-3)]
                x = 2
            elif z+1 <= v <= 2*z-2:
                v2 = tail+incoming+(v-b)-1
                q2 = tail+incoming+v2
                v3 = 7*q2+3*z+b+3*(v-z+1)-9
                values = [(1, incoming), (1, v2), (7, v3),
                          (1, q2+(v+1)+v3+a+4)]
                x = 4
            else:
                raise AssertionError(('unexpected literal test', n, v))
            live.appendleft(v+1)
            total += 1
        for d, v in values:
            live.append(v)
            total += v
            yield level, d, v, incoming
            limit -= 1
            if not limit:
                return


def after_take(n, v):
    """Direct width subtractions and repeated pair transitions, at small n."""
    n, x, t = n+1, v+2, 0
    while True:
        b = B(n)
        if x >= b+2:
            x -= b+1
            n += 1
        elif x == b+1:
            return n, t
        elif x == 1:
            t += 1
            # Both safe restart choices have even parity.
            x = 2
        else:
            x += 2


def advance_reference(b, n, y, p, u, count):
    """No fast paths. Use Fibonacci parity directly from n mod 3."""
    for _ in range(count):
        for d, width in ((3, 2), (1, 1)):
            p = (p+u) % 2
            k = 1+sum(y < cut for cut in b.cut[d])
            n += k
            t = 0
            if ((n+5) % 3 != 0) != bool((n+p) % 2):
                t = 1+(n % 3 == 2)
            n += t
            y += (k+t)*P-width*b.L
            assert y >= t*P
    return n, y, p, t


class CertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.s = Source()
        cls.b = Bounds(cls.s.anchor)

    def test_signed_floors(self):
        for count, den, step, base in product(range(9), range(1, 12),
                                               range(-10, 11), range(-12, 13)):
            self.assertEqual(floor_sum(count, den, step, base),
                             sum((base+i*step)//den for i in range(count)))
        # Force exact zero distance at both endpoint exponents.
        self.assertFalse(separate(0, self.b.L))
        self.assertFalse(separate(-(N-1)*self.b.L, self.b.L))

    def test_crossings_at_equalities_and_neighbours(self):
        for n in range(1, 128):
            self.assertEqual(H(n)-H(n-1), B(n)+1)
            self.assertEqual(hbit(n), H(n) % 2)
        for n in range(2, 14):
            for j in range(n+1, n+5):
                for delta in (-2, -1, 0, 1, 2):
                    v = H(j)-H(n)+delta
                    p = (H(n)+v) % 2
                    m = n+1
                    while H(m) <= H(n)+v:
                        m += 1
                    t = delay(m, p)
                    self.assertEqual((m+t, t), after_take(n, v))
                    if delta == 0:
                        self.assertEqual(m, j+1)

    def test_exact_entries_and_crossings(self):
        s, b = self.s, self.b
        n, t, p = first_part(SEED+tuple(s.prefix))
        self.assertEqual((n, t, p), (4486, 2, 0))
        r = Reader(b, n, t, p)
        it = literal(6144)
        for v in s.prefix:
            self.assertEqual(v, next(it)[2])
        i, e = ANCHOR, 0
        for run in s.runs:
            self.assertEqual((i,e), (run.index, run.exponent))
            for j in range(run.size):
                level, d, v, incoming = next(it)
                if i == ANCHOR:
                    self.assertEqual(incoming, s.anchor)
                self.assertEqual((level, d, v % 2),
                                 (run.level, 1 if j % 2 else run.d, run.parity))
                self.assertLessEqual(abs(v - ((d*s.anchor) << e)), (d*N) << e)
                for offset in range(t):
                    k = n-t+1+offset
                    a, z, w = B(k), B(k+2), v+offset
                    self.assertTrue(w < a or a+2 <= w <= z-2 or z+1 <= w <= 2*z-2)
                target = H(n)+v+t
                m = n+1
                while H(m) <= target:
                    m += 1
                p = (H(n)-t+v) % 2
                t = delay(m, p)
                n = m+t
                e += d.bit_length()
                r.advance(d, v % 2)
                self.assertEqual((r.n, r.t, r.p, r.y),
                                 (n, t, p, n*P-b.C-e*b.L))
                i += 1
                if i == 6144:
                    return
        self.fail('insufficient stream')

    def test_pair_skips_near_cuts(self):
        self.assertEqual(synchronize(self.b), 27)
        cuts = {0, P, CAP, 12*P, 79*P} | set(self.b.cut[3])
        points = {cut+eps for cut in cuts for eps in (-1, 0, 1) if cut+eps >= 0}
        totals = [0, 0]
        for residue, p, u, y, count in product(range(6), (0, 1), (0, 1), points,
                                             (2, 2*WINDOW, 2*WINDOW+1, 3*WINDOW, 143)):
            n = 5100+residue
            expected = advance_reference(self.b, n, y, p, u, count)
            r = Reader(self.b, n, 0, p)
            r.y = y
            r.pairs(u, count)
            self.assertEqual((r.n, r.y, r.p, r.t), expected)
            self.assertEqual(2*(r.cycles+r.synced)+r.individual, 2*count)
            totals[0] += r.cycles
            totals[1] += r.synced
        self.assertGreater(min(totals), 0)


if __name__ == '__main__':
    unittest.main(verbosity=2)
