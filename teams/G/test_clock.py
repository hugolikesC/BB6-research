"""Polynomial, matrix and literal prefix audits for the raw clock."""
import unittest
from collections import deque

from clock295 import Level, Summary, row, pairs
from clock_check import polynomial_check, parity_check
from source import Source, SEED, B


class ClockTests(unittest.TestCase):
    def test_polynomials(self):
        polynomial_check()
        parity_check()

    def test_level(self):
        F = Level()
        for n in range(1,220):
            self.assertEqual((F.n,F.a,F.b,F.c,F.z),
                             (n,B(n-1),B(n),B(n+1),B(n+2)))
            self.assertEqual(F.climb % 2, (F.b+1)%2)
            self.assertEqual(F.up().down(),F)
            F = F.up()

    def test_big_pair_power(self):
        F = Level()
        for _ in range(1198):
            F = F.up()
        A = Summary(4234515,100,23872222)
        k = (F.b-4)//2 + 1
        self.assertGreater(k,10**245)
        h = k//3
        m = 2**32
        total,x,duration = pairs(F,A,4,k,m)
        half,x1,part = pairs(F,A,4,h,m)
        rest,x2,tail = pairs(F,half,4+2*h,k-h,m)
        self.assertEqual((total,x,duration),(rest,x2,(part+tail)%m))
        self.assertEqual(x1,(4+2*h)%m)

    def test_pair_matrix(self):
        F = Level()
        for _ in range(13):
            F = F.up()
            for start in (2,3,F.b):
                A = Summary.fifo([4,4,12,26])
                k = (F.b-start)//2+1
                B0,x,dt = pairs(F,A,start,k)
                for m in (13,2**64):
                    self.assertEqual(pairs(F,A,start,k,m),
                                     (Summary(B0.q%m,B0.length%m,B0.moment%m),x%m,dt%m))
                clock,reg = 0,start
                for _ in range(k):
                    _,A,reg,delta = row(F,A,reg)
                    clock += delta
                self.assertEqual((A,reg,clock),(B0,x,dt))

    def test_early_trace(self):
        s = Source()
        Q = deque(SEED)
        F,A,x,T,i = Level(), Summary.fifo(Q), 4,53561,0
        while i < len(s.prefix):
            U,W,y,dt = row(F,A,x,Q[0])
            if x == F.b+1:
                Q.popleft()
                out = 1
            elif x > F.b+1:
                out = 1
            elif x == 1:
                self.assertLess(Q[0],F.b)
                Q[0] += 1
                out = 2
            else:
                out = 2
            self.assertEqual(dt%2,sum(s.prefix[i:i+out])%2)
            Q.extend(s.prefix[i:i+out])
            i += out
            self.assertEqual(W,Summary.fifo(Q))
            self.assertGreater(dt,0)
            T += dt
            if i == 4:
                self.assertEqual(T,53561+130489+9889418+30570500)
            F,A,x = U,W,y
        self.assertEqual(A.q,s.anchor)


if __name__=='__main__':
    unittest.main(verbosity=2)
