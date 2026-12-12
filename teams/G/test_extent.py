"""Independent challenges to the sparse sum and score suffix in SIZE.md."""
from collections import deque
import unittest
from fractions import Fraction

from aging import check_cases, leading_bounds
from bounds import N
from extent import leading

from extent import Offsets, sparse, sparse_mod, fib_mod, late_sum_mod, length_mod, score_mod
from source import B, SEED, FINAL_LEVEL
from verify import check


def iterate_pairs(q, x, a, b, k, m):
    """Power the affine update with a moving x by repeated doubling.

    A block sends (q,x) to (u*q+w*x+z, x+delta). This algorithm
    uses no division by seven and is valid when the modulus is even.
    """
    if m & (m-1) == 0:
        needed = (m.bit_length()+1)//3
        if k > needed:
            q,x,k = 0,x+2*(k-needed),needed
    u,w,z,delta = 8,3,a+2*b-4,2
    while k:
        if k & 1:
            q,x = (u*q+w*x+z)%m,x+delta
        u,w,z,delta = u*u%m,(u+1)*w%m,((u+1)*z+w*delta)%m,2*delta
        k >>= 1
    return q,x


def alternative(s, m):
    """Replay by whole rows. Only the exact early values are shared.

    The original emitted sum is accumulated directly, even across a
    temporary pop. No signed correction ledger or batch list is read.
    """
    queue = deque(SEED+tuple(s.prefix))
    q = emitted = sum(SEED)
    n,x,i,g = 1,4,0,0
    pop = 0
    while n <= FINAL_LEVEL:
        a,b,c,z = (B(n+j) for j in (-1,0,1,2))
        assert pop < 4+i
        if x >= b+2:
            v = q+x-1
            emitted,q = (emitted+v)%m,(q+v)%m
            i,g,n,x = i+1,g+1,n+1,x-b-1
        elif x == b+1:
            head = queue.popleft()
            pop += 1
            v = q+z
            emitted,q = (emitted+v)%m,(q-head+v)%m
            i,g,x = i+1,g+1,head+b+3
        elif x >= 2:
            k = (b-x)//2+1
            before = q
            q,x = iterate_pairs(q,x,a,b,k,m)
            emitted = (emitted+q-before)%m
            i,g = i+2*k,g+3*k
        else:
            head = queue[0]
            queue[0] += 1
            tail = q-head
            if head < b:
                u = 3*tail+b+head-2
                v = q+1+u+a+2
                values,x,shift = u+v,2,3
            elif b+2 <= head <= z-2:
                u = q
                v = 3*(tail+u)+c+(head-b)-3
                values,x,shift = u+v,2,3
            else:
                assert z+1 <= head <= 2*z-2
                u = q
                v = tail+u+head-b-1
                if n == FINAL_LEVEL:
                    return i+2,g+2,(emitted+u+v)%m
                w = 7*(tail+u+v)+3*z+b+3*(head-z+1)-9
                r = q+1+u+v+w+a+4
                values,x,shift = u+v+w+r,4,6
            q,emitted = (q+values+1)%m,(emitted+values)%m
            i,g = i+(shift//3)*2,g+shift
    raise AssertionError('missing final producer step')


class SizeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.i, cls.e, cls.n, _ = check(False)
        cls.s = Offsets()
        cls.terms = sparse(cls.s)
        cls.L = cls.i+4

    def test_pairs(self):
        for k in (1,2,3,16,100,222):
            for m in (3,16,49,1000,2**64):
                q,x = 201,3
                for _ in range(k):
                    q,x = (8*q+3*x+497)%m,x+2
                self.assertEqual((q,x),iterate_pairs(201,3,101,200,k,m))

    def test_sparse(self):
        for m in (10**18*98,2**2048):
            i,g,a = alternative(self.s,m)
            self.assertEqual((i,g), (self.i,self.e+self.s.g0))
            self.assertEqual(a, sparse_mod(self.terms,m))
        self.assertEqual(length_mod(self.terms,self.n,self.L,self.s.g0,10**18),
                         (158623904507203207,158623904507203217,317247809014406436))

    def test_position_weights(self):
        self.assertEqual(check_cases(),2100)
        high_score, high_time = leading_bounds()
        lo,hi = self.s.anchor-2*N,self.s.anchor+2*N
        self.assertEqual(high_score>>1000,int(leading(16*lo,16*hi,3072),16))
        self.assertEqual(high_time>>1000,int(leading(Fraction(3200*lo*lo,3),
                                                   Fraction(3200*hi*hi,3),6146),16))
        self.assertEqual((self.n%6,sparse_mod(self.terms,2)),(4,0))

    def test_suffix(self):
        n = self.n
        bits = 2048
        mod = 1 << bits
        # Recompute from the most recent pairs, from two unrelated sums.
        a,b,c = (fib_mod(n+j,mod)-2 for j in (1,2,3))
        for start in (0, 132937):
            q = start
            for j in reversed(range(700)):
                x = b-2*j
                first = 3*q+b+x-3
                second = q+first+x+a+2
                q = (q+first+second)%mod
            q = (2*q+b+1)%mod
            self.assertEqual(q,late_sum_mod(n,bits))
            old = alternative(self.s,mod)[2]
            length = fib_mod(n+4,mod)-4-old-2*self.L
            tail_ones = fib_mod(n+4,mod)-2+n+n%2+2
            # The group's independent tail expression before simplification.
            sigma = (16*q-4*c+length+17+tail_ones)%mod
            self.assertEqual(sigma,score_mod(self.terms,n,self.L,bits))

    def test_potential_early(self):
        # At each checkpoint compare the potential identities with an
        # ordinary, exact queue. No read recurrence or long runs used.
        n,x,G,pops = 1,4,0,0
        q = deque(SEED)
        total = 46
        e = 0
        for _ in range(1600):
            self.assertEqual(B(n+1)+x+total+len(q),57+sum(self.s.prefix[:e])+2*e)
            self.assertEqual(2*G+n+4,2*e+len(q)+1)
            self.assertEqual(len(q)+pops,e+4)
            b = B(n)
            if x >= b+2:
                n,x,shift,add = n+1,x-b-1,1,1
            elif x == b+1:
                v = q.popleft()
                pops += 1
                total -= v
                x,shift,add = v+b+3,1,1
            elif x >= 2:
                x,shift,add = x+2,3,2
            else:
                assert q[0]<b
                total += 1
                q[0] += 1
                x,shift,add = 2,3,2
            G += shift
            for _ in range(add):
                if e >= len(self.s.prefix):
                    self.assertEqual(G,self.s.g0)
                    return
                v = self.s.prefix[e]
                total += v
                q.append(v)
                e += 1
            if e == len(self.s.prefix):
                self.assertEqual(G,self.s.g0)
                return
        self.fail('missing anchor')


if __name__=='__main__':
    unittest.main(verbosity=2)
