#!/usr/bin/env python3
"""Checks for the arithmetic duration computation.

These tests compare row costs with the unreduced formulas, event
composition with actual row sequences, and jumps with direct walks.
They do not require either terminal trace.
"""

from copy import copy
from random import Random
from types import SimpleNamespace

from clock8 import Clock
from residue8 import act, step, start_mass, delay, event, verify_finite
from clock295 import Level, Summary, row, pairs
from clock_check import polynomial_check
from replay import Scale
from rotation8 import check as check_ordered


def check_rows(levels, rnd):
    total = 0
    for F in levels[8:]:
        b, z = F.b, F.z
        for _ in range(17):
            cases = [
                ("up", b+2+rnd.randrange(900), 3),
                ("take", b+1, rnd.randrange(1, 4*z)),
                ("pair", rnd.randrange(2,b+1), 3),
                ("small", 1, rnd.randrange(1,b)),
                ("mid", 1, rnd.randrange(b+2,z-1)),
                ("large", 1, rnd.randrange(z+1,2*z-1)),
                ("gate", 1, 2*z+rnd.randrange(900)),
            ]
            for name, x, v in cases:
                A = Summary.fifo([v]+[rnd.randrange(1,z) for _ in range(rnd.randrange(4,20))])
                q, g = step(name, F.n%24, x&7, v&7, A.q&7, A.length&1)
                m, t = act(g, A.moment&1, 0)
                H, B, _, fee = row(F, A, x, v)
                assert t == fee&7
                if name != 'gate':
                    assert q == B.q&7 and m == B.moment&1
                    assert (B.length-H.n-A.length+F.n)%2 == 0
                total += 1
    print("Checked",total,"row actions against exact queue summaries.")


def reference(levels, n, t, v, offset, start):
    """Walk through an event by choosing each row from its exact register.

    Power the unreduced matrix of an ordinary run mod eight. Selection
    of the next branch uses the full register and true Fibonacci level.
    """
    F = levels[n-t+int(t>0)]
    x = 1 if t else F.b+1
    A = Summary(8*(v+30)+start_mass(n,t), 24+((F.n+offset)&1), start)
    time = 0
    kinds = []
    frontier = v
    took = False
    seen_pair = False
    for _ in range(100):
        if x in (1,F.b+1) and took:
            if not seen_pair:
                return None
            k = F.n-n-int(x==1)
            t1 = 0 if x>1 else 1+int((F.n-1)%3==2)
            assert (k>=1 and len(kinds)==t)
            assert A.q&7 == start_mass(n+k+t1,t1)
            return k,tuple(kinds),t1,A.moment&1,time&7
        if 2 <= x <= F.b:
            count = (F.b+2-x)//2
            A, xx, cost = pairs(F,A,x,count,8)
            x += 2*count
            assert xx == x&7
            seen_pair = took
            time += cost
            continue
        test = (x==1)
        if test:
            if frontier < F.b:
                kinds.append('small')
            elif F.b+2 <= frontier <= F.z-2:
                kinds.append('mid')
            elif F.z+1 <= frontier <= 2*F.z-2:
                kinds.append('large')
            else:
                return None
        if x == F.b+1:
            took = True
        F, A, x, cost = row(F,A,x,frontier)
        frontier += int(test)
        time += cost
    raise AssertionError("Unexpected event length")


def check_events(levels, rnd):
    totals = [0]*3
    types = set()
    for n in range(11,35):
        for t in range(3):
            if delay(n-t, (1+n//3-t)&1) != t:
                continue
            F = levels[n-t+int(t>0)]
            for _ in range(12):
                v = rnd.randrange(1, (2 if t else 8)*F.z)
                offset,start = rnd.randrange(2),rnd.randrange(2)
                result = reference(levels,n,t,v,offset,start)
                if result is None:
                    continue
                k, tests, t1, m, fee = result
                nxt, g = event(n%24,t,v&7,k,tests,offset)
                assert t1 == nxt and act(g,start,0) == (m,fee)
                totals[t] += 1
                types.update(tests)
    assert min(totals) >= 40 and types == {'small','mid','large'}
    print("Checked direct events with zero, one and two pending tests",totals)


def check_walk(rnd):
    f = Scale((7 << 2500)//5, 256)
    count = jumped = cycled = 0
    for offset in range(2):
        n0 = f.C//f.M+5
        reader = SimpleNamespace(n=n0,t=0,parity=(1+n0//3)%2)
        warm = SimpleNamespace(settle=lambda:None,reader=reader,n=n0,
                               q=start_mass(n0,0),m=1,time=6,offset=offset)
        base = Clock(warm,0,f)
        for _ in range(40):
            a = copy(base)
            a.n += rnd.randrange(5000)
            a.t = rnd.choice([t for t in range(3)
                              if delay(a.n-t,(1+a.n//3-t)&1) == t])
            a.p = (1+a.n//3-a.t)&1
            a.e = max(0,(a.n*f.M-f.C-a.t*f.M-rnd.randrange(160)*f.M)//f.S)
            a.y = a.n*f.M-f.C-a.e*f.S
            a.m, a.time = rnd.randrange(2), rnd.randrange(8)
            a.queries, a.partial = [], []
            a.check()
            b = copy(a)
            b.queries,b.partial = [],[]
            for _ in range(4):
                v, length = rnd.randrange(8), rnd.randrange(1,601)
                a.pairs(v, length)
                for i in range(length):
                    b.pair(v ^ (4*(i%2)))
                a.check()
                b.check()
                assert (a.n,a.t,a.y,a.e,a.i,a.p)==(b.n,b.t,b.y,b.e,b.i,b.p)
                count += length
            assert a.resolve(lambda *args:None)==b.resolve(lambda *args:None)
            jumped += a.integrated
            cycled += a.cycled
    assert min(jumped,cycled)>0
    print("Checked",count,"pairs,",jumped,"in synchronized windows and",cycled,"in high cycles.")


if __name__ == '__main__':
    rnd = Random(43902)
    levels = [None,Level()]
    for _ in range(60):
        levels.append(levels[-1].up())
    polynomial_check()
    verify_finite()
    check_rows(levels,rnd)
    check_events(levels,rnd)
    check_ordered()
    check_walk(rnd)
