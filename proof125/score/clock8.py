#!/usr/bin/env python3
"""Numerical calculation of both exact clocks modulo eight.

The symbols q, l and m track the raw queue sum, length and first moment.
The reader’s state determines q mod 8 and l mod 2 after the warm phase.
All remaining dependence on m is one bit. The ordered product is needed
because the action of a row on that bit can change the cost of later rows.
"""

import argparse
from collections import deque
import json
from pathlib import Path
from time import monotonic

from residue8 import (ROOT, MUL, POW, act, step, pair_run, start_mass,
                      event, classify, crossing, delay, verify_finite)
from rotation8 import ordered_products, pack
from replay import Exact, Scale, raw

HERE = Path(__file__).resolve().parent
WINDOW = 20
CAP = 9
LOOKBACK = 40


class WarmClock:
    """A direct event simulation, using the *exact* small thresholds."""

    def __init__(self, info):
        self.n, self.a, self.b = 1, 0, 1
        self.x = info["x"]
        self.q = sum(info["seed"]) & 7
        self.offset = (len(info["seed"])-1) & 1
        self.m = sum(j*v for j,v in enumerate(reversed(info["seed"]))) & 1
        self.time = info["startup"] & 7
        self.reader = Exact(*info["pending"])
        for v in info["seed"]:
            self.read(v)

    @property
    def l(self):
        return (self.n+self.offset) & 1

    def row(self, name, v=0):
        self.q, g = step(name, self.n % 24, self.x & 7, v & 7, self.q, self.l)
        self.m, self.time = act(g, self.m, self.time)

    def settle(self):
        while self.x >= self.b+2:
            self.row('up')
            self.n += 1
            self.x -= self.b+1
            self.a, self.b = self.b, self.a+self.b+2
        if self.x >= 2 and self.x <= self.b:
            k = (self.b+2-self.x)//2
            x, self.q, g = pair_run(self.n%24, self.x & 7, self.q, self.l, k)
            self.m, self.time = act(g, self.m, self.time)
            self.x += 2*k
            assert self.x & 7 == x
            if self.x == self.b+2:
                self.settle()
        assert self.x in (1, self.b+1)

    def read(self, v):
        before = self.n
        self.settle()
        n,t = self.reader.n,self.reader.t
        assert self.n == n-t+int(t>0) and (t > 0) == (self.x == 1)
        self.reader.take(v)
        for _ in range(t):
            assert self.x == 1
            z = self.a + 2*self.b + 4
            if v < self.b:
                self.row('small', v)
                self.x = 2
            elif v < z:
                assert self.b+2 <= v <= z-2
                self.row('mid', v)
                self.x = 2
            else:
                assert z+1 <= v <= 2*z-2
                self.row('large', v)
                self.x = 4
            v += 1
            self.settle()
        assert self.n == n and self.x == self.b+1 and self.n >= before
        self.row('take', v)
        self.x = v+self.b+3


def window(f, residue):
    """Synchronize each lift. Retain exact thresholds of the next four events."""
    M, S = f.M, f.S
    cells = []
    z = 0
    while z < M:
        high = M-z-1
        common = None
        for lift in range(CAP):
            y, n, t = z+lift*M, residue+lift, 0
            for j in range(LOOKBACK):
                for bits in (2, 1):
                    for cut in f.cut[bits]:
                        if y < cut:
                            high = min(high, cut-y-1)
                    k = crossing(y, f, bits)
                    t = delay(n+k, 0)
                    n += k+t
                    y += (k+t)*M-bits*S
                    assert y >= t*M
                if lift < 5:
                    assert y+high < CAP*M
                    if (j+1) % WINDOW == 0:
                        assert y+high < 5*M
            if common is None:
                common = (n,t,y)
            assert common == (n,t,y), (residue, lift)
        # On the resulting small cell all timing decisions are constant.
        n, t, y = common
        calls = []
        for bits in (2, 1, 2, 1):
            for cut in f.cut[bits]:
                if y < cut:
                    high = min(high, cut-y-1)
            for i in range(t):
                for shift in (t+1-i, t-1-i):
                    cut = f.D[bits]+shift*M
                    if y < cut:
                        high = min(high, cut-y-1)
            k = crossing(y, f, bits)
            patterns = classify(y, f, t, bits)
            assert patterns == classify(y+high, f, t, bits)
            calls.append((n,t,k,patterns))
            t = delay(n+k, 0)
            n += k+t
            y += (k+t)*M-bits*S
        assert 0 <= high and len(cells) < 512
        cells.append((z, z+high+1, common, calls))
        z += high+1
    return cells


def word(calls, adjust, offset, v):
    values = (v, (6-v)&7, (v+4)&7, (10-v)&7)
    g = 0
    for (n,t,k,tests), a in zip(calls, values):
        j = (n+adjust) % 24
        t1, h = event(j, t, a, k, tests, offset)
        assert t1 == delay(n+k, 0)
        g = MUL[g][h]
    return g


def partitions(f, offset):
    cells = [window(f,r) for r in range(6)]
    result = []
    for h in range(24):
        # For each parity choose the corresponding template. The cuts
        # are merged before assigning the eight ordered products.
        rows = [cells[(-h+3*p)%6] for p in (0,1)]
        cuts = sorted({x[0] for row in rows for x in row})
        for z in cuts:
            actions = []
            for p, row in enumerate(rows):
                r = (-h+3*p)%6
                left, right, common, calls = next(cell for cell in row if cell[0]<=z<cell[1])
                for v in range(0,8,2):
                    actions.append(word(calls, -h-r, offset, v))
            code = pack(actions)
            if not result or result[-1][1] != code:
                result.append((h*f.M+z,code))
    return cells, [c for c,v in result], [v for c,v in result]


class Clock:
    def __init__(self, warm, base, f):
        warm.settle()
        self.n, self.t = warm.reader.n, warm.reader.t
        self.p, self.e, self.i = warm.reader.parity, 0, base
        assert warm.n == self.n - self.t + int(self.t>0)
        assert warm.q == start_mass(self.n, self.t)
        self.m, self.time = warm.m, warm.time
        self.offset = warm.offset
        self.f = f
        self.y = self.n*f.M - f.C
        self.cells, self.cuts, self.labels = partitions(f, self.offset)
        assert CAP*f.M >= f.D[2]+3*f.M
        assert (CAP+1)*f.M-2*f.S >= 3*f.M
        self.queries = []
        self.partial = []
        self.halted = False
        self.g = self.direct = self.integrated = self.cycled = 0
        self.check()

    def check(self):
        assert (1+self.n//3-self.t)%2 == self.p
        assert self.y == self.n*self.f.M-self.f.C-self.e*self.f.S
        assert self.y >= self.t*self.f.M

    def single(self, bits, v):
        if self.halted:
            return
        f,n,t,p,y = self.f, self.n,self.t,self.p,self.y
        if bits == 3 and t and y-t*f.M < f.hit:
            assert t == 1
            q = start_mass(n,t)
            _, h = step("gate", n%24, 1, v, q, (n+self.offset)&1)
            self.g = MUL[self.g][h]
            self.halted = True
            return
        k = crossing(y,f,bits)
        tests = classify(y,f,t,bits)
        t1, g = event(n%24,t,v,k,tests,self.offset)
        p ^= v & 1
        assert delay(n+k,p) == t1
        self.n, self.t, self.p = n+k+t1, t1, p
        self.y += (k+t1)*f.M-bits*f.S
        assert self.y >= t1*f.M
        self.g = MUL[self.g][g]
        self.i += 1
        self.e += bits
        self.direct += 1

    def pair(self, v):
        self.single(2,v)
        self.single(1,(6-v)&7)

    def skip_low(self, v, groups):
        """Walk the first window explicitly, then charge groups of two pairs."""
        n, y, p = self.n, self.y, self.p
        f = self.f
        modulus = 24*f.M
        origin = (y - (n % 24)*f.M) % modulus
        for i in range(LOOKBACK):
            self.pair(v ^ (4*(i&1)))
        self.queries.append((origin,groups,4*p+v//2))
        self.partial.append(self.g)
        self.g = 0
        # The last window has the same phase as an artificial lift at
        # origin-6*groups*S. Its image gives the exact final state.
        h,z = divmod((origin-6*groups*f.S) % modulus, f.M)
        r = (-h+3*p) % 6
        row = self.cells[r]
        left,right,(nn,t,yy),_ = next(cell for cell in row if cell[0] <= z < cell[1])
        self.y = yy+z-left
        delta = self.y-y + (3*LOOKBACK+6*groups)*f.S
        gain, rem = divmod(delta, f.M)
        assert not rem and (n+gain-nn+h+r)%24 == 0
        self.n, self.t = n+gain, t
        self.i += 4*groups
        self.e += 6*groups
        self.integrated += 2*groups

    def pairs(self, v, count):
        """The producer supplies v, 6-v, v+4, 2-v modulo 8, repeatedly."""
        start = self.i
        high = CAP*self.f.M
        seen, history = {}, []
        left = count
        effort = 0
        while left:
            effort += 1
            assert effort < 4096, (self.y//self.f.M, self.n%24, self.t, v, left.bit_length())
            if self.y >= high:
                key = self.n%24, self.t, self.p, v
                if key in seen:
                    j,n0,y0 = seen[key]
                    length = len(history)-j
                    gain, drift = self.n-n0, self.y-y0
                    assert length > 0 and length%2 == 0 and gain%24 == 0
                    times = left // length
                    if drift < 0:
                        times = min(times, (min(y for y,h in history[j:])-high)//(-drift))
                    if times:
                        cycle = 0
                        for y,h in history[j:]:
                            cycle = MUL[cycle][h]
                        self.g = MUL[self.g][POW[cycle][times&7]]
                        self.n += gain*times
                        self.y += drift*times
                        self.i += 2*length*times
                        self.e += 3*length*times
                        self.cycled += length*times
                        left -= length*times
                        seen.clear()
                        history.clear()
                        continue
                seen[key] = (len(history),self.n,self.y)
                y0, g0 = self.y,self.g
                self.g = 0
                self.pair(v)
                history.append((y0,self.g))
                self.g = MUL[g0][self.g]
            else:
                seen.clear()
                history.clear()
                if self.y < 5*self.f.M and v%2 == 0 and left >= LOOKBACK+2:
                    groups = (left-LOOKBACK)//2
                    self.skip_low(v,groups)
                    left -= LOOKBACK+2*groups
                    continue
                self.pair(v)
            v ^= 4
            left -= 1
        assert self.i == start+2*count

    def resolve(self, log):
        def progress(d,q,c,b):
            if d%250 == 0:
                log("Euclidean stage",d,"remaining queries",q,"cells",c,"modulus bits",b)
        answers = ordered_products(24*self.f.M,-6*self.f.S,self.cuts,self.labels,
                                   8,self.queries,progress)
        result = 0
        for before,word in zip(self.partial, answers):
            result = MUL[MUL[result][before]][word]
        result = MUL[result][self.g]
        return act(result, self.m, self.time)


def producer(line, log, extra=0):
    """Use exact live entries through the anchor, then only their residues."""
    info = raw(line)
    data = json.loads((ROOT / f"review/family/{line}.json").read_text())
    target = 20480 if line == 125 else 3072
    precision = (13050 if line == 125 else 850)+extra
    warm = WarmClock(info)
    front = deque(info["seed"])
    n,x,a,b,q,i = 1, info["x"], 0,1,sum(front),0
    post = None

    def emit(bits,k,correction=0):
        nonlocal q,i
        v = ((1<<bits)-1)*q+k
        if post is None:
            warm.read(v)
            front.append(v)
            q += v+correction
        else:
            assert abs(k) < post.f.H and abs(k+correction) < post.f.H
            post.single(bits,v&7)
            q = (q+v+correction) & 7
        i += 1

    while n <= data["terminal"]:
        if post is None and i>=target:
            assert q == sum(front) and i == data["anchor"]
            assert warm.reader.n == data["warm_n"] and warm.reader.t == data["warm_t"]
            log("Warm anchor", i, "queue bits",q.bit_length(),"reader",warm.reader.n)
            post = Clock(warm,i,Scale(q,precision))
            log("Clock partition",len(post.cuts),"cells")
            q &= 7
        c,z = a+b+2,a+2*b+4
        if x >= b+2:
            emit(1,x-1)
            n,x,a,b = n+1,x-b-1,b,c
        elif x == b+1:
            v = front.popleft()
            emit(1,z,-v)
            x = v+b+3
        elif x >= 2:
            emit(2,b+x-3)
            emit(1,x+a+2)
            x += 2
            if post is not None and x <= b:
                assert 2*b+4 < post.f.H
                j = (b+2-x)//2
                assert q == (2*b+a+3*x-10)&7
                v = (3*q+b+x-3)&7
                assert ((q+v+x+a+2)&7) == ((6-v)&7)
                post.pairs(v,j)
                i += 2*j
                q = (q+6*j)&7
                x += 2*j
        else:
            assert x==1
            v = front[0]
            front[0] += 1
            if v<b:
                emit(2,b-2*v-2,1)
                emit(1,a+2)
                x = 2
            else:
                assert v>=b+2
                emit(1,0,-v)
                if v<=z-2:
                    emit(2,c+v-b-3,v+1)
                    x = 2
                else:
                    assert z+1 <= v <= 2*z-2
                    emit(1,v-b-1)
                    emit(3,b+3*v-6,v+1)
                    emit(1,a+4)
                    x = 4
                    if post is not None and post.halted:
                        break
    assert post is not None and post.halted
    post.check()
    assert n == data["terminal"] and post.n == data["reader"]
    assert post.t == 1 and post.i == data["output"] == i-2
    assert post.e == data["exponent"]
    assert post.n+100 < post.f.H and i*8+1000 < post.f.H and post.e < 3*i
    assert len(front) == len(info["seed"])+data["anchor"]-data["consumed"] > 0
    assert post.i == data["anchor"]+post.direct+2*(post.cycled+post.integrated)
    return post


def solve(line, verbose, extra=0):
    start = monotonic()

    def log(*args):
        if verbose:
            print(f"{monotonic()-start:.2f}s", *args, flush=True)

    verify_finite()
    trace = producer(line, log, extra)
    log("Ordered queries",len(trace.queries),"direct read count",trace.direct)
    m, t = trace.resolve(log)
    log("Complete")
    return dict(line=line, time_mod_8=t, terminal_moment_mod_2=m,
                ordered_queries=len(trace.queries), direct_post_anchor_reads=trace.direct,
                ordered_pairs_bit_length=trace.integrated.bit_length(),
                cyclic_pairs_bit_length=trace.cycled.bit_length())


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("line", type=int, choices=(125,295))
    ap.add_argument("--verbose", "-v", action="store_true")
    ap.add_argument("--alternate", action="store_true",
                    help="increase precision and use a 60-pair synchronization window")
    args = ap.parse_args()
    if args.alternate:
        LOOKBACK = 60
    result = solve(args.line,args.verbose,20 if args.alternate else 0)
    expected = json.loads((HERE/"clock8.json").read_text())[str(args.line)]
    for key in (("line","time_mod_8","terminal_moment_mod_2") if args.alternate else expected):
        assert result[key] == expected[key]
    print(json.dumps(result, indent=2))
