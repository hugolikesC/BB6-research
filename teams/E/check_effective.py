#!/usr/bin/env python3
"""Exact finite checks of the combinatorial and algebraic steps in effective.md."""
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import product, combinations
from math import lcm
from random import Random
import json

from check import direct, score, Q, v2


def factors(w,m):
    # Full words encoded as m-bit integers, including leading zeroes.
    mask = (1 << m)-1
    out, value = [], 0
    for j,bit in enumerate(w):
        value = ((value << 1) | bit) & mask
        if j+1 >= m:
            out.append(value)
    return out


def return_word(edges,v):
    queue = deque([(v,b"")])
    visited = {v}
    while queue:
        u,x = queue.popleft()
        for w,y in edges[u]:
            if v == w:
                return x+y
            if w not in visited:
                visited.add(w)
                queue.append((w,x+y))
    return None


def check_graph(w,n,tally,extra=False):
    assert n >= 3 and len(w)%n == 0
    H = len(w)//n
    k = (len(set(factors(w,n)))+n-1)//n
    s = 2*k+3
    for m in range(n//2,n):
        walk = factors(w,m)
        outgoing = defaultdict(set)
        for a,b in zip(walk,walk[1:]):
            outgoing[a].add(b)
        marks = {a for a,outs in outgoing.items() if len(outs) > 1}
        if len(marks) <= 2*k+1:
            break
    assert len(marks) <= 2*k+1
    marks.update([walk[0],walk[-1]])
    assert len(marks) <= s
    assert len(set(walk)) <= (k+1)*n
    cuts = [i for i,a in enumerate(walk) if a in marks]
    assert cuts[0] == 0 and cuts[-1] == len(w)-m
    chunks, seen = [], {}
    short = defaultdict(list)
    for start,end in zip(cuts,cuts[1:]):
        v,u = walk[start],walk[end]
        x = w[start:end]
        assert end-start <= (k+1)*n
        key = (v,walk[start+1])
        assert seen.setdefault(key,(u,x)) == (u,x)
        small = 32*s*len(x) < n
        chunks.append((v,u,x,small))
        if small and (u,x) not in short[v]:
            short[v].append((u,x))
    assert len(seen) <= 2*s
    # Reachability from each mark in the short-edge graph.
    reachable = {}
    for v in marks:
        r = {v}
        todo = [v]
        while todo:
            a = todo.pop()
            for b,_ in short[a]:
                if b not in r:
                    r.add(b)
                    todo.append(b)
        reachable[v] = r
    component = {v:min(u for u in reachable[v] if v in reachable[u]) for v in marks}
    periodic = {}
    for v in marks:
        period = return_word(short,v)
        if period:
            h = len(period)
            assert 32*h <= n
            P = (period*(1+m//h))[:m]
            assert factors(P,m) == [v]
            periodic[v] = score(period)/(1-Q**h)
    tape, terms, labels = [], [], {}
    a = 0
    def term(sign,shift,name,value):
        assert labels.setdefault(name,value) == value
        assert 0 <= value <= 1 and value.denominator%2
        assert value.denominator <= 3**((k+2)*n)
        terms.append((sign,shift,value))
    j = 0
    while j < len(chunks):
        v,u,x,small = chunks[j]
        if small and component[v] == component[u]:
            start = v
            end = j
            piece = bytearray()
            while end < len(chunks):
                v,u,x,small = chunks[end]
                if not small or component[v] != component[u]:
                    break
                assert periodic[v] == score(x)+Q**len(x)*periodic[u]
                piece.extend(x)
                end += 1
            last = chunks[end-1][1]
            z = bytes(piece)
            assert periodic[start]-Q**len(z)*periodic[last] == score(z)
            term(1,a,("p",start),periodic[start])
            term(-1,a+len(z),("p",last),periodic[last])
            tally["collapsed_paths"] += 1
            tally["collapsed_edges"] += end-j
            tally["different_endpoints"] += start != last
            tally["periodic_ends_at_cut"] += ((a+len(z)) % n == 0)
            tally["periodic_crosses_cut"] += a//n < (a+len(z)-1)//n
            j = end
        else:
            z = x
            term(1,a,("e",v,u,x),score(x))
            tally["short_crossings" if small else "long_edges"] += 1
            j += 1
        tape.append(z)
        a += len(z)
    assert a == len(w)-m
    tape.append(w[a:])
    term(1,a,("terminal",),score(w[a:]))
    assert len(labels) <= 3*s+1 and b"".join(tape) == w
    assert max(Counter(shift//n for _,shift,_ in terms).values()) <= 1000*(s+1)**2
    full = score(w)
    for h in range(1,H+1):
        val = sum(sign*Q**e*y for sign,e,y in terms if e < h*n)
        assert 0 <= val <= 1 and val.denominator%2
        diff = full-val
        assert diff == 0 or v2(abs(diff.numerator)) >= h*n
        if extra:
            assert v2((8-val).numerator) >= h*n
        tally["truncations"] += 1
    assert val == full
    tally["words"] += 1


def test_graph():
    tally = Counter()
    for length in range(3,10):
        for n in range(3,length+1):
            if length%n == 0:
                for w in product(range(2),repeat=length):
                    check_graph(bytes(w),n,tally)
    for n,H in [(4,60),(12,11),(40,9),(89,15)]:
        check_graph(direct(8,n*H)[0],n,tally,True)
    # Long runs with exact cuts, periodic phases, two disjoint cycles.
    n = 2048
    a,b = b"\0",b"\1"
    for w in [a*(3*n), (a+b)*(2*n), a*n+b*(2*n)+a*n,
              a*(n+n//2)+b*(n+n//2), (a+b)*n+(b+a)*n,
              ((a+a+b)*n)[:2*n]+((a+b+b)*n)[:2*n],
              (a+b)*(n+1)+b*(n-2), a*(n//2+1)+b*(2*n-1)+a*(n//2)]:
        check_graph(w,n,tally)
    # Two adjacent branching vertices without a short return path.
    rng = Random(302)
    def random_bits(k):
        return bytes(rng.randrange(2) for _ in range(k))
    m = n//2
    u = random_bits(m)
    v = u[1:]+a
    check_graph(u+a+a+random_bits(m-2)+u+b+random_bits(m-1)+
                v+b+random_bits(m-1)+random_bits(n),n,tally)
    assert all(tally[t] for t in ("short_crossings","collapsed_paths","different_endpoints",
                                   "periodic_ends_at_cut","periodic_crosses_cut"))
    return dict(tally)


def abs2(x):
    if not x:
        return F(0)
    return F(2)**(v2(x.denominator)-v2(abs(x.numerator)))


def denominator_checks():
    rng = Random(912)
    count = 0
    for _ in range(400):
        ys = [F(rng.randint(-22,22),2*rng.randint(1,30)+1) for i in range(3)]
        coefficients = [F(rng.randint(-100,100),rng.randint(1,40)) for _ in range(4)]
        shifts = [rng.randint(-64,60) for _ in coefficients]
        powers = [[rng.randint(0,3) for _ in ys] for _ in coefficients]
        d = max(map(sum,powers))
        den = lcm(*(a.denominator for a in coefficients))
        y_den = 1
        for y in ys:
            y_den *= y.denominator**d
        p = 0
        for c,h,row in zip(coefficients,shifts,powers):
            t = c*Q**h
            for y,k in zip(ys,row):
                t *= y**k
            p += t
        if not p:
            continue
        # No denominator penalty from negative shifts in the joint norm.
        bound = den * 3**max(0,max(shifts)) * y_den
        assert abs(p)*abs2(p)*bound >= 1
        assert (p*bound*2**max(0,-min(shifts))).denominator == 1
        count += 1
    return count


def shift_checks():
    # Gamma = Z^3 in this example. The scale of (a,b,c) is a+sqrt(2)b.
    # c encodes unbounded but sublinear differences. Quotient by tau=(1,0,0).
    # Find the normalized representative by integer square comparison.
    from math import isqrt
    def lift(p):
        b,c = p
        x = isqrt(2*b*b)
        f = x if b >= 0 else -x-1
        return (-f,b,c)
    S = [(0,0),(-2,1),(3,-2),(0,1)]
    U = {(0,0)}
    m = 0
    while True:
        W = {(u+a,v+b) for u,v in U for a,b in S}
        if 4*len(W) <= 5*len(U):
            break
        U, m = W, m+1
        assert len(U) <= (m+1)**len(S)
    for b,c in U | W:
        a,_,_ = lift((b,c))
        # Integer tests of 0 <= a+sqrt(2)b < 1.
        if b > 0:
            assert (-a)**2 < 2*b*b < (1-a)**2
        elif b < 0:
            assert (a-1)**2 < 2*b*b < a*a
        else:
            assert a == 0
    for u in U:
        for h in S:
            dest = (u[0]+h[0],u[1]+h[1])
            carry = lift(u)[0]+lift(h)[0]-lift(dest)[0]
            assert dest in W and carry in (0,1)
    T = 200
    # Two rows, four columns, a=3/4 and at most 3 extra scales.
    assert 2*len(W)*(T+3) < 4*len(U)*(3*T//4)
    return dict(generators=len(S),steps=m,cosets=len(U),expanded_cosets=len(W))


def determinant(M):
    if not M:
        return 1
    return sum((-1)**j*c*determinant([row[:j]+row[j+1:] for row in M[1:]])
               for j,c in enumerate(M[0]) if c)


def matmul(M,N):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*N)] for row in M]


def rank_checks():
    results = {}
    for s in range(2,6):
        # In the algebra Q[Y]/(Y^s-g^s), multiplication by Y-g has
        # rank s-1. The complementary geometric sum has rank 1.
        g = 2
        A = [[int(i == j+1) + g**s*int(i == 0 and j == s-1)
              for j in range(s)] for i in range(s)]
        I = [[int(i == j) for j in range(s)] for i in range(s)]
        B = [[x-g*y for x,y in zip(r,t)] for r,t in zip(A,I)]
        # The Horner step multiplies by A and adds g^j I.
        C = [[0]*s for _ in range(s)]
        for j in range(s):
            C = [[x*g**j+y for x,y in zip(r,t)] for r,t in zip(I,matmul(A,C))]
        assert matmul(B,C) == [[0]*s]*s
        for M,r in [(B,s-1),(C,1),(I,s)]:
            picks = list(combinations(range(s),r))
            choices = [(rows,cols) for rows in picks for cols in picks
                       if determinant([[M[i][j] for j in cols] for i in rows])]
            assert choices
            if r < s:
                more = list(combinations(range(s),r+1))
                assert not any(determinant([[M[i][j] for j in cols] for i in rows])
                               for rows in more for cols in more)
            rows,cols = choices[0]
            J = [[M[i][j] for j in cols] for i in rows]
            D = determinant(J)
            adj = [[(-1)**(i+j)*determinant(
                        [[J[a][b] for b in range(r) if b != i]
                         for a in range(r) if a != j]) for j in range(r)]
                   for i in range(r)]
            colmat = [[M[i][j] for j in cols] for i in range(s)]
            H = matmul(colmat,adj)
            Z = [[D*int(i == j) - (H[i][rows.index(j)] if j in rows else 0)
                  for j in range(s)] for i in range(s)]
            assert all(Z[i] == [0]*s for i in rows)
            assert matmul(Z,M) == [[0]*s]*s
            # r/s < 1 - log_3 2 iff 3^(s-r) > 2^s.
            key = f"{s},{r}"
            results[key] = "real" if 3**(s-r) > 2**s else "2-adic"
    assert set(results.values()) == {"real","2-adic"}
    return results


if __name__ == "__main__":
    assert __debug__
    print(json.dumps({"graph": test_graph(), "joint_denominator_tests": denominator_checks(),
                      "shift_boxes": shift_checks(), "rank_cases": rank_checks()},indent=2))
