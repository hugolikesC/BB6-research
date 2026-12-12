#!/usr/bin/env python3
"""Finite arithmetic and graph checks for filters.md. All margins are rational."""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd, lcm
import json

from check import direct, v2
from check_certificates import lift_to_loss


def digits(x,B,L=0):
    out = []
    while x or len(out) < L:
        x,d = divmod(x,B)
        out.append(d)
    return tuple(reversed(out))


def value(text,B):
    x = 0
    for d in text:
        x = B*x+d
    return x


def split(P,B):
    part = 1
    while gcd(P,B) > 1:
        d = gcd(P,B)
        P //= d
        part *= d
    return part,P


def edge(s,d):
    # Complete automaton, containing a memoryless part and a cyclic part.
    u,v = s
    return ((d+v//2) % 2,(v+1+d) % 3)


def augment(s,w,B,M,D):
    q,r,j = s
    for d in w:
        q,r,j = edge(q,d),(B*r+d)%M,(j+1)%D
    return q,r,j


def reachable(start,B,M,D):
    paths = {start:()}
    todo = deque([start])
    while todo:
        s = todo.popleft()
        for d in range(B):
            t = augment(s,(d,),B,M,D)
            if t not in paths:
                paths[t] = paths[s]+(d,)
                todo.append(t)
    return paths


def insertions():
    tests = distinct_ranks = 0
    for B in (2,4,6,10,12):
        states = list(product(range(2),range(3)))
        # On all states each nonempty word has image of size at most 3.
        # In each closed component the v part is always permuted.
        W = (0,)
        C = min(({q for q,_,_ in reachable((s,0,0),B,1,1)} for s in states),key=len)
        rank = {len({augment((s,0,0),w,B,1,1)[0] for s in C})
                for w in product(range(B),repeat=2)}
        assert rank == {3}
        assert len({edge(s,0) for s in C}) == 3
        assert all({q for q,_,_ in reachable((s,0,0),B,1,1)} == C for s in C)
        distinct_ranks += len(C)
        for P,D,credit in product((1,12,42,55),(1,3),(0,4,8)):
            part,M = split(P,B)
            A,R = (B-1,0,1),(B-1,1,0)
            suffix = W+R
            x = value(A+suffix,B)
            common = lcm(part,B**len(suffix))
            k = v2(common)
            z,m = lift_to_loss(x,k,credit,common >> k)
            L = len(suffix)
            while B**L % (common*(1 << m)):
                L += 1
            pad = digits((x+common*z) % B**L,B,L)
            assert pad[-len(suffix):] == suffix
            V = pad[:-len(suffix)]
            for state in sorted(C):
                origin = (state,value(A,B)%M,len(A)%D)
                paths = reachable(origin,B,M,D)
                old = augment(origin,W,B,M,D)
                possible = [path for s,path in paths.items()
                            if augment(s,V+W,B,M,D) == old]
                assert possible
                U = min(possible,key=len)
                assert len(U) < len(paths)
                y = value(A+U+V+suffix,B)
                assert (x-y)%P == 0 and (len(U)+len(V))%D == 0
                bits,_,total,_,_ = direct(y,k+m)
                assert bits[k:] == b"\x01"*m and total + credit < 0
                assert augment(origin,U+V+suffix,B,M,D) == augment(origin,suffix,B,M,D)
                tests += 1
    return dict(losing_insertions=tests,closed_states_over_five_bases=distinct_ranks)


def modular_sum(A,B,M):
    # Rotate the smaller of the masks once per element of the other set.
    if len(B) > len(A):
        return modular_sum(B,A,M)
    mask = sum(1 << a for a in A)
    result = 0
    all_bits = (1 << M)-1
    for b in B:
        result |= ((mask << b) & all_bits) | (mask >> (M-b))
        if result == all_bits:
            break
    return {i for i in range(M) if (result >> i)&1}


def blocks(n,b,v,M,count):
    # Binary powering for a repeated affine set. Inputs to one block x
    # give the reachable residues b^n*x+v. No enormous integer is built.
    a,c = pow(b,n,M),set(v)
    A,C = 1,{0}
    while count:
        if count & 1:
            A,C = a*A%M,modular_sum({a*z%M for z in C},c,M)
        count //= 2
        if count:
            a,c = a*a%M,modular_sum({a*z%M for z in c},c,M)
    return A,C


def odd_cases():
    histogram = Counter()
    count = 0
    for B in (3,5,7,9):
        # A closed two-state component computing the parity of a numeral.
        # Every prefix can return after one digit. Also test the unrestricted
        # one-state component. J=1 is a common return allowance.
        C0 = 2*B
        r = factorial(2*C0)
        k = (2*C0-1).bit_length()
        for side,P,D in product((1,2),(1,5),(1,2)):
            part,M0 = split(P,B)
            M = lcm(M0,1 << (k+3))
            n = D
            while B**n < M:
                n += D
            # All values divisible by side form the loops at state zero.
            V = {u % M for u in range(0,B**n,side)}
            assert len(V)*C0 >= M
            a,T = blocks(n,B,V,M,r)
            A = 2
            Y = {(a*A+t)%M for t in T}
            d = next(d for d in range(1,M+1)
                     if M%d == 0 and all((y+d)%M in Y for y in Y))
            assert d < 2*C0
            assert len(Y) >= r*len(V)-(r-1)*(M//d)
            assert all(y in Y for y in range(A%d,M,d))
            # The suffix is fixed and long enough to enforce P_B.
            H = 1
            while B**H % part:
                H += 1
            S = B**H-1
            x = A*B**H+S
            alt = {(y*B**H+S)%M for y in Y}
            step = lcm(M0,1 << k)
            # Every lift modulo 2^(k+3) in the necessary initial class.
            assert all((x+t*step)%M in alt for t in range(8))
            adjustment = (1-direct(x,k)[1])*pow((step >> k)*3**k,-1,8)%8
            target = (x+step*adjustment)%M
            assert target in alt
            assert direct(target,k+3)[0][k:] == b"\x01"*3
            # Cross-check powers against literal concatenation for small counts.
            yn = {A}
            for j in range(1,5):
                yn = modular_sum({y*pow(B,n,M)%M for y in yn},V,M)
                aj,Tj = blocks(n,B,V,M,j)
                assert yn == {(aj*A+t)%M for t in Tj}
            histogram[d] += 1
            count += 1
    assert 1 in histogram and 2 in histogram
    return dict(odd_sums=count, stabilizer_indices=dict(sorted(histogram.items())))


def witness_word(B,target,G):
    h = len(target)
    for d in (101,211,401,787):
        for a in range(1,min(d,20)):
            tau = Q(a,d)
            required = h
            margin = Q(1)
            ok = True
            for g in range(G+1):
                for j in range(1 << g):
                    y = (Q(3,2)**g*tau + Q(j,1 << g))%1
                    for r in range(h,97):
                        z = y*B**r
                        val = z.numerator//z.denominator
                        if val % B**h == value(target,B) and z != val:
                            required = max(required,r)
                            margin = min(margin,(z-val)/B**r,(val+1-z)/B**r)
                            break
                    else:
                        ok = False
            if ok:
                L = required
                while 2*Q(3,2)**G >= margin*B**L:
                    L += 1
                return digits(a*B**L//d,B,L)
    raise AssertionError("no short rational example in trial set")


def force():
    checks = 0
    G = 4
    lengths = {}
    for B,Z in [(2,(0,1,1)),(3,(2,0)),(6,(5,3)),(10,(4,))]:
        V = witness_word(B,Z,G)
        n = len(V)
        lengths[str(B)] = n
        for A in range(1,1+(1 << G)):
            for k in range(4):
                for tail in sorted({0,B**k//2,B**k-1}):
                    x = (A*B**n+value(V,B))*B**k+tail
                    for _ in range(G+1):
                        sample = digits((x//B**k)%B**n,B,n)
                        assert any(sample[i:i+len(Z)] == Z for i in range(n-len(Z)+1))
                        x = 3*x//2
                        checks += 1
    return dict(G=G,word_lengths=lengths,simultaneous_word_tests=checks)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps({"residue_graph":insertions(), "loop_sets":odd_cases(),
                      "bounded_lookahead":force()},indent=2))
