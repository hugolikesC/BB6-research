#!/usr/bin/env python3
"""Adversarial lift, odd-matrix and high-digit tests for certificates.md."""
from itertools import product
from random import Random
import hashlib
import json

from check import direct, v2


def lift_to_loss(u, k, a, step=1):
    """Assumes step odd. All choices u+2^k step * (z mod 2^m) lose."""
    x = direct(u,k)[1]
    m = a+2*k+1
    z = ((1-x)*pow(step*3**k, -1, 1 << m)) % (1 << m)
    return z,m


def test_lifts():
    count = 0
    for B in [2,4,6,10,12]:
        for length in range(4):
            d = B**length
            k = v2(d)
            for u in sorted({0, d-1, d//3, d//2}):
                for a in range(8):
                    z,m = lift_to_loss(u,k,a,d >> k)
                    extension_len = (m+v2(B)-1)//v2(B)
                    v = z % B**extension_len
                    for tail in (1, B**2+1, B**3):
                        x = u + d*(v+tail*B**extension_len)
                        w,_,credit,_,_ = direct(x,k+m)
                        assert a+credit < 0 and w[k:] == bytes([1])*m
                        count += 1
    return count


def misleading():
    count = 0
    lengths = list(range(96)) + [128,256,512,1024,2048,4096,65536]
    for L in lengths:
        w,x,a,minimum,_ = direct(8,L)
        assert a >= 0 and (not L or minimum >= 0)
        m = a+1
        z = ((1-x)*pow(pow(3,L,1 << m),-1,1 << m)) % (1 << m) or (1 << m)
        seed = 8+(z << L)
        y = x+3**L*z
        assert y>1 and v2(y-1) >= m
        if L == 4:
            assert (seed,y,a,L+m) == (152,769,5,10)
        if L < 5000:
            v,_,credit,low,first_min = direct(seed,L+m)
            assert v == w + bytes([1])*m
            assert credit == low == -1 and first_min == L+m
        count += 1
    digest = hashlib.sha256(seed.to_bytes((seed.bit_length()+7)//8,'big')).hexdigest()
    return {"count":count,"shared_prefix":L,"first_failure":L+m,
            "seed_bit_length":seed.bit_length(),"seed_sha256_big_endian":digest}


def product_matrix(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]


def matpow(A,n):
    identity = [[int(i == j) for j in range(len(A))] for i in range(len(A))]
    y = identity
    while n:
        if n % 2:
            y = product_matrix(y,A)
        n //= 2
        if n:
            A = product_matrix(A,A)
    return y


def action(A,r,v):
    return sum(c*sum(a*b for a,b in zip(row,v)) for c,row in zip(r,A))


def matrix_test(A,c,v,den):
    dim = len(A)
    I = matpow(A,0)
    T = A
    P = 1
    while any((T[i][j]-I[i][j])%4 for i in range(dim) for j in range(dim)):
        T = product_matrix(T,A)
        P += 1
        assert P <= 256
    L = [[t-u for t,u in zip(row,old)] for row,old in zip(T,I)]
    for s in range(15):
        assert all(h%4 == 0 for row in L for h in row)
        trials = [action(product_matrix(matpow(T,j),L),c,v) for j in range(dim)]
        hits = [(j,v2(abs(h))) for j,h in enumerate(trials) if h and v2(abs(h)) <= s]
        if hits:
            break
        square = product_matrix(L,L)
        L = [[x+((y << s)//2) for x,y in zip(row,col)] for row,col in zip(L,square)]
    assert hits
    j,offset = hits[0]
    m = s+offset-v2(den)
    assert m >= 0
    bits = 6
    modulus = 1 << (m+bits)
    # Work modulo the lifted numerator modulus and divide afterwards.
    scale = den*modulus
    def reduce_matrix(U):
        return [[x % scale for x in row] for row in U]
    step = reduce_matrix(matpow(T,1 << s))
    y = reduce_matrix(matpow(T,j))
    values = []
    for _ in range(1 << bits):
        num = action(y,c,v) % scale
        assert num % den == 0
        values.append(num//den)
        y = reduce_matrix(product_matrix(step,y))
    assert len(set(values)) == 1 << bits
    assert len({u % (1 << m) for u in values}) == 1
    for l in range(1, len(values)):
        for h in range(l):
            assert v2(abs(values[l]-values[h])) == m+v2(l-h)
    return P,s,j,m


def test_matrices():
    # Off-diagonal examples, repeated eigenvalues, and a nonunit denominator.
    samples = [
        ([[1,1],[0,1]], [1,0], [0,1], 1),
        ([[1,1],[1,0]], [0,1], [1,1], 1),
        ([[3,0],[0,1]], [1,-1], [1,1], 2),
        ([[3,0,0],[0,9,0],[0,0,1]], [-2,1,1], [1,1,1], 4),
        ([[1,2,0],[0,1,2],[0,0,1]], [1,0,0], [0,0,1], 4),
        ([[3,2],[2,3]], [1,0], [1,0], 1),
    ]
    out = [matrix_test(A,c,v,d) for A,c,v,d in samples]
    # The odd determinant matters. Powers of 2 occupy only residues
    # 0,1,2,4,... modulo each 2^n and have no ball in their closure.
    assert {2**k % 16 for k in range(100)} == {0,1,2,4,8}
    return out


def pumping():
    rng = Random(511)
    count = hits = 0
    for B in (3,5,7,9,11):
        def value(w):
            r = 0
            for d in w:
                r = B*r + d
            return r
        for _ in range(25):
            u,v,w,y,z = [[rng.randrange(B) for _ in range(rng.randrange(4))]
                         for j in range(5)]
            u = [rng.randrange(1,B)]+u
            if not v and not y:
                y = [0]
            up,lp = B**(len(v)+len(y)), B**len(y)
            # Diagonal annihilating polynomial, including coincident roots.
            a,b,c = 1+up+lp, up+lp+up*lp, up*lp
            vals = [value(u+v*n+w+y*n+z) for n in range(1,15)]
            for i in range(3,len(vals)):
                assert vals[i] == a*vals[i-1]-b*vals[i-2]+c*vals[i-3]
            assert all(vals[j] < vals[j+1] for j in range(len(vals)-1))
            assert c%2
            count += 1
            hits += len(vals)-3
    return count,hits


def check_high():
    # Exact prefix counts on avoidance languages, not a safety assumption.
    tests = 0
    for B in [2,4]:
        for word in product(range(B),repeat=2):
            for length in range(1,7):
                good = sum(all(w[j:j+2] != word for j in range(length-1))
                           for w in product(range(B),repeat=length))
                assert good <= (B**2-1)**(length//2)*B**(length%2)
                tests += 1
    return tests


if __name__ == "__main__":
    assert __debug__
    print(json.dumps({"even_base_lifts":test_lifts(),"delayed_loss":misleading(),
                      "matrix_P_s_j_m":test_matrices(),
                      "pumped_words_and_identities":pumping(),
                      "prefix_bounds":check_high()},indent=2))
