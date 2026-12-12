"""Exact integer checks independent of the supplied Python and Lean programs.
Finite checks here are supplementary. See RESULT.md for preconditions.
"""
from __future__ import annotations
from hashlib import sha256
import json
from math import prod


def packet(b, g):
    # All decrements of a new b-bit counter, excluding the outer borrow charge.
    # Matrix entries (p,u,v) represent (h,t) -> (h+p, t+u*h+v).
    inner = 48*g + 6*g*(g-1) + 12*(g-b)
    return 3*b+5, 4, (17+4+5+3+2+3*b+32) + inner


def compose(x, y, m):
    p, u, v = x
    q, s, t = y
    return (p+q) % m, (u+s) % m, (v+t+s*p) % m


def power(x, k, m):
    out = (0,0,0)
    while k:
        if k & 1:
            out = compose(out,x,m)
        x = compose(x,x,m)
        k >>= 1
    return out


def checked_modulus(factors):
    # factors use only the following small primes, checked by trial division.
    m = prod(p**j for p, j in factors.items())
    for p, j in factors.items():
        assert j >= 1 and p >= 2 and all(p%i for i in range(2, p))
        assert p == 2 or m % ((p-1)*p**(j-1)) == 0
    return m


def fingerprint(factors):
    # Reserve one factor 3 for each exact division h -> floor(h/3).
    assert factors.get(2,0) in range(1,4097)
    target = checked_modulus(factors)
    m = 27*target
    t = 27965
    L, n, pop, h, b = 3, 7, 3, 20, 63
    steps = 0
    fixed = None
    path = []
    for stage in range(3):
        matrix = (0,0,0)
        j = 0
        while True:
            if stage == 0 and j == 7:
                break
            g = (pow(2, 63 if steps == 0 else b+m, m)-1) % m
            turn = packet(b,g)
            if stage and g == b:
                if fixed is None:
                    fixed = steps
                # The true length considerably exceeds the bounded prefix.
                # Raising this particular matrix to m gives the identity mod m.
                assert power(turn,m,m) == (0,0,0)
                matrix = compose(matrix,power(turn,(n-j)%m,m),m)
                break
            matrix = compose(matrix,turn,m)
            b = g
            steps += 1
            j += 1
            if j > 10000:
                raise ArithmeticError("fixed point not found inside the certified bound")
        p, u, v = matrix
        t = (t + u*h + v + 12*(n-pop)) % m
        h = (h+p) % m
        a, r = divmod(h,3)
        assert r == (1,1,0)[stage]
        m //= 3
        b %= m
        path.append((n % target, a % target))
        # From the first phase onward, b and a are above the binary cutoff.
        if stage == 2:
            t += 12*(L+a)+60
            pos = 3*(L+a)+4
            score = L+a+3*b+16
            assert (t-pos) % 2 == 0
            return dict(T=t%target, N=score%target, head=pos%target,
                        stages=path, tail=b%target, cutoff=fixed)
        g = (pow(2, b+m, m)-1) % m
        # The reset charge is the zero-counter detour plus a fresh inner drain.
        t = (t + 12*(L+a)+56+9+3*b+32 + 48*g+6*g*(g-1)+12*(g-b)) % m
        factor = 31 if not stage else pow(2, L+2+m,m)-1
        n = (pow(2, a+m,m)*factor-1) % m
        L = (L+a+2) % m
        pop = (L-1) % m
        h, b = (3*b+2) % m, g
        steps += 1
    raise AssertionError


def champion():
    # Compare distinct lifts and a nondecimal modulus with shared prime factors.
    small = {2:100, 5:100}
    odd = {2:8, 3:4, 5:2, 7:3, 11:3, 13:3, 17:2, 19:2, 31:2, 97:2}
    large = {**odd, 2:512, 3:32, 5:128}
    full = fingerprint(large)
    dec = fingerprint(small)
    for factors, values in ((small,dec),(odd,fingerprint(odd))):
        m = checked_modulus(factors)
        for key in ("T","N","head","tail"):
            assert values[key] == full[key]%m
        for i in range(3):
            assert values["stages"][i] == tuple(x%m for x in full["stages"][i])
    q = 2**63-1
    assert (full["T"]-6*q*q-117*q-34112) % (1<<512) == 0
    assert (3*full["N"]-3*q-281) % (1<<512) == 0
    head = full["head"]
    end = head+3*full["tail"]+1
    assert (3*full["N"]-9*full["tail"]-44-head) % checked_modulus(large) == 0
    for value, k in ((head,246),(end,244),(end+17,261)):
        assert (value-3*q-k) % (1<<512) == 0
    return dict(last_100={k: f"{dec[k]:0100d}" for k in ("T","N","head","tail")},
                modulo_1024={k: full[k]%1024 for k in ("T","N","head")},
                mixed_modulus=checked_modulus(large), residues=full)


def odometer(x,a,count):
    # No block shortcuts. This gives the untruncated clock of the given prefix.
    h, t = 1, 11
    for j in range(count):
        u, odd = divmod(x,2)
        if odd and not a:
            return x, -1, h-x+3, t+3*u*(u-1)-6
        t += 3*u*u + (2*a-1 if not odd else -7)
        x += u
        h += u-1
        a += 2-3*odd
    return x,a,h,t


def paired(x,a,count):
    # Geometric sums and endpoint balance. Handle failure inside an odd run.
    h, t = 1, 11
    while count:
        odd = x & 1
        v = x-odd
        k = min(count,(v & -v).bit_length()-1)
        fail = odd and k > a
        if fail:
            k = a+1
        z = (v>>k)*3**k
        dt, remainder = divmod(3*(z*z-v*v),5)
        assert not remainder
        t += dt + (-7*k if odd else (2*a-1)*k+2*k*(k-1))
        if fail:
            # The last attempted contraction saw x = 2u+1.
            u = z//3
            return 2*u+1,-1,h-v-k+3,t+1-3*u
        h += z-v-k
        a += k*(-1 if odd else 2)
        x = z+odd
        count -= k
    return x,a,h,t


def telescope(count):
    # The only large square is taken at the end. See RESULT.md.
    x, e, indices, odd_halves = 8,0,0,0
    for i in range(count):
        u, odd = divmod(x,2)
        if odd:
            odd_halves += u
        else:
            indices += i
            e += 1
        x += u
        assert 3*e >= i+1
    c = 3*x*x-137+15*e*(e-1)-10*indices-5*e-35*(count-e)-6*odd_halves
    assert c%5 == 0
    return x,3*e-count,x-count-7,c//5


def digest(n):
    return sha256(n.to_bytes((n.bit_length()+7)//8,"big")).hexdigest()


def hydra():
    # A wrong v2(x+1) shortcut groups 27 and 40 as two odd rounds.
    # The actual two transitions reach 60 with one odd and one even.
    assert paired(27,2,2) == odometer(27,2,2)
    assert paired(27,2,2)[:2] == (60,3)
    ntests = 0
    for x in list(range(6,256))+[2**i+1 for i in range(1,80) if i >= 3]:
        for a in (0,1,2,3,10,40,100):
            for count in (0,1,2,3,8,20,96):
                a1 = odometer(x,a,count)
                a2 = paired(x,a,count)
                assert a1 == a2, (x,a,count,a1,a2)
                ntests += 1
    for n in (*range(80),512,2048,8192,16384):
        x,a,h,t = telescope(n)
        assert (x,a,h,t) == paired(8,0,n) == odometer(8,0,n)
    return dict(synthetic=ntests, rounds=n, credit=a, x_bits=x.bit_length(), T_bits=t.bit_length(),
                x_sha256=digest(x), T_sha256=digest(t), head_sha256=digest(h))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(json.dumps(dict(champion=champion(),antihydra=hydra()),indent=2,sort_keys=True))
