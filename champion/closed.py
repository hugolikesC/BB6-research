"""An independent check using closed sums of shifted powers and CRT."""
from __future__ import annotations


def binary(k: int) -> tuple[int, int]:
    """Low k bits via the direct binary congruence in PROOF.md."""
    if not 1 <= k <= 100_000:
        raise ValueError("binary check is capped at 100,000 bits")
    m = 1 << k
    q = (1 << 63) - 1
    return (6*q*q + 117*q + 34112) % m, ((3*q + 281) * pow(3, -1, m)) % m


def five_adic(k: int) -> tuple[int, int]:
    """Closed sums reduced modulo 5^k, keeping factor 12 for exponents and /3."""
    if not 1 <= k <= 4000:
        raise ValueError("choose between one and 4000 decimal digits")
    m = 5**k
    u = 12*m
    # P[i] = W_i+1. For every i>=1, W_i ≡ -1 mod 4.
    # For i=1 this follows by direct evaluation, afterwards W_i>=6.
    # Thus P[i+1]=2^W_i is 0 mod 4 and -1 mod 3.
    # Modulo m, exponentiate from the 5-component using a CRT exponent.
    period = 4 * (m // 5)

    def exp5(exponent: int) -> int:
        return pow(2, exponent % period, m)

    def next_power(previous: int) -> int:
        w5 = (previous - 1) % m
        a = w5 + m * ((3 - w5) % 4)  # m=5^k ≡ 1 mod 4
        z = exp5(a)
        return z + m * (((8 - z) * pow(m, -1, 12)) % 12)

    p = [7 % u, 64 % u]
    for _ in range(k + 3):
        v = next_power(p[-1])
        if v == p[-1]:
            break
        p.append(v)
    else:
        raise ArithmeticError("no fixed power reached")
    f = len(p)-1
    pfix = p[-1]

    def block(lo: int, size: int, moment: int = 0, exponent: int = 1) -> int:
        """Sum i^moment * P_i^exponent for lo <= i < lo + size.

        The caller guarantees that the true endpoint is past f and passes
        the size modulo u.
        The first moment is used only modulo m, where 2 is invertible.
        """
        stop = max(lo, f)
        early = sum((i**moment) * p[i]**exponent for i in range(lo, stop))
        r = (size - (stop - lo)) % u
        if moment == 0:
            return (early + r * pfix**exponent) % u
        indices = r * (2*stop + r - 1) // 2
        return (early + indices * pfix**exponent) % m

    def large2(x: int) -> int:
        # x mod 4m is enough. CRT reconstructs 2^x mod 12m given x>=2.
        z = exp5(x)
        e = 4 if x%2 == 0 else 8
        return z + m * (((e-z) * pow(m, -1, 12)) % 12)

    a0 = (12 + sum(p[min(i,f)] - 1 for i in range(8))) % u
    l1 = (a0 + 5) % u
    n1 = (31*large2(a0)-1) % u
    # h_n = 3*sum W + 2 + 5*n = 3*sum P - 1 + 2*n
    h1 = (3*block(8, n1+1) - 1 + 2*n1) % u
    if h1 % 3 != 1:
        raise ArithmeticError("incorrect first reset residue")
    a1 = h1 // 3
    l2 = (l1 + a1 + 2) % (4*m)
    n2 = ((large2(l1 + 2)-1)*large2(a1)-1) % u
    j = (10 + n1 + n2) % u
    s0, s1, sq = block(2, j-2), block(2, j-2, moment=1), block(2, j-1, exponent=2)
    score = (262+2*j)//3 + s0 + 3*pfix
    t = (6*sq + 42*pfix + (12*j+33)*s0 - 12*s1 + 4*j*j + 932*j
         + 26281 - 8*n1 - 12*(l1*(n1+1) + l2*(n2+1)))
    return t % m, score % m


def closed_decimal(k: int) -> tuple[int, int]:
    t5, s5 = five_adic(k)
    t2, s2 = binary(k)
    m2, m5 = 2**k, 5**k

    def lift(a: int, b: int) -> int:
        return a + m2 * (((b-a)*pow(m2, -1, m5)) % m5)
    return lift(t2, t5), lift(s2, s5)
