"""Direct modular evaluation of the Lean timeSums and scoreSums identities."""
from __future__ import annotations
from residues import powers


def moments_decimal(k: int) -> tuple[int, int]:
    vs = powers(k)
    m = 10**k
    u = 6*m
    c = vs[-1]
    f = len(vs)-1
    p, q, v = 0, 0, 0
    for w in vs[:f]:
        p, q, v = (p+w)%u, (q+w*w)%u, (v+p)%m
    p8 = sum(vs[min(i, f)] for i in range(8)) % u

    def huge(j: int) -> tuple[int,int,int]:
        # The actual j is greater than f. p_j and q_j are known modulo u,
        # v_j modulo m since u is a multiple of 2*m.
        t = (j-f) % u
        return (p+t*c)%u, (q+t*c*c)%u, (v+t*p+c*t*(t-1)//2)%m

    def pow2(x: int) -> int:
        return pow(2, x%(2*m) + u, u)

    a0 = (p8+12)%u
    n = (31*pow2(a0)-1)%u
    mid, _, _ = huge(9+n)
    a1 = (mid - p8 + (1 + 5*n)//3) % (2*m)
    l = ((pow2(a0+7)-1)*pow2(a1)-1)%u
    j = (10+n+l)%u
    pj, _, vj = huge(j)
    pj1, qj1, _ = huge(j+1)
    t = (73*j + 318 + 20*l + 12*vj + (64+(n+1)**2+l*l)*10 + 3*pj +
         6*qj1 + 54*pj1 - 12*((n+1)*p8+(l+1)*mid)) % m
    s = ((3*pj + 9*c + 5*j + 58)//3)%m
    return t,s
