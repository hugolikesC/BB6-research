"""Small exact checks for blocks.md. Nothing here estimates its cutoff."""
from fractions import Fraction
from itertools import product

def repeated_cover(w, k):
    """Check the union argument in Section 1, including overlapping copies."""
    n = len(w)
    seen, starts, ref = {}, [], {}
    for j in range(n-k+1):
        u = w[j:j+k]
        if u not in seen:
            seen[u] = j
        else:
            ref[j] = j-seen[u]
            starts.append(j)
    assert len(starts)+len(seen) == n-k+1
    marked = {j+t for j in starts for t in range(k)}
    assert not starts or len(marked) >= len(starts)+k-1
    # In increasing order of left endpoint, discard each newly redundant
    # middle interval. The stack then has disjoint odd and even sublists.
    keep = []
    for j in starts:
        while len(keep) >= 2 and keep[-2]+k >= j:
            keep.pop()
        keep.append(j)
    assert {j+t for j in keep for t in range(k)} == marked
    assert len(keep)*k <= 2*n
    out = []
    cost = 0
    for j in keep:
        while len(out)<j:
            out.append(w[len(out)])
            cost += 1
        while len(out)<j+k:
            out.append(out[-ref[j]])
    cost += n-len(out)
    out.extend(w[len(out):])
    assert tuple(out)==w
    assert cost == n-len(marked)
    if starts:
        assert cost <= len(seen)
    return len(seen),len(marked),len(keep)

def orbit(x,n,p=3,q=2,up=False):
    for _ in range(n):
        y = (p*x+(q-1 if up else 0))//q
        yield q*y-p*x
        x = y

def weight(w,p,q):
    r=0
    for a in reversed(w):
        r = (a+q*r)*Fraction(1,p)
    return r

def rank_mod_constants(w,t,k,ell=101):
    # Rank modulo the constant line over a finite field is a lower bound
    # for the rational rank. Subtract each row's first entry throughout.
    pivots={}
    for i in range(t):
        row=[(v-w[i*k])%ell for v in w[i*k:(i+1)*k]]
        for j in range(k):
            if not row[j]:
                continue
            if j not in pivots:
                r=pow(row[j],-1,ell)
                pivots[j]=[(v*r)%ell for v in row]
                break
            a=row[j]
            row=[(v-a*b)%ell for v,b in zip(row,pivots[j])]
    return len(pivots)

def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    covers=0
    for n in range(1,11):
        for w in product(range(2),repeat=n):
            for k in range(1,n+1):
                repeated_cover(w,k)
                covers+=1
    print("Binary word and length pairs checked for interval coverage",covers)
    identities=0
    for p,q in [(3,2),(5,4),(7,6),(11,8),(17,12)]:
        rho=Fraction(q,p)
        for start in (8,19,41):
            for up in (False,True):
                w=tuple(orbit(start,67,p,q,up))
                x=start
                for n,v in enumerate(w,1):
                    assert (p*x+v)%q == 0
                    x=(p*x+v)//q
                    b=weight(w[:n],p,q)
                    assert b+start==x*rho**n and p**n%b.denominator==0
                    if n<=12:
                        assert weight(w[:n]*7,p,q)==b*(1-rho**(7*n))/(1-rho**n)
                    identities+=1
    print("Rational weights checked, including composite q",identities)
    w=tuple(-v for v in orbit(8,16384))
    ceiling=tuple(orbit(7,len(w),up=True))
    assert all(x+y==1 for x,y in zip(w,ceiling))
    print("Floor and ceiling complementary bits checked",len(w))
    for k in (8,12,16,20,24,32,64):
        count,cover,ops=repeated_cover(w,k)
        print("k",k,"different",count,"covered positions",cover,"copies",ops)
    for t in (4,8,16,32):
        k=len(w)//t
        r=rank_mod_constants(w,t,k)
        assert r==t
        print("Rows",t,"columns",k,"rank modulo constants over F_101",r)
    print("Passed finite checks only")

if __name__=="__main__":
    main()
