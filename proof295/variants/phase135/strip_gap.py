"""Independent integer-only logarithm enclosures for the later prefix bound.

No data from the large C phase run is used. An optional gmpy2 installation
speeds up the same exact operations. The default uses Python integers only.
"""
import math
import os
from hashlib import sha256

if os.getenv('BB6_USE_GMP')=='1':
    from gmpy2 import mpz as integer, isqrt
else:
    integer = int
    isqrt = math.isqrt

def mean(s, m, b):
    """Represent both AGM components with a common main scale 2^s."""
    a=integer(1)<<s
    h=m-2
    assert b.bit_length()>=s-39
    for i in range(151):
        if h==0:
            assert a>=b
            if a-b<=2:
                return a,i
        g=isqrt((a*b)<<(h%2))
        a=(a+(b>>h))>>1
        h=(h+1)//2
        if h==1:
            g>>=1
            h=0
        b=g
        assert min(a,b).bit_length()>=s-39
    raise ValueError('AGM convergence check failed')

def logs(precision,q):
    """Return L and log_phi(d*q*sqrt(5)) for d=1,3 in units of 2^-precision."""
    assert 1024<=precision<=3000000
    s,m=precision+180,precision+128
    P,S=integer(1)<<precision,integer(1)<<s
    q=integer(q)
    w=q.bit_length()
    assert 1<=w<2**24
    a,i=mean(s,m,S)
    b,j=mean(s,m,(isqrt(5*S*S)-S)//2)
    rounds=[i,j]
    assert a>b>0
    value=(P*b)//(m*(a-b))
    outputs=[value]
    for d in [1,3]:
        # The start is floor(S / eta), where eta = d*q*sqrt(5)/2^w.
        scaled=isqrt((integer(1)<<(2*(s+w)))//(5*(d*q)**2))
        assert S//7<=scaled<=S
        c,k=mean(s,m,scaled)
        rounds.append(k)
        # log_phi(eta) = (J(t/eta)-J(t))/(J(t/phi)-J(t)).
        y=(P*(a-c)*b)//((a-b)*c)
        assert 0<y<5*P
        outputs.append(w*value+y)
    return P,outputs,rounds

def convergent(a,b,target):
    """Quickly find a rational approximant. Only its final residual matters.

    The first column is the selected numerator and denominator. The other
    column is auxiliary. Recursive work on leading bits is untrusted.
    """
    assert a>=b>0
    drop=max(0,a.bit_length()-2*target-180)
    if drop:
        a>>=drop
        b>>=drop
    if target<=56:
        p,r,q,s=1,0,0,1
        while q.bit_length()<target:
            z,b0=divmod(a,b)
            a,b=b,b0
            p,r=z*p+r,p
            q,s=z*q+s,q
        return p,r,q,s
    p,r,q,s=convergent(a,b,target//2)
    if q.bit_length()>=target:
        return p,r,q,s
    u,v=a*s-b*r,b*p-a*q
    assert (u>v>0) or (u<v<0)
    t,w,x,y=convergent(abs(u),abs(v),target-q.bit_length()+2)
    p,r,q,s=p*t+r*x,p*w+r*y,q*t+s*x,q*w+s*y
    # Remove overshoot before passing results to the caller. Otherwise
    # a large rightmost partial quotient can waste the leading-bit guard.
    while s.bit_length()>=target:
        z=q//s
        p,r,q,s=r,p-z*r,s,q-z*s
    assert q.bit_length()>=target
    return p,r,q,s

def digest(n):
    z=int(n)
    assert z>0
    return sha256(z.to_bytes((z.bit_length()+7)//8,'big')).hexdigest()

def certify(q, bound):
    assert 900<=bound<=1100000 and q.bit_length()>=bound+300
    prec=2*bound+256
    P,(L,A,B),rounds=logs(prec,q)
    H,_,K,_=convergent(L,P,bound+20)
    assert H>0 and K>0
    delta=abs(K*L-H*P)
    gap=P>>(bound+80)
    limit=integer(1)<<bound
    distances=[min(K*z%P,-K*z%P) for z in [A,B]]
    err=K*(gap+2*limit+2**26)+limit*delta
    assert min(distances)>err
    return {
        'precision':prec,
        'rounds':rounds,
        'anchor_sha256':digest(q),
        'scaled_log2_sha256':digest(L),
        'coefficient_bits':K.bit_length(),
        'coefficient_sha256':digest(K),
        'residual_bits':delta.bit_length(),
        'distance_millionths':[int((d*10**6)//P) for d in distances],
        'error_millionths_ceil':int((err*10**6+P-1)//P),
        'ratio_floor':int(min(distances)//err),
    }
