#!/usr/bin/env python3
"""Arithmetic cross-check of #295, independent of the discovery scripts."""
import json
from math import isqrt

# This file needs no third-party library or input.

BITS = 2240
P = 1 << BITS
H = 1 << 850
WARM = 3072
SEED = (4,4,12,26)
TAX = (1,1,2,0,0,0)
deltas = {1:1,3:2,7:3}


def log2floor(a, b=1):
    # Determine the scaled base-2 logarithm using outward-rounded squaring.
    assert a >= b > 0
    e = a.bit_length() - b.bit_length()
    if a < b << e:
        e -= 1
    b <<= e
    D = 1 << (BITS + 256)
    lo, hi = a*D//b, -(-a*D//b)
    for _ in range(BITS):
        l = lo*lo//D
        h = -(-hi*hi//D)
        e *= 2
        if l >= 2*D:
            lo,hi = l//2, (h+1)//2
            e += 1
        else:
            assert h < 2*D
            lo,hi = l,h
    return e


DEL = 1 << (BITS+100)
SQ = isqrt(5*DEL**2)
M = log2floor(DEL+SQ,2*DEL)
assert log2floor(DEL+SQ+1,2*DEL) == M
A = log2floor(5)//2
D = {1:0, 3:log2floor(3), 7:log2floor(7)}
CUTOFF = {
    1: (M,),
    3: (D[3]+M, D[3]-M),
    7: (D[7]+M, D[7]-M, D[7]-M-P, D[7]-2*M-A)
}


def dist(x):
    return min(x % P, (-x) % P)


def prove_margin(C):
    # One rational approximation handles all possible integers in the finite range.
    a,b = M,P
    u,v=1,0
    r,s=0,1
    while v.bit_length()<925:
        k,c = divmod(a,b)
        a,b=b,c
        u,v,r,s=r+k*u,s+k*v,u,v
    # Verify directly irrespective of the continued fraction procedure.
    assert 2**920 < v < 2**935
    bounds = []
    for d in (1,3,7):
        for K in (C+D[d], C+D[d]-A):
            low = (dist(v*K)-H*abs(v*M-u*P))//v
            assert low > P >> 960
            bounds.append(low)
    return {"denominator":v,"numerator":u,
            "worst_loss_bits":BITS-min(bounds).bit_length()+1}


def single(r,y,d,u):
    assert y>=0
    k=1+sum(y<v for v in CUTOFF[d])
    t=TAX[(r+k+3*u)%6]
    step=k+t
    ny=y+step*M-deltas[d]*P
    assert ny>=t*M
    return (r+step+3*u)%6, ny, t


def images(cells,d):
    # cells are (left,right,residue,offset,last_delay). left <= Y0 < right.
    out=[]
    for left,right,r,s,_ in cells:
        cuts = sorted({left,right}|{v-s for v in CUTOFF[d] if left<v-s<right})
        for a,b in zip(cuts,cuts[1:]):
            nr,ny,t=single(r,a+s,d,0)
            rr,yy,tt=single(r,b-1+s,d,0)
            assert (rr,yy,tt)==(nr,ny+(b-1-a),t)
            c=(a,b,nr,ny-a,t)
            if out and out[-1][2:]==c[2:]:
                assert a == out[-1][1]
                c=(out.pop()[0], *c[1:])
            out.append(c)
        assert out[-1][1]==right
    return out


def sync(CAP,count=50):
    current={(r,i):[(0,M,(r+i)%6,i*M,0)] for r in range(6) for i in range(CAP)}
    for j in range(count):
        current={k:images(images(c,3),1) for k,c in current.items()}
        identical=all(c==current[r,0] for (r,i),c in current.items())
        inside=all(0<=l+s<h+s<=CAP*M for c in current.values() for l,h,r,s,t in c)
        if identical and inside:
            return j+1
    return None

# Faster than dynamic Fibonacci by levels for this particular warm-up.
F=[0,1]
while len(F)<15000:
    F.append(F[-1]+F[-2])
def B(n): return F[n+3]-2
def J(n): return F[n+5]-n


def producer():
    """A queue implementation for the nonexceptional part of the Part4 S/M1/M2 cases."""
    from collections import deque
    Q=deque(SEED)
    literal=[]
    groups=[]
    anchor=None
    tot=sum(Q)
    n,x=1,4
    takes=0
    maxeff=0
    def adjust(k):
        nonlocal tot
        assert anchor is None or abs(k)<H
        tot+=k
        if anchor is not None:
            tot%=2
    def write(d,b):
        nonlocal maxeff
        v=d*tot+b
        maxeff=max(maxeff,abs(b))
        assert abs(b)<H
        if anchor is None:
            assert v>0
            literal.append(v)
            Q.append(v)
        else:
            groups.append((d, v%2, 1, n))
            v%=2
        adjust(v)
    while n<=1199:
        if anchor is None:
            assert sum(Q)==tot
            if len(literal)>=WARM:
                anchor=tot
                tot%=2
        assert len(Q)>=4
        a,b,c,z=B(n-1),B(n),B(n+1),B(n+2)
        assert x>=1 and (n>1 or x>=3)
        if x>b+1:
            write(1,x-1)
            x-=b+1
            n+=1
        elif x==b+1:
            v=Q.popleft()
            takes+=1
            # Two Part4 rules S->Z->S. The new newest entry gains one.
            write(1,z)
            adjust(-v)
            x=v+c+1-a
        elif x>=2:
            # One ordinary pair and, if available, more pairs with Q sum parity fixed.
            write(3,b+x-3)
            write(1,x+a+2)
            x+=2
            if anchor and x<=b:
                cnt=(b-x)//2+1
                assert tot==(x+a)%2
                assert (3*tot+b+x-3)%2==(4*tot+b+2*x+a-1)%2
                assert b*4+100<H
                groups.append((0,(3*tot+b+x-3)%2,cnt,n))
                x+=2*cnt
                assert x==b+1 or x==b+2
        else:
            assert n>=3
            v=Q.popleft()
            if v<b:
                write(3,b-2*v-2)
                n-=1
                x=a+3
            else:
                assert v>=b+2
                write(1,0)
                adjust(-v)
                m=v-b
                if m<=c:
                    write(3,c+m-3)
                    x=2
                else:
                    assert m>=c+2
                    write(1,m-1)
                    l=m-c-1
                    assert 2<=l<z and z+l==v+1
                    write(7,3*z+b+3*l-9)
                    if n==1199:
                        break
                    n-=1
                    x=a+5
                adjust(v)
            Q.appendleft(v+1)
            adjust(1)
    assert groups[-1][0]==7
    assert groups.count(groups[-1]) == 1
    return literal,groups,anchor,takes,maxeff


def exact_read(stream):
    # State of the next head entry prior to any delays.
    n,special=2,False
    def reader_state():
        t=0 if not special else 1+int(B(n)%2==0)
        actual=n+int(t==2)
        return actual, t
    for v in stream:
        oldn,oldt=reader_state()
        oldv=v
        while special:
            b,z=B(n),B(n+2)
            assert n>=3 and (v<b or b+2<=v<z-1 or z+1<=v<2*z-1)
            v+=1
            if b%2: special=False
            else: n+=1
        assert oldn==n and oldv+oldt==v
        n+=1
        x=v+2
        while x>=B(n)+2:
            x-=B(n)+1
            n+=1
        assert 1<=x<=B(n)+1
        if x==1:
            special=True
        elif (B(n)+1-x)%2:
            n+=1
            special=True
        newn,newt=reader_state()
        m=newn-newt
        assert J(m-1)<=J(oldn)+v<J(m)
        p=(J(oldn)-oldt+oldv)%2
        assert (J(newn)-newt)%2==p and TAX[(m+3*p)%6]==newt
    return reader_state()

def walk():
    warm,groups,q,takes,big=producer()
    n,t=exact_read((*SEED,*warm))
    assert D[1]-M-P < D[3]-M-P < 0 < D[7]-M-P
    for d,cuts in CUTOFF.items():
        assert list(cuts)==sorted(set(cuts),reverse=True)
        for k,lower in enumerate((*cuts,0),1):
            assert lower+k*M >= deltas[d]*P
    assert q.bit_length()>4400 and n>7000
    C=log2floor(q)+A-5*M
    check=prove_margin(C)
    window=sync(5)
    assert window==20
    p=(J(n)-t)%2
    e=0
    y=n*M-C
    index=len(warm)
    result=dict(warm=index, Q_bits=q.bit_length(), exact_level=n,
                delay=t, consumed=takes,max_singleton_offset_bits=big.bit_length(), gap=check, window=window)
    explicit=jumps=resets=0
    sevens=[]

    def read(d,u):
        nonlocal n,t,p,y,e,index,explicit
        r=(n+3*p)%6
        nr,ny,t=single(r,y,d,u)
        v,rest=divmod(ny-y+deltas[d]*P,M)
        assert not rest and 1<=v<=7
        n+=v
        p^=u
        assert (n+3*p)%6==nr
        e+=deltas[d]
        y=ny
        index+=1
        explicit+=1

    def high_jump(u,c):
        nonlocal n,y,t,e,index,jumps
        assert y>=5*M and 5*M>D[3]+M and 6*M-2*P>M
        r=(n+3*p)%6
        start=r
        level=0
        bound=0
        for j in range(1,min(6,c)+1):
            bound=max(bound,5*M+3*(j-1)*P-level*M)
            for _ in range(2):
                t0=TAX[(r+1+3*u)%6]
                r=(r+1+3*u+t0)%6
                level+=1+t0
            if r==start:
                if y<bound: return 0
                drift=level*M-3*j*P
                repeats=c//j
                if drift<0: repeats=min(repeats,1+(y-bound)//(-drift))
                assert repeats>0 and min(y,y+(repeats-1)*drift)>=bound
                n+=repeats*level
                e+=repeats*3*j
                index+=repeats*2*j
                y+=repeats*drift
                jumps+=repeats*j
                t=t0
                return j*repeats
        return 0

    for d,u,c,producer_level in groups:
        assert y==n*M-C-e*P and y>=t*M and (n+3*p)%6 != 0
        assert max(e,n,index)+100 < H
        assert (0 if n%6>=3 else 1)==(p+t)%2
        if d==7:
            sevens.append([index,producer_level,t])
            if t and y-t*M < D[7]-M-P:
                assert producer_level==1199 and t==1 and 133*M < 100*(y-t*M) < 134*M
                assert 18*P < 100*((D[7]-M-P)-(y-t*M)) < 19*P
                assert (d,u,c,producer_level)==groups[-1]
                assert index==len(warm)+explicit+2*(jumps+resets)
                assert all(hh[1] != 1199 for hh in sevens[:-1])
                result.update(output=index,relative_exponent=e,level=n,origin=producer_level,
                              gate_residual_floor_2p100=((D[7]-M-P)-(y-t*M))>>(BITS-100),
                              explicit=explicit,cycles=jumps,reset=resets,sevens=sevens)
                return result
        if d:
            read(d,u)
        else:
            trials=0
            while c:
                trials+=1
                assert trials<256
                if y>=5*M:
                    spent=high_jump(u,c)
                    if spent:
                        c-=spent
                        continue
                elif not u and c>=2*window:
                    spend=(c//window-1)*window
                    e+=3*spend
                    index+=2*spend
                    resets+=spend
                    n=-(-(C+e*P)//M)
                    y=n*M-C-e*P
                    for _ in range(window):
                        read(3,0)
                        read(1,0)
                    c-=spend+window
                    continue
                read(3,u)
                read(1,u)
                c-=1
    raise AssertionError("No prehalt reached")


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Python assertions required")
    print(json.dumps(walk(),indent=2))
