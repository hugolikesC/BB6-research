#!/usr/bin/env python3
"""Finite attempts to falsify ingredients of the synchronized-digit proof.

No nonhalting or infinite-language conclusion is inferred from these tests.
All arithmetic is exact, including the tests for orbit guards.
"""
from collections import deque
from fractions import Fraction as F
from itertools import product, permutations
from math import gcd
from random import Random


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def words(n):
    for bit in product("AB",repeat=n):
        yield "".join(bit)


def backward_direction(word):
    s,t=1,1
    for ch in reversed(word):
        s,t=(3*s+t,t) if ch=="A" else (s,s+3*t)
    return s,t


def forward(x,y,w,affine=1,guards=False):
    for ch in w:
        if guards and not (x>y if ch=="A" else y>x+1):
            return None
        x,y=(x-y,3*y) if ch=="A" else (3*x+affine,y-x)
    return x,y


def unitpart(a):
    a=F(a)
    if a==0:raise ValueError(a)
    while a.numerator%3==0:a/=3
    while a.denominator%3==0:a*=3
    return a


def transfer_tests():
    n=0
    # A first leading tie, the finite-word contribution to the lower
    # discrepancy, the unit growth formula, and the mod-3 obstruction.
    for k in range(13):
        for w in words(k):
            s,t=backward_direction(w)
            require(gcd(s,t)==1 and s%3==t%3==1,(w,s,t))
            require(forward(s,t,w,0)==(3**k,3**k),w)
            a,b=forward(1,0,w,0);c,d=forward(0,1,w,0)
            require(a*d-b*c==3**k and (a+d)%3==(1 if k else 2),(w,a,b,c,d))
            if "A" in w and "B" in w:
                require(a+d != 3**k+1,(w,a,b,c,d))
            if w.startswith("A"):continue
            G=(2*s+t)//3
            require(3*G==2*s+t and G%3 and (G==1 if not w else G==2 if w=="B" else G>=5),(w,G))
            # Choose rho=2 so the center h and discrepancy are integral.
            h=G
            D=2*t
            require(2*h<=D<6*h,(w,D,h))
            require(unitpart(2*3**k)==2*unitpart(h)/G and
                    unitpart(D)==2*t*unitpart(h)/G<=6*unitpart(h),w)
            # Exact lifted path B A^L W on a legal integer family.
            L=7
            x=3**L*h-5
            y=x+D
            lift=forward(x,y,"B"+"A"*L,guards=True)
            u=-14+D//2
            require(lift==(2*3**L*s+u,2*3**L*t),(w,lift))
            A0,B0=forward(u,0,w)
            require(forward(*lift,w)==(2*3**(k+L)+A0,2*3**(k+L)+B0),w)
            # Lower terms follow the UNGUARDED word. It may be illegal at
            # scale L, but it must become legal after the scale is raised.
            L=3*k+12
            actual=forward(3**L*h-5,3**L*h-5+D,"B"+"A"*L+w,guards=True)
            require(actual==(2*3**(k+L)+A0,2*3**(k+L)+B0),w)
            for U in (1,2,3,5,17,101):
                u0=-F(U+1,2)
                x,y=forward(u0,0,w)
                uu,vv=-2*x-1,2*y
                require(uu>=U and 0<=vv<=2*uu,(w,U))
                dp=y-x
                up=3*x+1+dp/2
                nextU=-2*up-1
                require(dp==(uu+vv+1)/2 and dp>=F(U,2) and
                        nextU==(5*uu-vv-1)/2 and nextU>=2*U,(w,U))
                if U>=2:require(4*nextU>=9*U,(w,U))
                phase=x-y-u0-w.count("B")
                require(phase.denominator%3 and phase.numerator%3==0,(w,U))
            n+=1
    # A pure projected cycle can have a fixed 3-adic rational lower term.
    # Counting such cycles alone would be insufficient.
    u=F(-7,13); x,y=forward(u,0,"BB")
    require(3*x+1+(y-x)/2==u,(u,x,y))
    require(y-x==2,"this projected cycle even has integer discrepancy 2")
    print("backward directions and determinants",2**13-1,
          "transfer words",n,"rational lower-term cycle",u)


def straight_lines(g,places,maxlen):
    """Positive strict equal-diagonal halters in the box with prefix (1,1)."""
    low=g**places
    for k in range(1,maxlen+1):
        for w in words(k):
            t,p=backward_direction(w)
            a,b=forward(0,0,w)
            # p*x-t*y+a-b=0.
            x=low+((b-a)*pow(p,-1,t)-low)%t
            while x<2*low:
                y=(p*x+a-b)//t
                if low<=y<2*low:
                    end=forward(x,y,w,guards=True)
                    if end is not None:
                        require(end[0]==end[1] and end[0]>0,(x,y,w,end))
                        yield x-low,y-low,w
                x+=t


def all_two_state(g):
    """Bit i tests deterministic transition table i in parallel."""
    symbols=g*g
    size=1<<(2*symbols)
    full=(1<<size)-1
    def mask(index):
        width=1<<index
        return (full//((1<<(2*width))-1))*(((1<<width)-1)<<width)
    digit=[(mask(2*i),mask(2*i+1)) for i in range(symbols)]
    zero_to_one=0;one_to_zero=0
    for a,b in digit:
        zero_to_one|=a;one_to_zero|=full^b
    strong=zero_to_one&one_to_zero
    require(strong.bit_count()==((1<<symbols)-1)**2,g)
    for initial in (0,1):
        need0=need1=strong
        total=0
        for places in range(1,8):
            for x,y,w in straight_lines(g,places,11):
                state=full if initial else 0
                for j in range(places-1,-1,-1):
                    reach0,reach1=digit[(x//g**j%g)*g+(y//g**j%g)]
                    state=(reach0 & ~state)|(reach1&state)
                need0 &= state
                need1 &= ~state
                total+=1
                if not need0|need1:break
            if not need0|need1:break
        require(not need0|need1,(g,initial,need0.bit_count(),need1.bit_count()))
        print("base",g,"strong two-state tables",strong.bit_count(),
              "initial",initial,"both targets reached by",total,
              "strict halters with suffix length at most",places)


# A nonsynchronizing digit machine with merging transitions, a mod-2
# factor, and a noncommuting S3 factor whose generators depend on memory.
S3=list(permutations(range(3)))


def act(q,i,j):
    parity,perm,last=q
    trans=S3[(i-j)*(1+2*i+3*last)%6]
    return (parity+i-j)%2,tuple(perm[a] for a in trans),(i+2*j)%3


def ray_states(t,p):
    """Complete strip graph, with primitive direction (t,p)."""
    origin=(0,S3[0],0)
    seen={(0,origin)}
    todo=deque(seen)
    while todo:
        h,q=todo.popleft()
        for i,j in product(range(3),repeat=2):
            nxt=3*h+p*i-t*j
            if not -p<nxt<t:continue
            item=nxt,act(q,i,j)
            if item not in seen:
                seen.add(item);todo.append(item)
    states={act(q,0,0) for h,q in seen if h==0}
    return states


def strip_tests():
    Q=set(product(range(2),S3,range(3)))
    for start in Q:
        seen={start};todo=list(seen)
        while todo:
            q=todo.pop()
            for i,j in product(range(3),repeat=2):
                u=act(q,i,j)
                if u not in seen:seen.add(u);todo.append(u)
        require(seen==Q,start)
    reset={act(q,0,0) for q in Q}
    require(len(reset)==12 and all(len({act(q,i,j) for q in reset})==12
                                  for i,j in product(range(3),repeat=2)),
            "minimum image")
    require(len(ray_states(1,1))==1,"diagonal resonance")
    n=0
    for w in ("AB","AABB","BAAB","ABBAB","BBAAB","ABAAB","AABBAB","BBAAAB","ABAABB"):
        t,p=backward_direction(w)
        found=ray_states(t,p)
        possible={q for q in reset if (t-p)%2 or not q[0]}
        require(found==possible,(w,found,possible))
        n+=1
    print("complete 36-state nonsynchronizing example, minimum rank 12,",
          n,"strip graphs match the parity obstruction, diagonal gives only one state")


def b_adic_checks():
    # Insert a word making the affine map the identity at primes other than
    # 3. This also fixes the first entry of the primitive direction there.
    rng=Random(446468)
    n=0
    for mod in (2,4,5,7,8,10,11,14,20,25):
        for _ in range(6):
            pref="".join(rng.choice("AB") for j in range(7))
            images=((0,0),(1,0),(0,1))
            cur=images
            for reps in range(1,mod**4+2):
                cur=tuple(tuple(a%mod for a in forward(*z,pref)) for z in cur)
                if cur==images:break
            require(cur==images,(mod,pref))
            suffix=rng.randrange(1,16)
            t,p=backward_direction(pref*reps+"B"*suffix)
            require(t%mod==1 and (p-(3**(suffix+1)-1)//2)%mod==0,
                    (mod,pref,suffix))
            n+=1
    print("affine prefix cancellations checked",n)


if __name__=="__main__":
    transfer_tests()
    b_adic_checks()
    for base in (2,3):all_two_state(base)
    strip_tests()
    print("OK")
