"""Independent small-integer arithmetic audit of the line 135 phase test.

Python 3.9+ with assertions enabled. No CLI argument checks the whole early
stream in blocks, and representative phases. An optional argument is the
value of phase128 from a separate certified full-size calculation.
"""
from collections import deque
from math import isqrt
import sys

K = 272334777
R = 588414686
M = (1 << 257) * ((1 << 251) - 9)
P = 1 << 256
UNIT = 1 << 128
ERR = P >> 96


def fib(n, m=0):
    a,b = 0,1
    for digit in bin(n)[2:]:
        a,b = a*(2*b-a),a*a+b*b
        if digit == '1':
            a,b = b,a+b
        if m:
            a,b = a%m,b%m
    return a


def B(n):
    return fib(n+3)-2


def H(n):
    return fib(n+5)-n


def delay(m, parity):
    # Determine adjacent levels by the parity of H and W.
    if (H(m%6)&1) == parity:
        return 0
    r=m+1
    while (B(r%6)+1)&1:
        r+=1
    assert 1<=r-m<=2 and (H(r%6)+r-m)%2==parity
    return r-m


def warm_reader(values):
    n,t=4,2
    checks=0
    sevens=[]
    for i,v in enumerate(values):
        for j in range(t):
            r=n-t+1+j
            b,z=B(r),B(r+2)
            assert v+j<b or b+1<v+j<z-1 or z<v+j<2*z-1
            if v+j>z:sevens.append((i,r))
            checks+=1
        g=H(n)+v+t
        n+=1
        while H(n)<=g:n+=1
        t=delay(n,g&1)
        n+=t
    assert (n,t,checks)==(7132,2,3968)
    return sevens


def pair_block(q,x,n,k):
    # Transition matrix on [q,x,1]. Binary powering modulo M.
    C=2*B(n)+B(n-1)-4
    def compose(f,g):
        a,b,c,s=f
        A,D,E,S=g
        return (a*A%M,(a*D+b)%M,(a*E+b*S+c)%M,s+S)
    z=(1,0,0,0)
    step=(8,3,C,2)
    while k:
        if k&1:z=compose(step,z)
        step=compose(step,step)
        k>>=1
    a,b,c,s=z
    return (a*q+b*x+c)%M,x+s


def producer():
    orig=[3,6,12,28]
    avail=deque(orig)
    n,x=1,5
    q=sum(orig)
    D=q
    e,i=0,len(orig)
    runs=[]
    def emit(v,d,j=0):
        nonlocal q,D,e,i
        if i<3076:
            assert v>0
            orig.append(v)
            avail.append(v)
        else:
            assert abs(v-d*q)<2**40 and abs(v+j-d*q)<2**40
            runs.append((i,e-e0,n,v%2,d,1))
        e+=d.bit_length()
        q+=v+j
        D+=v
        if i>=3076:
            q%=M
            D%=M
        i+=1
    while i<K:
        if i==3076:
            e0=e; q0=q
            assert e0==4599 and n==14 and q==sum(avail) and q.bit_length()==4605
            q%=M
            D%=M
        assert x>0 and n<=38
        a,b=B(n-1),B(n)
        if x>=b+2:
            emit(q+x-1,1)
            x-=b+1
            n+=1
        elif x==b+1:
            assert n>=2
            v=avail.popleft()
            emit(q+B(n+2),1,-v)
            x+=v+2
        elif x==1:
            # Through the prefix generation all tested inputs are small.
            v=avail[0]
            assert v<b
            avail[0]+=1
            emit(3*q+b-2*v-2,3,1)
            emit(q+a+2,1)
            x=2
        else:
            assert 2<=x<=b
            emit(3*q+b+x-3,3)
            emit(q+x+a+2,1)
            x+=2
            if 3076<i<K and x<=b:
                k=min((K-i)//2,(b-x)//2+1)
                assert k>0 and (q+x+a)%2==0
                parity=(b+a+1)%2
                runs.append((i,e-e0,n,parity,0,k))
                z=q
                q,x=pair_block(q,x,n,k)
                D=(D+q-z)%M
                assert (q+x+a)%2==0
                i+=2*k
                e+=3*k
    assert i==K and n==38 and x==11222699
    assert e-e0==408497534 and len(orig)-len(avail)==16
    assert (D-q)%M==6802196 and D%(2**64)==14305638261184206762
    assert D%2==0 and x<=B(n) and (3*q+b+x-3)%2==1
    runs.append((i,e-e0,n,1,3,1))
    return q0,orig,D,runs


def logs(q0):
    # Binary logarithms by repeated squaring of bounded mantissae.
    T=1<<768
    W=1<<320
    def down(a,b):
        e=a.bit_length()-b.bit_length()
        if a<b<<e:e-=1
        u=a*T//(b<<e)
        assert T<=u<2*T
        for _ in range(320):
            u=u*u//T
            e*=2
            if u>=2*T:
                u//=2
                e+=1
        return e
    def bracket(a,b):
        lo=down(a,b)
        p=a.bit_length()-b.bit_length()+2
        hi=p*W-down(b<<p,a)
        assert hi-lo<=2
        return lo,hi
    r=isqrt(5*T*T)
    a=bracket(T+r,2*T)[0]
    b=bracket(T+r+1,2*T)[1]
    def ratio(l,u):
        assert P*l//b==P*u//a
        return P*l//b
    D={x:ratio(*bracket(x,1)) for x in (1,3,7)}
    L=ratio(W,W)
    C=ratio(*bracket(q0*q0*5,1))//2-5*P
    return L,C,D


def first_read(runs,L,C,D):
    n,t,i,e=7132,2,3076,0
    sevens=[]
    suffix=[]
    individual=skipped=0
    near=P
    def check_one(d,p):
        nonlocal n,t,i,e,individual,near
        y=n*P-C-e*L
        if i>=K-2:suffix.append((i,n,t,p,d,y*1000000//P))
        assert y>=t*P
        for j in range(t):
            low=y-D[d]-(t+1-j)*P
            up=low+2*P
            gate=up+L
            near=min(near,abs(low),abs(up),abs(gate))
            assert gate>ERR
            if up<0:sevens.append((i,n-t+1+j))
        z=y-D[d]
        near=min(near,abs(z-P),abs(z+P))
        k=1+(z<P)+(z<-P)
        assert 1<=k<=(2 if d==1 else 3)
        t=delay(n+k,(H(n%6)-t+p)%2)
        n+=k+t
        i+=1
        e+=d.bit_length()
        individual+=1
    for a,z,level,p,d,k in runs:
        assert i==a and e==z
        if d:
            assert k==1 and d in (1,3)
            check_one(d,p)
            continue
        seen={}
        while k:
            # Record the true map on complete high pairs. Above 9 at the
            # start of a pair both halves have forced first crossing.
            y=n*P-C-e*L
            key=(n%6,t)
            if y<9*P:
                seen.clear()
            elif key in seen:
                n0,e0,i0,k0=seen[key]
                length=k0-k
                count=k//length
                assert length>0 and i-i0==2*length
                drift=(n-n0)*P-(e-e0)*L
                if drift<0:
                    nn,tt,ee=n0,t,e0
                    bottom=n0*P-C-e0*L
                    for _ in range(length):
                        bottom=min(bottom,nn*P-C-ee*L)
                        for width in (2,1):
                            tt=delay(nn+1,(H(nn%6)-tt+p)%2)
                            nn+=1+tt
                            ee+=width
                    assert (nn,tt,ee)==(n,t,e) and bottom>=9*P
                    count=min(count,(bottom-9*P)//(-drift))
                if count:
                    n+=count*(n-n0)
                    e+=count*(e-e0)
                    i+=count*2*length
                    skipped+=count*2*length
                    k-=count*length
                    seen.clear()
                    continue
            if y>=9*P:seen[key]=n,e,i,k
            check_one(3,p)
            check_one(1,p)
            k-=1
    assert near>ERR
    assert skipped+individual==K+1-3076
    assert sevens==[(K-14,R-30),(K-8,R-17),(K,R)]
    assert suffix==[(K-2,R-5,0,1,3,1092507),(K-1,R-2,0,1,1,1211667),(K,R,1,1,3,1771247)]
    print('Prefix direct',individual,'skipped items',skipped,'fractional clearance >',near*10**10//P,'/10^10')
    print('Large tests',sevens,'last three inputs',suffix)


def prefix():
    q,orig,D,runs=producer()
    early=warm_reader(orig)
    assert [j for _,j in early]==[154,190,203,220,233,250,296,301,309,1165,1178,1195]
    print('Early large tests',early)
    F=fib(R+4,M)
    E=(3*(F-D-9)-(R-1)-4*K)%M
    assert E%2==0 and (R%6,K%6)==(2,3)
    print('D mod M',D,'F mod M',F)
    print('E-4599 mod 2^256',hex((E//2-4599)%(1<<256)))
    L,C,digits=logs(q)
    first_read(runs,L,C,digits)
    return q,D,L,C,digits

def distance(x):
    return min(x%P,(-x)%P)


def tail(h,L,C,digits):
    assert 0<=h<6*UNIT
    # Use one representative of C+h, with no circular reduction needed.
    now=C+h*(P//UNIT)-961*L
    for shift,d in [(-6,3),(-4,1),(-3,3),(-1,1)]:
        loc=now+shift*L+digits[d]
        assert min(distance(loc),distance(loc-L))>ERR
    # Enumerate n and t satisfying the necessary bit and phase constraints.
    states=set()
    for n in range(now//P-1,now//P+67):
        for t in range(3):
            if (H(n%6)-t)%2==1 and t*P-ERR<=n*P-now<=64*P+ERR:
                states.add((n,t))
    start=len(states)
    assert start>1
    guard=P
    for d,bit in [(3,0),(1,0)]*320+[(1,1),(1,0),(1,0)]:
        new=set()
        for n,t in states:
            y=n*P-now
            assert y>=t*P-ERR
            for j in range(t):
                z=y-digits[d]-(t+1-j)*P
                guard=min(guard,abs(z),abs(z+2*P),abs(z+2*P+L))
                assert z+2*P+L>ERR
            z=y-digits[d]
            guard=min(guard,abs(z-P),abs(z+P))
            k=1+(z<P)+(z<-P)
            t1=delay(n+k,(H(n%6)-t+bit)%2)
            new.add((n+k+t1,t1))
        states=new
        now+=d.bit_length()*L
    assert guard>ERR and len(states)==1
    assert now==C+h*(P//UNIT)+2*L
    n,t=next(iter(states))
    assert (H(n%6)-t)%2==0
    margin=n*P-now-t*P-digits[7]+P+L
    assert abs(margin)>ERR
    return bool(t and margin<0),t,margin,start,guard


def damping(L,C,digits):
    assert 7132*P-C>2*P and 4320*P<3000*L<4322*P
    for d in [1,3,7]:
        assert digits[d]+4*P<9*P
    for n0 in range(6):
        for parity in range(2):
            n=n0
            for j in range(1,23):
                n+=1+delay(n+1,parity)
                assert n<=n0+2*j+9
                if j==4:m=n
                if j==10:
                    assert n-m==12 and (n-m)%6==0
    den=10**12
    a=(den+isqrt(5*den**2))//2
    assert a*a<den*(a+den) and (a+1)**2>den*(a+1+den)
    for d,power,num in [(3,5092,260),(1,2211,346),(1,4000,146),(1,5000,91)]:
        assert (10**6*d)**1000*den**power < (1000*num-1)**1000*a**power
    assert 1000*den**2>381*(a+1)**2
    assert 1000-260-346-146>2*123 and 381-346>2*15
    assert 320*123*4-1680*91>4*1000
    for d,t in [(1,1),(1,3),(1,7),(3,1),(3,3),(7,1)]:
        ratio=(d+1)*t
        assert 7*ratio>=8*d
        for numerator in (ratio,d+ratio):
            for h in range(1,18):
                for c in (1,2):
                    assert ((1000*numerator+d)*den**h < 1000*c*d*a**h
                      or (1000*numerator-d)*den**h > 1000*c*d*(a+1)**h)
    # R is even, 2 mod 3. At R-1 the last pair has x' = B+2.
    j=R%6
    x=B(j-1)+2
    last_sum=(x+B(j-2))%2
    assert last_sum==1 and (last_sum+x-1)%2==1
    q1=(2*last_sum+x-1)%2
    assert q1==0 and (2*q1-B(j)-1)%2==0


def compare_sources(q,D):
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'proof295/variants/phase135'))
    from formula import Program
    program=Program()
    assert program.anchor==q and program.sum_mod(M)==D
    print('Independent modular comparison with formula.py passed.')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    q,D,L,C,digits=prefix()
    damping(L,C,digits)
    print('Damping and adjacent-ratio checks passed.')
    args=sys.argv[1:]
    if '--compare' in args:
        compare_sources(q,D)
        args.remove('--compare')
    if args:
        h=int(args[0],0)
        hit,t,gap,count,guard=tail(h,L,C,digits)
        print('Phase',hex(h),'initial possibilities',count,'delay',t)
        print('Minimum cut guard floor x 10^12',guard*10**12//P,'gate floor x 10^12',gap*10**12//P)
        print('Gate forced at this phase?',hit)
    else:
        for a,b in [(2188413411,2713803391),(2750022577,3428762306),
                    (4144642980,4392543119),(4428762306,4509673682)]:
            for i,expected in [(a-5,False),(a+5,True),((a+b)//2,True),(b-5,True),(b+5,False)]:
                h=i*UNIT//10**9
                assert tail(h,L,C,digits)[0]==expected,(i,expected)
        print('20 artificial phases passed. These do not decide the actual machine.')
