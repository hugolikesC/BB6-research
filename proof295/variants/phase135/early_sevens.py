"""Finite interval transport for the first two remote sevens of line 135."""
from fractions import Fraction as F
from math import isqrt
from formula import ITEM,LEVEL,Program,B,SEEDS,produce,WARM,fib_mod
from prefix import Tracker,SEED,warm,Bounds,P,delay,verify
from upper import phi_pow

# Prefix calculations already use scale P = 2^2048. Use a wider
# tolerance than their errors. Re-normalise long-block intervals at
# the much smaller scale S to bound their denominator sizes.
TOL = P >> 90
S = 10**24
WIGGLE = F(10,S)
A = ITEM-60
LAST = ITEM-6
pl=F((1<<256)+isqrt(5<<512),2<<256)
pu=pl+F(1,2<<256)
assert pl*pl<pl+1 and pu*pu>pu+1

def odd_escape(b):
    """Overapproximate the low states of a constant odd pair block.

    z = n+3p mod 6. At an ordinary crossing the next bit differs,
    while a possible merge combines two odd entries and keeps it.
    Include ties on every cut and both outcomes of a possible merge.
    """
    def unify(cells):
        w=[]
        for z,l,h in sorted(cells):
            if l>h:continue
            if w and w[-1][0]==z and l<=w[-1][-1]+TOL:
                w[-1]=(z,w[-1][1],max(h,w[-1][-1]))
            else:w.append((z,l,h))
        return w
    def advances(z,l,h,d,flips=True):
        for k,c in enumerate(b.cut[d],1):
            a=max(l,c-TOL)
            x=min(h,b.cut[d][k-2]+TOL) if k>1 else h
            if x<a:continue
            m=z+k+(3 if flips else 0)
            t=delay(m,0)
            j=(k+t)*P-d.bit_length()*b.L
            yield ((m+t)%6,max(t*P,a+j-TOL),x+j+TOL)
    for first in [3,1]:
        C=[[] for _ in range(130)]
        C[0]=[(z,0,16*P) for z in range(6)]
        for i in range(128):
            d=first if i%2==0 else 4-first
            C[i]=unify(C[i])
            if i>0 and not C[i] and not C[i+1]:break
            for z,l,h in C[i]:
                if d==3 and z==4:
                    if l>=8*P:continue
                    h=min(h,8*P)
                C[i+1].extend(advances(z,l,h,d))
                for off in range(-1,3):
                    y=b.cut[d][0]+off*P
                    a=max(l,y-TOL,P);x=min(h,y+TOL)
                    if a<=x:
                        C[i+2].extend(advances(z,a,x,7,False))
                        if off>=1:
                            # A shifted unit changes the parity of
                            # each item. Both now keep the bit fixed.
                            for zz,aa,xx in advances(z,a,x,d,False):
                                C[i+2].extend(advances(zz,aa,xx,4-d,False))
        assert i<=70 and not C[i] and not C[i+1]
        print('Odd escape, first multiplier',first,'empty at',i,'maximum cells',max(map(len,C)))

def force(z,u):
    m=z+1+3*u
    return (m+delay(m,0))%6

def cycles(z,u,h):
    origin=z
    move=0
    for i in range(12+h):
        for _ in range(2):
            m=z+1+3*u
            t=delay(m,0)
            move+=1+t
            z=(m+t)%6
        if i==5+h:
            old=z;delta=move
    slope=4 if not u else 6 if origin in (0,4) else 3
    assert z==old and move-delta==6*slope
    assert abs(delta-(6+h)*slope)<=6
    return z,slope

def check_cycles():
    for z in range(6):
        for u in range(2):
            for h in range(6):cycles(z,u,h)
    assert force(4,1)==4

def phi_y(y):
    j,y=divmod(y,P)
    a=y*2**112//P
    b=a+1
    assert 0<a<b<2**112 and 0<=j<=50
    return pl**j*phi_pow(a)[0],pu**j*phi_pow(b)[1]

def width(r):
    return (fib_mod(r+3,12)-1)%12

def states(b):
    class Local(Tracker):
        def advance(self,d,u):
            if A<=self.i<=LAST:
                self.saved.append((self.n,self.t,self.i,d,u,self.y))
            super().advance(d,u)
    outputs,q,runs,_,_=produce(SEED,limit=40,warm=WARM)
    n,t,p,_=warm(SEED,outputs)
    tracker=Local(b,n,t,p);tracker.saved=[]
    for rec in runs:
        assert rec.index+4==tracker.i
        assert tracker.y==tracker.n*P-b.C-rec.exponent*b.L
        if tracker.i+rec.size>ITEM:
            assert rec.pairs and rec.index+4<A and rec.level==38
            tracker.finish(rec)
            break
        if rec.pairs:tracker.pairs(rec.parity,rec.pairs)
        else:tracker.advance(rec.d,rec.parity)
    rows=tracker.saved
    assert [v[2] for v in rows]==list(range(A,LAST+1))
    return rows

def front_residues():
    p=Program(A)
    r,x,_=p.last
    assert r==38 and p.bits+90==408497534
    q=(p.sum_mod(12)-p.offset)%12
    values={}
    for i in range(A,ITEM,2):
        assert x<=B(r)
        values[i]=(3*q+B(r)+x-3)%12
        q=(q+values[i])%12
        values[i+1]=(q+x+B(r-1)+2)%12
        q=(q+values[i+1])%12
        x+=2
    end=Program(ITEM)
    assert x==end.last[1] and q==(end.sum_mod(12)-end.offset)%12
    return values

def blocks(b):
    rows=states(b)
    values=front_residues()
    for (n,t,i,d,u,y),(nn,tt,*_) in zip(rows,rows[1:]):
        v=values[i]
        assert v%2==u==1 and d==(3 if (i-A)%2==0 else 1)
        m=nn-tt
        def emit(d,h,delta=0):
            nonlocal q
            bit=(d*q+h)%2
            q=(q+bit+delta)%2
            codes.append((d,bit))
        def pair_block(r,x,lo,hi):
            # x, widths and gap are known modulo 12. There is a
            # positive number k of pairs. Here h = k mod 6.
            assert q==(x+width(r-1)-1)%2
            h=((width(r)-x+1)%12)//2
            assert F(1,10**6)<lo<hi<F(1,3) and hi-lo<F(1,10**20)
            assert 0<len(codes)<=8
            return r,tuple(codes),lo,hi,h,width(r+1)%2
        for j in range(t):
            r=n-t+1+j
            a,bb,c=(width(r+k)-1 for k in (-1,0,1))
            # Previous pair ended just above equality, hence one up.
            codes=[(1,(width(r-2)-2)%2)]
            q=width(r-1)%2
            w=(v+j)%12
            gap=y-(t-j)*P
            D=b.cut[d][0]-P
            assert min(abs(gap-z) for z in [D+P,D-P,D-P-b.L])>TOL
            if gap>D+P:
                emit(3,bb-2*w-2,1);emit(1,a+2);x=2
            elif gap>D-P:
                emit(1,0,-w);emit(3,c+w-bb-3,w+1);x=2
            else:
                assert gap>D-P-b.L
                emit(1,0,-w);emit(1,w-bb-1)
                emit(7,bb+3*w-6,w+1);emit(1,a+4);x=4
            yield pair_block(r,x,1/(2*pu)-WIGGLE,1/(2*pl)+WIGGLE)
        codes=[]
        q=(width(n)+width(n-1)-1)%2
        emit(1,width(n+2)-1,-v-t)
        x=(width(n)+v+t+2)%12
        for j in range(n,m):
            emit(1,x-1)
            x=(x-width(j))%12
        assert n<m<=n+3
        ylo=phi_y(y-TOL)[0]
        yhi=phi_y(y+TOL)[1]
        lo=pl/2*(1-pl**(n-m)*(1+d/ylo))-WIGGLE
        hi=pu/2*(1-pu**(n-m)*(1+d/yhi))+WIGGLE
        yield pair_block(m,x,lo,hi)

def transport(b):
    active={z:(F(0),F(64)) for z in range(6)}
    rows=list(blocks(b))
    prev=rows[0][0]
    gates=[]
    L0,L1=F(b.L,P),F(b.L+1,P)
    for index,(r,codes,k0,k1,h,u) in enumerate(rows):
        assert prev<=r and (not index or prev<r)
        nxt={}
        def offer(z,a,b):
            assert a<=b
            a=max(0,int((a-WIGGLE)*S))
            b=int((b+WIGGLE)*S)+1
            if b<0:return
            a,b=F(a,S),F(b,S)
            if z in nxt:
                a=min(a,nxt[z][0]);b=max(b,nxt[z][1])
            nxt[z]=a,b
        def low():
            for w in range(6):offer(w,F(0),WIGGLE)
        if any(d==7 for d,_ in codes):
            assert len(active)==1
            z=next(iter(active))
            l,v=active[z]
            assert l>F(1,20)
            gates.append(r)
            print('Before producer level',r,'scale F_(r+3) for consecutive levels',
                  'previous',prev,'state',z,'interval in 10^-12 units',
                  int(l*10**12),int(v*10**12)+1)
            assert prev==r-1
        for z,(a,c) in active.items():
            # Change the unit from F_(prev+4) to F_(r+4).
            a=a*pu**(prev-r)-WIGGLE
            c=c*pl**(prev-r)+WIGGLE
            if a<=WIGGLE:
                if u:offer(4,(6-3*L1)*k0,(6-3*L0)*k1)
                else:low()
            for _,par in codes:z=force(z,par)
            end,slope=cycles(z,u,h)
            if slope==6:
                offer(end,a+(6-3*L1)*k0,c+(6-3*L0)*k1)
                continue
            l=a+(slope-3*L1)*k1
            v=c+(slope-3*L0)*k0
            if v>=-WIGGLE:offer(end,l,v)
            if l<=WIGGLE:
                if not u or v>=-WIGGLE:low()
                if u:
                    assert slope==3
                    left=max(F(0),-v)*(6-3*L1)/(3*L1-3)
                    right=max(F(0),-l)*(6-3*L0)/(3*L0-3)
                    offer(4,left,right)
        assert nxt
        active=nxt
        prev=r
    assert gates==[LEVEL-30,LEVEL-17]
    print('Blocks',len(rows),'producer levels',rows[0][0],prev)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep Python assertions enabled')
    _,b=verify(False)
    odd_escape(b)
    check_cycles()
    transport(b)
    print('PASS both earlier remote sevens are harmless if reached')
