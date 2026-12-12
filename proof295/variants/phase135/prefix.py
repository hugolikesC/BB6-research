"""Finite producer and the first pass through the prefix of line 135.

The large reader acting on all the entries thus produced is separate.
"""
from formula import Program,check as check_formula,SEEDS,ITEM,LEVEL,WARM,produce,B
from search import hbit,delay,Bounds,P,N
from prepare import check as startup
from future_skip import Future
from deep import warm
SEED=SEEDS[135]
LARGE=[154,190,203,220,233,250,296,301,309,1165,1178,1195]
ROWS=[LEVEL-30,LEVEL-17,LEVEL]

class Tracker(Future):
    def __init__(self,b,n,t,p):
        super().__init__(b,n,t,p)
        self.i=WARM+4
        self.large=[]
        self.tail=[]
    def advance(self,d,u):
        assert self.y>=self.t*P and (hbit(self.n)-self.t)%2==self.p
        if self.i>=ITEM-2:
            self.tail.append((self.n,self.t,self.p,d,u,self.y))
        for j in range(self.t):
            distance=self.y-(self.t-j)*P-self.b.gate[d]
            assert distance>0
            if distance<self.b.L:
                self.large.append((self.i,self.n-self.t+1+j))
        self.i+=1
        # A cycle skip is legal only when both halves have forced k = 1.
        # The simultaneous comparison separation rules out a large row
        # on either half, even at incoming delay 2.
        from verify import Reader
        Reader.advance(self,d,u)
    def finish(self,rec):
        # Terminal cut is the first half of a known odd-parity pair.
        assert rec.pairs and rec.parity==1 and (ITEM-self.i)%2==0
        before=(ITEM-self.i)//2
        assert 64<before<rec.pairs
        self.pairs(1,before-32)
        for _ in range(32):
            self.advance(3,1);self.advance(1,1)
        assert self.i==ITEM
        self.advance(3,1)
        assert self.i==ITEM+1

def ratios():
    # phi > p/q and phi < u/q. Exponents below use thousandths.
    q=10**6;p=1618033;u=p+1
    assert p*p<p*q+q*q and u*u>u*q+q*q
    def less(d,exponent1000,milli):
        assert (d*10**6)**1000*q**exponent1000 < ((1000*milli-1)**1000)*p**exponent1000
    less(3,5092,260)
    less(1,2211,346)
    less(1,4000,146)
    less(1,5000,91)
    assert q*q*1000>381*u*u
    assert 1680*91<4*320*123
    assert 2*123<1000-260-346-146
    assert 2*15<381-346

def physical_scale(p):
    # U = 2^408502138 and Q = q_* 2^408497534. Work in Q/U units.
    assert p.bits+4604==408502138
    assert 1621*2**4604<1000*p.anchor<1622*2**4604
    a,b,d=1618033,1618034,10**6
    assert a**771*10000**1000>14491**1000*d**771
    assert b**772*10000**1000<14501**1000*d**772
    # Bounds on E−4599 divided by U after allowing 0.0001 for
    # the correction to D/Q and another 0.0001 for the linear offsets.
    assert 3*(14490-10001)*1621 > 2*10901*1000
    assert 3*(14510-9999)*1622 < 2*11000*1000
    assert 3*(LEVEL+4*ITEM+3*p.e0+100)*10000<2**64
    assert 4*1000<3*1621 and 3*1622+1<8*1000

def verify(verbose=True):
    if not __debug__:raise RuntimeError('assertions required')
    startup(135)
    p=check_formula()
    outputs,q,runs,corr,taken=produce(SEED,limit=40,warm=WARM)
    assert outputs==p.prefix and q==p.anchor
    assert q.bit_length()==4605 and p.e0==4599
    assert corr<2**40 and len(outputs)==3072 and taken==17
    # Independently verify the early 12 sevens by explicit short-height production.
    _,_,early,_,_=produce(SEED,limit=1200,warm=WARM)
    assert [u.level for u in early if u.d==7]==LARGE
    n,t,pbit,checks=warm(SEED,outputs)
    assert (n,t,pbit,checks)==(7132,2,0,3968)
    # All twelve seven-producing levels precede the reader anchor.
    # Check the count using the complete direct initial reader too.
    large=[]
    n,t=SEED[3:]
    a,b=B(n-1),B(n)
    for v in SEED[2]+outputs:
        for j in range(t):
            z=a+b+2 if t==2 and j==0 else a+2*b+4
            if v+j>z:large.append(n-t+1+j)
        target=a+2*b+6-n+v+t
        n+=1;a,b=b,a+b+2
        while a+2*b+6-n<=target:n+=1;a,b=b,a+b+2
        t=delay(n,target%2)
        for _ in range(t):n+=1;a,b=b,a+b+2
    assert large==LARGE and (n,t)==(7132,2)
    b=Bounds(q)
    tkr=Tracker(b,n,t,pbit)
    for rec in runs:
        assert rec.index+4==tkr.i
        assert rec.exponent<N and tkr.n<N and rec.d in (1,3)
        assert tkr.y==tkr.n*P-b.C-rec.exponent*b.L
        assert tkr.y>=tkr.t*P and (hbit(tkr.n)-tkr.t)%2==tkr.p
        if tkr.i+rec.size>ITEM:
            tkr.finish(rec)
            break
        if rec.pairs:tkr.pairs(rec.parity,rec.pairs)
        else:tkr.advance(rec.d,rec.parity)
    assert tkr.i==ITEM+1 and tkr.individual+2*tkr.cycles==ITEM+1-3076
    assert tkr.large==list(zip([ITEM-14,ITEM-8,ITEM],ROWS))
    assert [u[:5] for u in tkr.tail]==[(LEVEL-5,0,0,3,1),(LEVEL-2,0,1,1,1),(LEVEL,1,0,3,1)]
    for v,lo in zip(tkr.tail,[1092,1211,1771]):
        assert (1000*lo+50)*P<10**6*v[-1]<(1000*lo+950)*P
    assert tkr.tail[-1][-1]==LEVEL*P-b.C-p.bits*b.L
    assert runs[-1].exponent>1600000000
    assert runs[-1].index>ITEM and p.bits==408497534 and p.offset==6802196
    assert p.anchor_level==14
    ratios()
    physical_scale(p)
    if verbose:
        print('Earlier sevens',LARGE)
        print('Direct reads',tkr.individual,'pairs skipped',tkr.cycles)
        print('Further sevens by zero-based input and level',tkr.large)
        print('Tail',[(s[:5],s[-1]*10**6//P) for s in tkr.tail])
        p.print()
        print('At the level-R checkpoint, binary length of binary length of the 1-count: 408502139')
        print('PASS prefix only')
    return p,b
if __name__=='__main__':verify()
