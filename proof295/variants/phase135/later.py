"""Locate later production of multiplier-seven entries.

These are producer indices. No claim about the much later decision to
halt when any of those entries becomes the front is made in this file.
"""
from prefix import SEED, WARM, P, N, LEVEL, ITEM, Tracker, produce, verify
from search import hbit
import verify as common

LATER=[
    (ITEM-14,LEVEL-30,1),
    (ITEM-8,LEVEL-17,2),
    (ITEM,LEVEL,1),
    (ITEM+6,LEVEL+13,2),
    (367407382957,793831463610,2),
    (367407382965,793831463627,1),
    (367407382971,793831463640,2),
    (505373947557248,1091926180848770,1),
    (505373947557254,1091926180848783,2),
    (1407678290831370993,3041472136426674478,1),
]

def width(r):
    e,rem=divmod(r.n*P-r.b.C-r.y,r.b.L)
    assert rem==0 and 400000000<e<2**80
    assert r.i<2**80 and r.n<2**80
    y=(r.y-r.t*P)*1000//P
    assert 700<y<2300
    a,b=1618033,10**6
    assert a*a<a*b+b*b and (a+1)**2>(a+1)*b+b*b
    # E divided by 2^(4604+e) is within 0.0001 of
    # (3/2) times (q_anchor/2^4604) times (phi^(y-t)-1).
    for j in range(-1,5):
        z=10000<<j if j>=0 else 5000
        low=a**(y-1)*24315**1000>b**(y-1)*(24315+z+1)**1000
        high=(a+1)**(y+2)*24330**1000<b**(y+2)*(24330+2*z-1)**1000
        if low and high:return 4604+e+j+1
    raise ValueError('insufficient margin')

class Complete(Exception): pass

class Pass(Tracker):
    def advance(self,d,u):
        assert self.n<N and self.i<N and self.y>=self.t*P
        assert (hbit(self.n)-self.t)%2==self.p
        assert self.individual<3000
        for j in range(self.t):
            gap=self.y-(self.t-j)*P-self.b.gate[d]
            assert gap>0
            if gap<self.b.L:
                assert j==0
                self.large.append((self.i,self.n-self.t+1,self.t))
                self.widths.append(width(self))
                if len(self.large)==len(LATER):
                    raise Complete
        self.i+=1
        common.Reader.advance(self,d,u)

def locations():
    if not __debug__:raise RuntimeError('enable assertions')
    p,b=verify(False)
    z,q,rows,offset,removed=produce(SEED,90,WARM)
    assert q==p.anchor and z==p.prefix and offset<2**100 and removed<WARM
    r=Pass(b,7132,2,0)
    r.widths=[]
    try:
        for rec in rows:
            assert rec.index+4==r.i
            assert rec.exponent<N and r.n<N and rec.d in (1,3)
            assert r.y==r.n*P-b.C-rec.exponent*b.L
            assert r.y>=r.t*P and (hbit(r.n)-r.t)%2==r.p
            if rec.pairs:r.pairs(rec.parity,rec.pairs)
            else:r.advance(rec.d,rec.parity)
    except Complete:
        assert r.large==LATER
        assert r.i==WARM+4+2*r.cycles+r.individual
        print('Prefix produced with',removed,'takes and',offset.bit_length(),'offset bits')
        print('Explicit advances',r.individual,'repeated pairs',r.cycles)
        print('Original index, level, incoming delay, exponent width')
        assert r.widths[2]==408502139
        for row,bits in zip(r.large,r.widths):print(*row,bits)
        return
    raise AssertionError('expected all ten events')

if __name__=='__main__':locations()
