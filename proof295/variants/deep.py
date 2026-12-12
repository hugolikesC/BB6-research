"""Streaming search and certificate for a later multiplier-seven gate."""
from __future__ import annotations
from search import SEEDS,produce,B,delay,hbit
from scale import Scale
import verify
import os,sys
from time import process_time as timer

def warm(seed,outputs):
    _,_,Q,n,t=seed
    checks=0
    a,b=B(n-1),B(n)
    for v in Q+outputs:
        for j in range(t):
            u=v+j
            y,z=(a,a+b+2) if t==2 and j==0 else (b,2*b+a+4)
            assert u<y or y+2<=u<=z-2 or z+1<=u<=2*z-2
            checks+=1
        target=2*b+a+6-n+v+t
        p=target%2
        n+=1
        a,b=b,a+b+2
        while 2*b+a+6-n<=target:
            n+=1
            a,b=b,a+b+2
        t=delay(n,p)
        n+=t
        for _ in range(t):a,b=b,a+b+2
        assert (hbit(n)-t)%2==p
    return n,t,p,checks

class Candidate(Exception): pass

class Check:
    def __init__(self,seed,bits,bound):
        self.seed=seed
        self.bits=bits
        self.bound=bound
        self.N=1<<bound
        self.certified=bits>=2*bound+200
        self.count=0
        self.complete=False
        self.sevens=[]
        self.largest=0
    def offset(self,h,delta):
        self.largest=max(self.largest,abs(h),abs(h+delta))
        assert self.largest<self.N
    def start(self,outputs,q):
        self.k=self.i=len(outputs)
        self.e=0
        self.q=q
        n,t,p,tests=warm(self.seed,outputs)
        self.warm_state=n,t,p,tests
        print('warm',len(outputs),q.bit_length(),n,t,p,tests,'CPU',round(timer(),2),flush=True)
        b=self.b=Scale(self.bits,q)
        verify.P=b.P
        verify.CAP=8*b.P
        if self.certified:
            assert q.bit_length()>2*self.bound+200
            assert n>2*self.bound+200
            print('separation',b.separate(self.bound),flush=True)
        print('sync',verify.synchronize(b),'CPU',round(timer(),2),flush=True)
        self.r=verify.Reader(b,n,t,p)
    def append(self,rec):
        r,b=self.r,self.b
        self.count+=1
        P=b.P
        assert rec.index==self.i and rec.exponent==self.e
        assert r.n<self.N and self.i<self.N and self.e<self.N
        assert r.y>=r.t*P and (hbit(r.n)-r.t)%2==r.p
        if self.count%10000==0:
            print('level',rec.level,'records',self.count,'CPU',round(timer(),2),flush=True)
        assert rec.d in (1,3,7) and rec.parity in (0,1)
        if rec.d==7:
            self.sevens.append(rec.level)
            assert r.y==r.n*P-b.C-rec.exponent*b.L
            g=r.y-r.t*P-b.gate[7]
            print('seven',rec.level,'t',r.t,'margin x1000',max(-9999,min(9999,g*1000//P)),'entry bits',rec.index.bit_length(),flush=True)
            if r.t>0 and g<0:
                assert 2*(r.cycles+r.synced)+r.individual==self.i-self.k
                print('GATE',rec.level,'i',hex(self.i),'n',hex(r.n),'t',r.t,'e',hex(self.e),flush=True)
                raise Candidate
        if rec.pairs:
            assert rec.d==3 and rec.pairs>0
            r.pairs(rec.parity,rec.pairs)
        else:r.advance(rec.d,rec.parity)
        self.i+=rec.size
        self.e+=rec.bits

def search(row,limit,anchor,bits,bound):
    seed=SEEDS[row]
    c=Check(seed,bits,bound)
    try:
        _,_,_,co,p=produce(seed,limit,anchor,c)
        print('no hit',co.bit_length(),p,'cpu',round(timer(),2),flush=True)
    except Candidate:
        print('candidate',row,c.sevens[-1],'bound',c.largest.bit_length(),'certified parameters',c.certified,'cpu',round(timer(),2),flush=True)
        return c

if __name__=='__main__':
    os.nice(15)
    if not __debug__:raise ValueError('assertions required')
    search(*map(int,sys.argv[1:]))
