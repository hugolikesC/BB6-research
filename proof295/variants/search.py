"""Evaluate alternate seeds and identify any halt candidates.

This is exploratory beyond the certified parameter range. All candidates
require a separate proof of bracket separation at the needed scale.
"""
from __future__ import annotations
import sys
from pathlib import Path
from collections import deque
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'teams'/'G'))
from source import B,H,Run
from bounds import Bounds,P,N
from verify import Reader,delay,hbit,synchronize

SEEDS={
    295: (1,4,[4,4,12,26],2,0),
    125: (2,6,[4,12,26,49],4,1),
    135: (1,5,[3,6,12,28],4,2),
}
def initial_tests(seed,outputs):
    _,_,Q,n,t=seed
    checks=0
    for v in Q+outputs:
        for j in range(t):
            r=n-t+1+j
            b,z=B(r),B(r+2)
            checks+=1
            if not (v+j<b or b+2<=v+j<=z-2 or z+1<=v+j<=2*z-2):
                raise ArithmeticError(('early', v,j,n,b,z))
        m=n+1
        while H(m)<=H(n)+v+t:
            m+=1
        p=(H(n)+v+t)%2
        t=delay(m,p)
        n=m+t
        assert (H(n)-t)%2==p
    return n,t,p,checks

def produce(seed,limit=1200,warm=3072,observer=None):
    n,x,Q,*_=seed
    pending=deque(Q)
    q=sum(Q)
    outputs=[]
    runs=[] if observer is None else observer
    anchor=None
    index=e=popped=maxoffset=0
    def emit(d,h,delta=0):
        nonlocal index,e,maxoffset,q
        v=d*q+h
        if anchor is None:
            outputs.append(v)
            pending.append(v)
            assert v>0
            q+=v+delta
        else:
            if observer is not None: observer.offset(h,delta)
            runs.append(Run(index,e,n,'one',d,v%2))
            q=(q+v+delta)%2
            maxoffset=max(maxoffset,abs(h),abs(h+delta))
            e+=d.bit_length()
        index+=1
    a,b=B(n-1),B(n)
    while n<=limit:
        if len(outputs)>=warm and anchor is None:
            assert q==sum(pending)
            anchor=q
            if observer is not None: observer.start(outputs,q)
            q%=2
        assert pending and len(Q)+index-popped>=4
        assert n>=1 and x>=1 and (n>1 or x>=3)
        c,z=b+a+2,2*b+a+4
        if x>b+1:
            emit(1,x-1)
            x-=b+1
            n+=1
            a,b=b,c
        elif x==b+1:
            assert n>=2
            v=pending.popleft()
            popped+=1
            emit(1,z,-v)
            x=v+b+3
        elif x>=2:
            emit(3,b+x-3)
            emit(1,x+a+2)
            x+=2
            if anchor is not None and x<=b:
                assert q==(x+a)%2
                k=1+(b-x)//2
                if observer is not None: observer.offset(2*b+2,0)
                runs.append(Run(index,e,n,'pairs',3,(c-1)%2,k))
                maxoffset=max(maxoffset,2*b+2)
                e+=3*k
                index+=2*k
                x+=2*k
                assert x in (b+1,b+2)
        else:
            v=pending[0]
            pending[0]+=1
            assert n>=3
            if v<b:
                emit(3,b-2*v-2,1)
                emit(1,a+2)
                x=2
            elif b+2<=v<=z-2:
                emit(1,0,-v)
                emit(3,c+v-b-3,v+1)
                x=2
            elif z+1<=v<=2*z-2:
                emit(1,0,-v)
                emit(1,v-b-1)
                emit(7,b+3*v-6,v+1)
                emit(1,a+4)
                x=4
                if observer is not None and observer.complete:break
            else:
                raise ArithmeticError(('producer',n,v,b,z))
    return outputs,anchor,runs,maxoffset,popped
def search(row,limit=1200,warm=3072):
    seed=SEEDS[row]
    prefix,q,runs,corr,popped=produce(seed,limit,warm)
    print('producer',row,'prefix',len(prefix),'base bits',q.bit_length(),'runs',len(runs),'bound bits',corr.bit_length(),'popped',popped,flush=True)
    n,t,p,checks=initial_tests(seed,prefix)
    print('first part',n,t,p,'tests',checks,flush=True)
    b=Bounds(q)
    synchronize(b)
    r=Reader(b,n,t,p)
    for rec in runs:
        assert r.y==r.n*P-b.C-rec.exponent*b.L
        assert (hbit(r.n)-r.t)%2==r.p
        if rec.d==7:
            hit=r.t>0 and r.y-r.t*P<b.gate[7]
            print('seven',rec.level,'t',r.t,'margin x1000',(r.y-r.t*P-b.gate[7])*1000//P,'index bits',rec.index.bit_length(),flush=True)
            if hit:
                print('CANDIDATE',row,rec.level,'index',rec.index,'reader',r.n,'exponent',rec.exponent,flush=True)
                return
        if rec.pairs:r.pairs(rec.parity,rec.pairs)
        else:r.advance(rec.d,rec.parity)
    print('end producer level',limit,'no halt',flush=True)
if __name__=='__main__':
    search(*map(int,sys.argv[1:]))
