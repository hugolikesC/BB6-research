"""Tape history invariant. The per-cell state/read recency idea and the
(2,2,4,1) setting are adapted from BusyCoq CTL.v and NG_v1.v."""
from proof import read, prefix, fixedpoint
from functools import cache
import sys

def mark(tab,q,spec,limit=10000):
    k,near,tail,count,full,t,*sizes=spec
    assert k>=1 and near>=0 and tail>=0 and count>=1 and full in (0,1) and t>=0
    zero=0,()
    @cache
    def roll(a,x):
        if not a and x==zero:return ()
        return (x,)+a[:k-1]
    @cache
    def apply(q,d,x):
        b,h=x
        w,d,u=tab[q,b]
        if u=='Z':return 'Z'
        z=(q,b) if full else b
        h=(z,)+h
        if len(h)>near:
            ids=[i for i in range(near+1,len(h)) if h[i]==h[near]]
            if len(ids)>=count:
                i=ids[count-1]
                h=h[:i]+h[i+1:]
        return u,d,(w,h[:near+tail])
    q,p,a=prefix(tab,q,t)
    l=[(int(i in a),()) for i in range(min(a,default=p),p)]
    r=[(int(i in a),()) for i in range(max(a,default=p-1),p-1,-1)]
    out=fixedpoint((l,r,'R',q,zero),(),roll,apply,sizes[0] if sizes else limit)
    if sizes:assert tuple(sizes)==out
    return out

if __name__=='__main__':
    for row in sys.stdin:
        s,q,*_=row.split()
        tab=read(s)
        spec=tuple(map(int,sys.argv[1:])) or (2,2,4,1,1,0)
        res=mark(tab,q,spec)
        if res:print(s,q,*spec,*res,flush=True)
