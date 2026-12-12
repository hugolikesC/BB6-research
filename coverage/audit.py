"""Check the integer weights, small exhaustive spaces and reachability filter.
Run without -O with Python >=3.9. Does not rely on the implementation of tree.cpp.
"""
from pathlib import Path
from itertools import product
from collections import Counter
from functools import lru_cache
from math import comb, perm
import json, csv

HERE=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError('Assertions required')
def read(n,other=False):
    p=HERE/('aux/all-%d.csv'%n if other else 'tree-%d.csv'%n)
    with p.open() as f:
        header=f.readline().split()
        assert int(header[2])==n
        if other or n==6: assert int(header[4])==12
        f.readline()
        d={}
        for tag,t,u,num,w,z in list(csv.reader(f))[1:]:
            t,u,num,w,z=map(int,(t,u,num,w,z))
            key=tag,t,u
            assert 0<u<=min(t,2*n) and key not in d and 0<num<=w<=z
            m=2*n-u
            assert w%(4*n+1)**m==0
            assert z==w//(4*n+1)**m*(4*n+4)**m*(4 if tag=='halt' else 1)
            d[key]=num,w,z
    assert sum(a[1] for a in d.values())==(4*n+1)**(2*n)
    assert sum(a[2] for a in d.values())==(4*n+4)**(2*n)
    return d

# Unsymmetrized literal enumeration including every halting write and direction.
def small(n,cap):
    d=Counter()
    for tab in product(list(product((0,1),(-1,1),range(n+1))),repeat=2*n):
        x=s=t=0
        ones=set()
        seen=[]
        queried=set()
        while True:
            if s==n: tag='halt';break
            if len(queried)==2*n: tag='closed_table';break
            rel=frozenset(v-x for v in ones)
            for i in range(t-1,-1,-1):
                y,q,r=seen[i]
                if s!=q: continue
                if rel==r: tag='cycle_or_translate';break
                dsign=1 if x>y else -1
                if x==y or any(dsign*(z-y)<0 for z,_,_ in seen[i:]):continue
                if all(a*dsign<0 for a in rel|r):tag='fresh_ray';break
            else:
                if t>=cap:tag='frontier';break
                seen.append((x,s,rel))
                a=2*s+(x in ones)
                queried.add(a)
                w,h,s=tab[a]
                if w:ones.add(x)
                else:ones.discard(x)
                x+=h
                t+=1
                continue
            break
        d[tag,t,len(queried)]+=1
    assert d==Counter({k:v[2] for k,v in read(n).items()})

# Count assignments reaching all n graph vertices. k already reached, u used slots.
# Coefficient h counts completions with h terminal slots. Each stop has weight one.
@lru_cache(None)
def reachable(n,k,u,h):
    free=2*n-u
    if h<0 or h>free:return 0
    tot=comb(free,h)*(4*n)**(free-h)
    for j in range(k,n):
        for a in range(max(0,h-2*(n-j)),min(h,2*j-u)+1):
            extra=2*(n-j)
            tot-=comb(n-k,j-k)*reachable(j,k,u,a)*comb(extra,h-a)*(4*n)**(extra-h+a)
    assert tot>=0
    return tot

def audit():
    small(1,1);small(2,6)
    for n in range(1,7):read(n)
    front={}
    for n in range(1,7):
        d=read(n,n<6)
        for u in range(1,12):
            num,w,z=d.get(('frontier',12,u),(0,0,0))
            front[n,u]=num-sum(front[j,u] for j in range(1,n))
            assert front[n,u]>=0
            # Remove the state-size limit. Each leaf k has exactly 2 (n-1)_(k-1) embeddings.
            if u<=2*n:
                factor=sum(2*perm(n-1,j-1)*front[j,u] for j in range(1,n+1))
                assert factor*(4*n+1)**(2*n-u)==w
                assert factor*(4*n+4)**(2*n-u)==z
    d=read(6)
    stats={tag:[sum(a[i] for key,a in d.items() if key[0]==tag) for i in range(3)]
           for tag in sorted(set(k[0] for k in d))}
    bare=[0]*13
    full=[0]*13
    for (k,u),num in front.items():
        if num==0:continue
        assert 1<=k<=6 and k-1<=u<=2*k
        m=12-u
        ways=2*perm(5,k-1)*num
        for h in range(m+1):
            bare[h]+=ways*comb(m,h)*24**(m-h)
            full[h]+=ways*reachable(6,k,u,h)
    assert sum(bare)==stats['frontier'][1] and sum(4**h*c for h,c in enumerate(bare))==stats['frontier'][2]
    assert all(a%240==0 and a<=b for a,b in zip(full,bare))
    out=dict(classes=stats,all_frontier_by_halts=bare,graph_accessible_by_halts=full,
             single_halt_representatives=full[1]//240,
             by_k_then_queries={str(k):[front[k,u] for u in range(1,12)] for k in range(1,7)})
    return out
if __name__=='__main__':
    print(json.dumps(audit(),indent=2))
