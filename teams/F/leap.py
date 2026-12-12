"""Exact memoized half-tape excursions by shortest touched prefix. No proof from a timeout."""
from inspect_starts import rules
import sys
class Limit(Exception):pass

def run(s,root='A',space=600,cap=200000,report=False,script=None):
    tab=rules(s)
    M={(q,b):(int(w),1 if d=='R' else -1,r) for (q,b),(w,d,r) in tab.items()}
    cache={(q,d):{} for q in 'ABCDEF' for d in (-1,1)}
    work=serial=0
    def visit(q,d,stack,at=0):
        nonlocal work,serial
        if at>space:raise Limit(('space',at,work))
        key=cache[q,d]
        suffix=stack
        cover=1
        for k in key:
            b=stack&((1<<k)-1)
            node=key[k].get(b)
            if node:
                target,score,time,number=node
                if script is not None:script.append(number)
                return target,stack^b^score,time,k,0
        if script is not None:script.append("(")
        time=0
        while True:
            work+=1
            if work>cap:raise Limit(('iterations',work,at,sum(len(v) for x in cache.values() for v in x.values())))
            w,x,q=M[q,str(suffix&1)]
            if script is not None:script.append(".")
            time+=1
            if q=='Z':
                return q,(suffix&~1)|w,time,cover,1
            if x!=d:
                out=(suffix&~1)|w
                mask=(1<<cover)-1
                if script is not None:script.append(")")
                key.setdefault(cover,{})[stack&mask]=q,out&mask,time,serial
                serial+=1
                return q,out,time,cover,0
            q,v,dt,k,h=visit(q,d,suffix>>1,at+1)
            time+=dt
            suffix=w|(v<<1)
            cover=max(cover,1+k)
            if q=='Z':return q,suffix,time,cover,h+1
    l=r=t=0;q=root
    low=high=0
    for i in range(cap):
        q,r,n,k,h=visit(q,1,r)
        high=max(high,k-1)
        t+=n
        if q=='Z': p=h;break
        q,l,n,k,h=visit(q,-1,l)
        low=min(low,-k)
        t+=n
        if q=='Z': p=1-h;break
    else:raise Limit('root')
    if report:print('work',work,'root returns',i,'reusable rules',sum(len(v) for x in cache.values() for v in x.values()))
    return t,l.bit_count()+r.bit_count(),p,low,high,l,r
if __name__=='__main__':
    for line in sys.stdin:
        s,q=line.split()[:2]
        try:
            ans=run(s,q,report=True)
            print(s,q,*ans[:5],hex(ans[5]),hex(ans[6]),flush=True)
        except Limit as e:print(s,q,'limit',e)
