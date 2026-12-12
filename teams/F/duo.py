"""Straight two-block replay. See COMPOSE.md and BusyCoq RWLAcc.v.
Every repeated sweep here is just one local computation applied to
a whole run of equal words with the adjacent word preserved."""
from proof import read,prefix
from functools import cache
import sys

def replay(table,q,width,steps):
    assert 1<=width<=64 and steps>0
    tab=read(table)
    blank=(0,)*width
    @cache
    def cross(l,r,q,side):
        bits=list(l+r)
        p=width if side else width-1
        n=0
        while 0<=p<2*width and q!='Z':
            bits[p],d,q=tab[q,bits[p]]
            p+=1 if d=='R' else -1
            n+=1
            if n>1000000:raise ValueError('local limit')
        if q!='Z':assert p in (-1,2*width)
        return tuple(bits[:width]),tuple(bits[width:]),q,p==2*width,n
    # Two stacks of physical words. The cut-nearest word is last.
    left=[];right=[]
    def pop(w):
        if not w:return blank
        b,n=w[-1]
        if n==1:w.pop()
        else:w[-1]=(b,n-1)
        return b
    def push(w,b,n):
        assert n>=1
        if not w and b==blank:return
        if w and w[-1][0]==b:w[-1]=(b,n+w[-1][1])
        else:w.append((b,n))
    side=True
    t=0
    for i in range(steps):
        l,r=pop(left),pop(right)
        a,b,u,d,n=cross(l,r,q,side)
        t+=n
        if u=='Z':
            value=sum(a)+sum(b)+sum(sum(word)*k for w in (left,right) for word,k in w)
            return t,value,i+1
        # Detect repeated sweeps only AFTER popping once. Empty stacks
        # can always supply zero, but the repeat shortcut only uses
        # blocks physically present in the finite representation.
        k=0
        if d:
            if side and u==q and b==l and right and right[-1][0]==r:
                _,k=right.pop()
            push(left,a,k+1);push(left,b,1)
        else:
            if not side and u==q and a==r and left and left[-1][0]==l:
                _,k=left.pop()
            push(right,b,k+1);push(right,a,1)
        t+=n*k
        q=u;side=d
    return None

def recurrence(table,q,until):
    # A positive-duration translated repetition. At time start the head
    # and tape have absolute coordinates p and state s.
    assert until>=2
    start=1<<((until-1).bit_length()-1)
    tab=read(table)
    s,p,a=prefix(tab,q,start)
    old=a.copy()
    u,z=p,s
    lo=hi=p
    for _ in range(start,until):
        lo=min(lo,p);hi=max(hi,p)
        w,d,s=tab[s,int(p in a)]
        assert s!='Z'
        if w:a.add(p)
        else:a.discard(p)
        p+=1 if d=='R' else -1
    assert z==s
    delta=p-u
    if delta>0:
        assert {i+delta for i in old if i>=lo}=={i for i in a if i>=lo+delta}
    elif delta<0:
        assert {i+delta for i in old if i<=hi}=={i for i in a if i<=hi+delta}
    else:assert a==old
    return True

if __name__=='__main__':
    for row in sys.stdin:
        s,q,w,n=row.split()
        print(s,q,replay(s,q,int(w),int(n)),flush=True)
