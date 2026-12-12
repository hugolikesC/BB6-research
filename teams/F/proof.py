"""Independent verifier for finite computations and regular invariants, stdlib only.
All sets, words and stacks here are Python objects, with no C++ state numbering.
"""
import itertools,sys,math
from collections import defaultdict,deque,Counter
from functools import cache
from pathlib import Path
from tracecheck import certify
from digits import DEC,validate
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
M='1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE'
BIG='1RB0RD_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_0RC0RE'
alphabet=[''.join(x) for x in itertools.product('01','LR','ABCDEF')]+['1RZ']

def edits(k,base=M):
    w=base.replace('_','')
    rows=[w[i:i+3] for i in range(0,36,3)]
    for indices in itertools.combinations(range(12),k):
        for values in itertools.product(*([a for a in alphabet if a!=rows[i]] for i in indices)):
            out=rows[:]
            for i,x in zip(indices,values): out[i]=x
            yield '_'.join(out[i]+out[i+1] for i in range(0,12,2))

def read(s):
    w=s.split('_')
    assert len(w)==6 and all(len(a)==6 for a in w)
    assert all(a[i:i+3] in alphabet for a in w for i in (0,3))
    return {(q,b):(int(row[3*b]),row[3*b+1],row[3*b+2])
            for q,row in zip('ABCDEF',w) for b in (0,1)}

def prefix(M,s,n):
    h=0;a=set()
    for t in range(n):
        w,d,s=M[s,int(h in a)]
        if w:a.add(h)
        else:a.discard(h)
        h+=1 if d=='R' else -1
        assert s!='Z'
    return s,h,a

def direct(M,s,n):
    # In each phase the snapshot is the first configuration. Check exact
    # translated repetition on the half-line entered by the segment.
    h=0;a=set(); t=0
    while t<n:
        u=t; q=s; x=h; old=a.copy()
        lo=hi=x
        while t<min(n,max(u+1,2*u)):
            lo=min(lo,h);hi=max(hi,h)
            w,d,s=M[s,int(h in a)]
            if w:a.add(h)
            else:a.discard(h)
            h+=1 if d=='R' else -1;t+=1
            if s=='Z':return ('halt',t,len(a))
            if s!=q or ((h in a)!=(x in old)): continue
            off=h-x
            if off==0:
                if old==a:return ('cycle',0,0)
            elif off>0:
                if {i+off for i in old if i>=lo}=={i for i in a if i>=lo+off}:
                    return ('translate',0,0)
            else:
                if {i+off for i in old if i<=hi}=={i for i in a if i<=hi+off}:
                    return ('translate',0,0)
    return None

def far(M,start,rule):
    # D on the left; mirror the move labels first for D on the right.
    side=rule[0]
    assert side in 'LR'
    T=tuple(map(int,rule[1:]))
    assert len(T)%2==0 and T[0]==0 and all(0<=x<len(T)//2 for x in T)
    D=range(len(T)//2)
    go=defaultdict(set)
    for c in (0,1):go['halt',c].add('halt')
    obligations=[]
    for i in D:
        for (q,b),(w,d,s) in M.items():
            key=((i,q),b)
            if s=='Z': go[key].add('halt')
            elif d!=side:go[key].add((T[2*i+w],s))
            else:
                for j,v in enumerate(T):
                    if v==i:obligations.append((key,((j//2,s),j%2),w))
    while True:
        changed=False
        for key,first,w in obligations:
            nodes={c for v in go[first] for c in go[v,w]}
            if not nodes<=go[key]:go[key]|=nodes;changed=True
        if not changed:break
    closure={(0,start)}
    while True:
        assert 'halt' not in closure
        b={dest for q in closure for dest in go[q,0]}
        if b<=closure:return True
        closure.update(b)

def fixedpoint(initial,base,roll,apply,limit):
    # Separate prefix languages for each stack. Each incoming arc (u,block)->v
    # witnesses an allowed pop from stack label v to u. Saturate all pairs of
    # a pending pop and a compatible incoming arc, in either arrival order.
    inv=defaultdict(set); waiting=defaultdict(set)
    events=deque()
    configurations=set()
    def push(d,u,x):
        v=roll(u,x)
        if (u,x) not in inv[d,v]:
            inv[d,v].add((u,x))
            events.extend((c,u,x) for c in waiting[d,v])
        return v
    def add(c):
        if c in configurations:return
        configurations.add(c)
        a,b,d,z=c
        key=(d,a if d=='L' else b)
        waiting[key].add(c)
        events.extend((c,u,x) for u,x in inv[key])
    a=b=base
    lhs,rhs,inward,state,zero=initial
    assert push('L',a,zero)==a and push('R',b,zero)==b
    for x in lhs:a=push('L',a,x)
    for x in rhs:b=push('R',b,x)
    add((a,b,inward,state))
    checks=0
    while events:
        if len(configurations)>limit:return None
        (a,b,d,z),u,x=events.popleft()
        checks+=1
        if d=='L':a=u
        else:b=u
        edge=apply(z,d,x)
        if edge=='Z':return None
        if edge is None:continue # Infinite internal loop, no exit and no halt
        z,d,x=edge
        if d=='L':b=push('R',b,x)
        else:a=push('L',a,x)
        add((a,b,d,z))
    # Count each joint obligation once, including checks discharged by a local loop.
    assert checks==sum(len(inv[key])*len(need) for key,need in waiting.items())
    return len(configurations),checks

def blocks(machine,start,params):
    w,steps,dr,f,n,m,c,*sizes=params
    assert 1<=w<=64 and steps>=0 and dr in (0,1) and n>=0 and m>=0 and c>0
    zero=(0,)*w
    @cache
    def roll(stack,x):
        if not stack and x==zero:return ()
        if f<0:
            assert n>0 and m>0
            if stack and stack[0][0]==x:
                _,a,b=stack[0]
                return ((x,min(a+1,-f),(b+1)%n),)+stack[1:]
            s=((x,1,1%n),)+stack
            return s if len(s)<m+c else s[:m]+s[m+1:]
        if len(stack)<f:return stack+(x,)
        tail=[x,*stack[f:]]
        if len(tail)>n:
            matches=[j for j in range(n+1,len(tail)) if tail[j]==tail[n]]
            if len(matches)>=c:del tail[matches[c-1]]
        return stack[:f]+tuple(tail[:n+m])
    @cache
    def apply(q,side,x):
        p=0 if side=='R' else w-1
        seen=set()
        while 0<=p<w:
            if (q,p,x) in seen:return None
            seen.add((q,p,x))
            b,d,q=machine[q,x[p]]
            if q=='Z':return 'Z'
            x=x[:p]+(b,)+x[p+1:]
            p+=1 if d=='R' else -1
        return q,('R' if p==w else 'L'),x
    q,h,tape=prefix(machine,start,steps)
    cut=h+(1-dr)
    def word(i):
        return tuple(int(k in tape) for k in range(i,i+w))
    left=[];right=[]
    p=cut
    while p>min(tape,default=cut):
        p-=w;left.append(word(p))
    p=cut
    while p<=max(tape,default=cut-1):
        right.append(word(p));p+=w
    init=left[::-1],right[::-1],('R' if dr else 'L'),q,zero
    res=fixedpoint(init,(),roll,apply,sizes[0] if sizes else 200000)
    if sizes:assert res==tuple(sizes),(res,params)
    return res

def gram(machine,start,k,offset=0):
    # Current symbol stored separately with the state; stack elements are bits.
    # The "side" in a configuration specifies the next pop and the just-written
    # cell is pushed onto the other side exactly once at that transition.
    q,h,tape=prefix(machine,start,offset)
    def roll(s,x):return (x,)+s[:-1]
    # An n-gram stores the head symbol as well unless we carry it separately.
    # Use a distinct saturation below: push according to the CURRENT read's
    # direction and store next read immediately, even if its direction changes.
    mask=(0,)*k
    arcs=defaultdict(set);pending=defaultdict(set);work=deque();seen=set()
    def push(d,t,b):
        v=roll(t,b)
        if (t,b) not in arcs[d,v]:
            arcs[d,v].add((t,b))
            for c in pending[d,v]:work.append((c,t,b))
        return v
    left=right=mask
    push('L',mask,0);push('R',mask,0)
    for i in range(min(tape,default=h),h):
        left=push('L',left,int(i in tape))
    for i in range(max(tape,default=h),h,-1):
        right=push('R',right,int(i in tape))
    def add(c):
        if c in seen:return
        seen.add(c)
        a,s,x,b=c
        w,d,r=machine[s,x]
        key=d,(b if d=='R' else a)
        pending[key].add(c)
        for z,u in arcs[key]:work.append((c,z,u))
    add((left,q,int(h in tape),right))
    while work:
        if len(seen)>3500:return False
        (a,s,x,b),z,u=work.popleft()
        w,d,r=machine[s,x]
        if r=='Z':return False
        if d=='R':add((push('L',a,w),r,u,z))
        else:add((z,r,u,push('R',b,w)))
    assert all(machine[s,x][2]!='Z' for a,s,x,b in seen)
    return True

def load_proofs(files):
    known={}
    for f in files:
        for line in open(f):
            s,q,*h=line.split()
            if h[0][0] in 'LR':
                entry='far',h[0]
            else:entry='block',list(map(int,h))
            known[s,q]=entry
    return known

def solve(s,q,known):
    m=read(s)
    reach={q}
    for _ in range(6):
        reach|={m[u,b][2] for u in reach if u!='Z' for b in (0,1)}
    if 'Z' not in reach:return 'nogate',0,0
    if s==DEC and q=='A':
        assert validate(s)
        return 'decimal',0,0
    if (s,q) in known:
        kind,rule=known[s,q]
        if kind=='far':assert far(m,q,rule)
        else:assert blocks(m,q,rule)
        return kind,0,0
    if s==BIG and q=='A':
        t,n,_=certify(s,q)
        return 'halt',t,n
    a=direct(m,q,160)
    if a:return a
    if any(gram(m,q,k) for k in (1,2,3,4,5)):return 'gram',0,0
    a=direct(m,q,4096)
    if a:return a
    if any(gram(m,q,k,o) for o in (0,80) for k in (6,8,10,12,16,20)):return 'gram',0,0
    a=direct(m,q,80000)
    if a:return a
    raise ValueError('UNCLASSIFIED '+s+' '+q)

def check(k,known):
    stats=Counter();best=most=0;ts=[];ss=[]
    for s in edits(k):
        kind,t,n=solve(s,'A',known)
        stats[kind]+=1
        if t>best:best=t;ts=[]
        if n>most:most=n;ss=[]
        if t and t==best:ts.append(s)
        if n and n==most:ss.append(s)
    assert stats.total()==math.comb(12,k)*24**k
    print('radius',k,stats.total(),dict(sorted(stats.items())))
    print('runtime',best,'ties',len(ts),ts[:3])
    print('score',most,'ties',len(ss),ss[:3])
    return stats,best,most

if __name__=='__main__':
    proofs=load_proofs(['near.cert'])
    for v in (sys.argv[1:] or ['1','2','3']):check(int(v),proofs)
    print('champion started at C',solve(M,'C',proofs)[0])
