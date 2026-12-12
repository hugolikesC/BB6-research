"""Check a straight-line proof. Transcript operations are raw move, open,
close, or reuse an earlier closed nonhalting segment after a translation.
Independent of the searcher's two stacks, numeric encoding and excursion logic.
"""
def check(table,script,start='A'):
    src=''.join(table.split('_')).replace('---','1RZ')
    assert len(src)%6==0
    frames=[];segments=[];p=0;t=0;q=start;tape=set();lo=hi=None
    def touch(x,y):
        nonlocal lo,hi
        lo=x if lo is None else min(lo,x)
        hi=y if hi is None else max(hi,y)
    for op in script:
        assert q!='Z'
        if op=='(':
            frames.append((p,t,q,tape.copy(),lo,hi))
            lo=hi=None
        elif op=='.':
            j=(ord(q)-ord('A'))*6+3*(p in tape)
            w,d,q=src[j:j+3]
            assert w in '01' and d in 'LR'
            touch(p,p)
            if w=='1':tape.add(p)
            else:tape.discard(p)
            p+=1 if d=='R' else -1
            t+=1
        elif op==')':
            x,u,b,before,m,n=frames.pop()
            assert t>u and lo<=x<=hi
            inputs=tuple(i in before for i in range(lo,hi+1))
            outputs=tuple(i in tape for i in range(lo,hi+1))
            segments.append((b,lo-x,inputs,outputs,q,p-x,t-u))
            if m is not None:touch(m,n)
        else:
            assert type(op) is int and 0<=op<len(segments)
            b,l,inputs,outputs,target,displ,cost=segments[op]
            x=p+l
            assert b==q and inputs==tuple(i in tape for i in range(x,x+len(inputs)))
            touch(x,x+len(inputs)-1)
            for j,w in enumerate(outputs,x):
                if w:tape.add(j)
                else:tape.discard(j)
            q=target;p+=displ;t+=cost
    assert q=='Z'
    return t,len(tape),p,tape,len(segments)

def certify(s,q='A',report=False):
    from leap import run
    script=[]
    dt,b,p,lo,hi,l,r=run(s,q,script=script)
    t,n,x,a,k=check(s,script,q)
    assert (dt,b,p)==(t,n,x)
    assert sum(1<<i for i in a if i>=0)==r
    assert sum(1<<(-1-i) for i in a if i<0)==l
    if report:
        print('table',s,'start',q,'steps',dt,'ones',n,'head',x,'segments',k,
              'raw',script.count('.'),'applications',sum(type(i) is int for i in script),
              'left',hex(l),'right',hex(r))
    return dt,n,x

if __name__=='__main__':
    import sys
    for line in sys.stdin:
        s,q=line.split()[:2]
        certify(s,q,True)
