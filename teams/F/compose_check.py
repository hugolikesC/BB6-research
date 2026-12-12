"""Check the 100 compound search using literal first exits and a fresh
run on every complete rooted table, after folding reachable isomorphisms."""
from residual import *
from synth8 import canonical
from eight import samples,verify
from eight_more import check,info
from duo import replay
from functools import cache

def job(s,x,p,q,y,r,u):
    table=parts(s)
    seen=set()
    while 0<=p<len(x):
        assert (x,p,q) not in seen
        seen.add((x,p,q))
        z=table[2*(ord(q)-65)+int(x[p])]
        assert z not in ('???','1RZ')
        b,d,q=z;x=x[:p]+b+x[p+1:]
        p+=1 if d=='R' else -1
    assert (x,p,q)==(y,r,u)
    return len(seen)

def check_mask(s):
    assert job(s,'1',0,'B','1',1,'B')==1
    return [job(s,*row) for row in [
        ('10',1,'B','01',-1,'B'),
        ('110',1,'E','101',3,'B'),
        ('1111',1,'E','1001',4,'E'),
        ('100010',2,'B','111101',6,'B'),
        ('1000111',2,'B','1111001',7,'E')]]

def verify_all(source):
    roots=Counter()
    masks=set()
    byhole=Counter()
    peak=[0]*5
    for row in open(source):
        s,q,v,m,f,k,l,j=row.split()
        assert (q,v)==('B','E') and s not in masks
        h=int(f);m=int(m)
        assert m==24 and s.count('???')==h and '1RZ' not in s
        masks.add(s);byhole[h]+=1
        costs=check_mask(s)
        assert [costs[i] for i in (0,1,3)]==list(map(int,(k,l,j)))
        peak=list(map(max,peak,costs))
        weight=0
        for tm in expand(s,-1):
            weight+=1
            for q in 'ABCDEF':
                roots[canonical(tm,q)]+=m
        assert weight==25**h-24**h
    assert len(masks)==242 and byhole=={1:218,2:23,3:1}
    assert sum(roots.values())==453024
    print('masks',len(masks),'by holes',dict(sorted(byhole.items())),'peak costs',peak)
    print('reachable descriptions',len(roots),'weight',sum(roots.values()),flush=True)
    regular=load_proofs(['compound.cert'])
    reg={canonical(p,q):(p,q,r) for (p,q),r in regular.items()}
    pairs={canonical(s,'A'):(s,*map(int,(w,n,t,b))) for s,w,n,t,b in map(str.split,open('compound.pairs'))}
    giants={canonical(z.table,'A'):i for i,z in samples.items()}
    assert len(giants)==8
    assert len(pairs)==19 and len(reg)==28
    assert (set(reg)|set(pairs)|set(giants)|set(info))<=set(roots)
    totals=Counter();stops=Counter();ones=Counter();big=Counter()
    for k,v in sorted(roots.items()):
        if k in reg:
            prove_regular(*reg[k]);totals['invariant']+=v
        elif k in giants:
            i=giants[k];verify(samples[i]);big[i]+=v;totals['giant']+=v
        elif k in info:
            status,_=check(k);totals[status]+=v
        else:
            if k in pairs:
                s,w,n,t,b=pairs[k]
                assert replay(s,'A',w,n)==(t,b,n)
                status='halt'
            else:
                answer=direct(read(k),'A',10000)
                if answer is None:answer=solve(k,'A',{})
                status,t,b=answer
            totals[status]+=v
            if status=='halt':stops[t]+=v;ones[b]+=v
    assert sum(totals.values())==453024
    print('all outcomes',dict(sorted(totals.items())))
    print('giant cases',dict(sorted(big.items())))
    print('ordinary maxima',max(stops),max(ones))
    print('halt',totals['halt']+totals['giant'],'nonhalt',453024-totals['halt']-totals['giant'])
    assert big=={i:24 for i in range(5,13)}
    assert (max(stops),max(ones))==(3017970060,10594)
    assert totals['halt']+totals['giant']==162744

if __name__=='__main__':
    verify_all(sys.argv[1] if len(sys.argv)>1 else 'compound.out')
