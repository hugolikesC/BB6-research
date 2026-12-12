"""Check a projection proof by embedding it back into the actual table.
Removing instructions can only *create* new halts. Published nonhalting
results and empirical cutoffs are never accepted as certificates.
"""
from proof import *
from pathlib import Path

def parts(s):
    words=s.split('_')
    assert len(words)==6 and all(len(x)==6 for x in words)
    a=[x[j:j+3] for x in words for j in (0,3)]
    assert all(x in alphabet or x=='???' for x in a)
    return a

def join(lst):return '_'.join(lst[k]+lst[k+1] for k in range(0,12,2))

def embeds(proj,orig,q):
    # map states of projection BACK into the original machine. No condition
    # on outgoing actions it forbids, as no such action may execute.
    p=parts(proj);m=parts(orig)
    assert q in 'ABCDEF' and p[0] not in ('1RZ','???') and '???' not in p
    image={'A':q};work=['A']
    mirror=p[0][1]!=m[2*(ord(q)-65)][1]
    for a in work:
        for b in (0,1):
            act=p[2*(ord(a)-65)+b]
            if act=='1RZ':continue
            old=m[2*(ord(image[a])-65)+b]
            assert old not in ('???','1RZ')
            assert (act[1]!=old[1])==mirror and old[0]==act[0]
            if act[2] not in image:
                assert old[2] not in image.values()
                image[act[2]]=old[2]
                work.append(act[2])
            assert image[act[2]]==old[2]
    return image

def families(path):
    base=parts(M)
    for row in open(path):
        s,q,x,y,v,p=row.split()
        u,k,w=map(int,(x,y,v))
        assert u==s.count('???')
        if k>=0:
            assert 0<=k<=u and w==math.comb(u,k)*24**k
        else:
            den=25**u-(0 if '1RZ' in s else 24**u)
            assert w>0 and den>0 and w%den==0
        yield s,q,k,w,p

def expand(s,k):
    base=parts(M);a=parts(s)
    holes=[i for i,x in enumerate(a) if x=='???']
    if k<0:
        for vals in itertools.product(alphabet,repeat=len(holes)):
            for i,x in zip(holes,vals):a[i]=x
            if '1RZ' in a:yield join(a)
    else:
        for idx in itertools.combinations(holes,k):
            for i in holes:a[i]=base[i]
            for vals in itertools.product(*([x for x in alphabet if x!=base[i]] for i in idx)):
                for i,x in zip(idx,vals):a[i]=x
                yield join(a)

def prove_regular(s,q,rule):
    m=read(s)
    kind,conf=rule
    if kind=='returns':
        import returncheck
        assert s in (returncheck.LEFT,returncheck.RIGHT) and q=='A'
        # The universal step induction is given in Returns.lean and RETURNS.md.
        returncheck.check(s)
    elif kind=='far':assert far(m,q,conf)
    else:assert blocks(m,q,conf)

def check_rows(filename,regular,more=None,special=None,allow_open=False):
    seen=set()
    tally=Counter()
    halts=Counter()
    scores=Counter()
    winners={};scorers={}
    missing=0
    more=more or {}
    expected=0
    for s,q,k,w,p in families(filename):
        expected+=w
        if (p,'A') in regular:
            embeds(p,s,q)
            if p not in seen:
                prove_regular(p,'A',regular[p,'A'])
                seen.add(p)
            tally['projection']+=w
            continue
        u=s.count('???')
        n=math.comb(u,k)*24**k if k>=0 else 25**u-(0 if '1RZ' in s else 24**u)
        assert n>0 and w%n==0
        v=w//n
        count=0
        for tm in expand(s,k):
            count+=1
            res=special(tm,q) if special else None
            if res is None:
                try:res=solve(tm,q,more)
                except ValueError as e:
                    if not allow_open:raise
                    print('OPEN',tm,q,p,v,flush=True)
                    res=('open',0,0)
            kind,t,b=res
            tally[kind]+=v
            if kind=='halt':
                halts[t]+=v;scores[b]+=v
                winners[t]=tm+' '+q;scorers[b]=tm+' '+q
        assert count==n
    assert sum(tally.values())==expected
    print('weighted pending',expected,'by check',dict(sorted(tally.items())),len(seen),'distinct projections')
    if halts:
        for t in sorted(halts,reverse=True)[:6]:print('time',t,'weight',halts[t],winners[t])
        print('score',max(scores),'weight',scores[max(scores)],scorers[max(scores)])
    return tally,halts,scores

if __name__=='__main__':
    filename,*certs=sys.argv[1:]
    check_rows(filename,load_proofs(certs))
