"""Synthesize arbitrary implementations of the eight-family local rules.
The q, auxiliary A, and continuation V roles are distinct, see SYNTH8.md.
All other state names are free."""
from itertools import product
from collections import Counter
from proof import alphabet
from residual import join

A,Q,V='ABE'
states='ABCDEF'
def solve():
    for h,p,c in product(states,repeat=3):
        t={}
        consistent=True
        for key,x in [(Q+'1','1R'+Q),(Q+'0','1L'+p),(p+'1','0L'+Q),(V+'0','1R'+h),(V+'1','0R'+A),(A+'1','0R'+c),(c+'1','1R'+V)]:
            if t.setdefault(key,x)!=x:consistent=False;break
        if not consistent:continue
        jobs=[('000',1,Q,'111',h),('11',1,h,'10',A),('00',1,A,'01',Q),('101',0,A,'001',Q)]
        def rec():
            needs={};lengths=[]
            for x,i,u,y,v in jobs:
                seen=set()
                while True:
                    if not 0<=i<len(x):
                        if i!=len(x) or u!=v or x!=y:return
                        lengths.append(len(seen))
                        break
                    conf=x,i,u
                    if conf in seen:return
                    seen.add(conf)
                    slot=u+x[i]
                    if slot not in t:
                        if len(t)==11:return
                        actions=needs.setdefault(slot,set(alphabet[:-1]))
                        if i==0:actions.intersection_update(z for z in list(actions) if z[1]=='R')
                        if i==len(x)-1:
                            actions.intersection_update(z for z in list(actions) if z[1]=='L' or (x[:-1]==y[:-1] and z==y[-1]+'R'+v))
                        if not actions:return
                        break
                    b,d,u=t[slot]
                    x=x[:i]+b+x[i+1:];i+=1 if d=='R' else -1
            if not needs:
                yield join([t.get(q+b,'???') for q in states for b in '01']),h,tuple(lengths)
            else:
                target=min(needs,key=lambda z:len(needs[z]))
                for a in sorted(needs[target]):
                    t[target]=a
                    yield from rec()
                    del t[target]
        yield from rec()

from residual import parts,expand
from proof import load_proofs,blocks,read,direct
from eight import samples

def canonical(s,q):
    tab=parts(s);labels={q:'A'};order=[q];out=[]
    mirror=tab[2*(ord(q)-65)][1]=='L'
    for name in order:
        for i in (0,1):
            b,d,r=tab[2*(ord(name)-65)+i]
            if r=='Z':out.append('1RZ');continue
            if r not in labels:labels[r]=chr(65+len(labels));order.append(r)
            out.append(b+('R' if (d=='R')!=mirror else 'L')+labels[r])
    out+=['1RZ']*(12-len(out))
    m=join(out)
    return m
def collect():
    weights=Counter();t=set();masks=set()
    for s,h,w in solve():
        assert s not in masks;masks.add(s)
        for v in expand(s,-1):
            assert v not in t;t.add(v)
            for root in states:weights[canonical(v,root)]+=1
    return t,weights
def jobs(s,h,fees):
    # Check again in bit strings and physical coordinates after completion.
    tab=read(s)
    def walk(x,p,q,n,out,u,exit):
        a=list(map(int,x))
        for _ in range(n):
            assert 0<=p<len(a) and q!='Z'
            a[p],d,q=tab[q,a[p]]
            p+=1 if d=='R' else -1
        assert (p,q,''.join(map(str,a)))==(exit,u,out)
    b,e,l,j=fees
    walk('10',0,Q,3,'01',Q,-1)
    walk('10',1,Q,2,'01',Q,-1)
    walk('1',0,Q,1,'1',Q,1)
    walk('000',1,Q,b,'111',h,3)
    walk('11',1,h,e,'10',A,2)
    walk('1',0,V,1,'0',A,1)
    walk('0',0,V,1,'1',h,1)
    walk('11',0,A,2,'01',V,2)
    walk('00',1,A,l,'01',Q,2)
    walk('101',0,A,j,'001',Q,3)

def verify():
    from eight import verify as verify_big
    t,w=collect()
    print('patterns by free slots',dict(Counter(s.count('???') for s,h,c in solve())))
    print('distinct labelled',len(t),'roots',sum(w.values()),'reachable projections',len(w))
    assert len(t)==678 and len(w)==187 and sum(w.values())==4068
    for s,h,c in solve():
        for m in expand(s,-1):jobs(m,h,c)
    cert=load_proofs(['eight.cert'])
    big={canonical(z.table,'A'):i for i,z in samples.items()}
    assert len(big)==8
    tally=Counter()
    maximum=most=0
    for p,k in sorted(w.items()):
        if p in big:
            assert k==6
            verify_big(samples[big[p]])
            tally['giant']+=k
        elif (p,'A') in cert:
            kind,params=cert[p,'A']
            assert kind=='block' and blocks(read(p),'A',params)
            tally['block']+=k
        else:
            kind,n,b=direct(read(p),'A',40000)
            tally[kind]+=k
            maximum=max(maximum,n);most=max(most,b)
    print('weighted outcomes',dict(sorted(tally.items())))
    print('ordinary maxima',maximum,most,'giant modules',sorted(big.values()))
    assert tally==Counter(giant=48,block=678,translate=2778,halt=564)
    assert (maximum,most)==(7,5)
if __name__=='__main__':verify()
