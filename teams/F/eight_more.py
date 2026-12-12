"""Inductive and drift variants of the eight-machine counter.
Applies to some of the tables in the compound increment search."""
from dataclasses import replace
from eight import samples,read,prefix,sat,micro
from synth8 import canonical
from eight_test import compare
from functools import cache

def variant(last,d):
    return replace(samples[last],table=samples[last].table.replace('0RB1RE',d+'1RE'))
def enter(z,q,t,a,b):
    s,p,x=prefix(read(z.table),q,t)
    w='11'+'100'*a+'1'+'100'*b
    assert s=='B' and x=={i for i,v in enumerate(w+'0101',p+1-len(w)) if v=='1'}

def loop(z,a,b):
    assert a>0 and b>0 and (a+b)%2==0
    w=a+b
    cost,m=sat(z,b,0,1)
    assert m==1<<b
    cost+=12*b+15+z.e
    t,m=sat(z,w,1<<b,m+1)
    assert m==1<<w and m%3==1
    return cost+t+12*w+19+m+2*z.e,w+1,(m-1)//3

def escape(z):
    t,m=sat(z,4,0,1)
    assert m==16
    t+=12*4+23+m+2*z.e
    assert t in (849,883)
    t2,m=sat(z,15,(1<<10)+(1<<5),1)
    assert m==31712 and m%3==2
    return t+t2+12*15+14+m+2*z.e

def local(z,d):
    micro(z,common=True)
    tab=read(z.table)
    if d=='0LA':
        # E scanning 110 on the right -> 0 B< 01.
        p,q,a=0,'E',[1,1,0]
        for _ in range(6):
            assert 0<=p<3
            a[p],f,q=tab[q,a[p]]
            p+=1 if f=='R' else -1
        assert (p,q,a)==(0,'B',[0,0,1])
    else:
        # E scanning 1101 on the right -> 00 B< 01.
        p,q,a=0,'E',[1,1,0,1]
        for _ in range(7):
            assert 0<=p<4
            a[p],f,q=tab[q,a[p]]
            p+=1 if f=='R' else -1
        assert (p,q,a)==(1,'B',[0,0,0,1])
        assert tab['E',1]==(0,'R','A') and tab['A',1]==(0,'R','D')
        assert tab['D',0]==(1,'R','C') and tab['C',0]==(1,'R','D')

def cases():
    for case,t0,u0 in [(10,196,757),(8,218,803)]:
        z=variant(case,'0LA')
        for q,dt in [('A',0),('C',4),('D',1)]:
            yield canonical(z.table,q),z,q,t0+dt,'0LA'
        z=variant(case,'1RC')
        yield canonical(z.table,'A'),z,'A',u0,'1RC'
info={s:(z,q,t,d) for s,z,q,t,d in cases()}

@cache
def check(s):
    z,q,t,d=info[s]
    assert canonical(z.table,q)==s
    local(z,d)
    if d=='0LA':
        enter(z,q,t,3,1)
        dt,a,b=loop(z,3,1)
        assert (a,b)==(5,5)
        enter(z,q,t+dt,a,b)
        return 'growing',t+dt
    enter(z,q,t,5,4)
    return 'escape',t+escape(z)

def exercises():
    for i in (8,10):
        z=variant(i,'0LA')
        for w in (2,4,6,8):
            for a in range(1,w):
                dt,c,d=loop(z,a,w-a)
                compare(z,'0011'+'100'*a+'1'+'100'*(w-a),1,dt,'11'+'100'*c+'1'+'100'*d,1)
        z=variant(i,'1RC')
        for a in range(1,5):
            for b in (2,4,6,8):
                dt,m=sat(z,b,0,1)
                dt+=12*b+23+m+2*z.e
                compare(z,'11'+'100'*a+'1'+'100'*b,1,dt,
                    '11'+'100'*(a-1)+'111'+'100'*b+'111'+'100'*((m-1)//3),1)
if __name__=='__main__':
    for s in info:print(s,*check(s))
    exercises()
