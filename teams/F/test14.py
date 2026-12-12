from weighted14 import *
from soc14 import unit,pulse,spread,cfg,literal,ones
from inspect_starts import simulate
import soc14, map14, sys

def digits(k,v):return ones(3*k)^(spread(v,3)<<2)
def word(h,c,x):
    common='1'+'1000'*h
    suffix={'A':'11000','B':'101000','C':'1001000','D':'10010','E':'1001','F':'1001010'}[c]
    w=common+suffix
    return int(w[::-1],2)+(spread(x,4)<<len(w))
def check_seed():
    from pathlib import Path
    assert Path('../../sources/515.txt').read_text().splitlines()[13].replace('---','1RZ')==soc14.S
    for t,q,p,a in simulate(soc14.S,stop=70717):
        if t==70717:break
    z=tape(0,'T',0,1620)
    assert (t,q,p,len(a))==(70717,'B',27,42)
    assert a==set(range(p-35,p+1))|{p+2+i for i in range(z.bit_length()) if z>>i&1}
    print('literal seed',t,q,p,len(a))
def check_equality(d,raw=False):
    b=1<<(d-1);u=ones(3*d);w=1+2*spread(b,4)
    a,r=u,w;q='L';t=0
    for j in range(100000):
        q,a,r,dt=(pulse(a,r) if q=='L' else None) or unit(q,a,r)
        t+=dt
        if q=='Z':break
    assert (q,t,a.bit_count()+r.bit_count())==('Z',84*b+8*d-64,6*d+1)
    if raw:assert literal('L',u,w,t)==('Z',a,r)
def tape(h,c,x,n):
    if c=='T':return 1+2*spread(n,4)
    assert n<2<<h
    return word(h,c,x)^2*spread(ones(h+1)^n,4)

def check_body(h,c,x,v=2001,d=12,raw=True):
    w,g,b,n,k,p,y=body(h,c,x)
    u=(v<<g)-b
    dt=13+12*v2(v)+6*h+w
    if p=='T':
        z=(g,b,0,'T',n)
    else:
        z=(g,b+(2<<k)-1-n,k,p,y)
    assert map14.carry(h,c,x)==z,(h,c,x,z,map14.carry(h,c,x))
    if raw:
        a=digits(d,v);r=word(h,c,x)
        end=literal('L',a,r,dt)
        want=cfg('L',digits(d+g,u),tape(k,p,y,n))
        assert end==want,(h,c,x,dt,body(h,c,x),end,want)
    return dt
def compare(d,x):
    ans=era(d,x)
    a=ones(3*d);b=1+2*spread(x,4);q='L';t=0
    for j in range(10000):
        q,a,b,u=(pulse(a,b) if q=='L' else None) or unit(q,a,b)
        t+=u
        assert q!='Z'
        if q=='L' and not a&(a+1):break
    else:raise TimeoutError()
    if ans is None:
        assert map14.era(d,x) is None
        return 0
    e,y,k=ans
    assert (a,b,t)==(ones(3*e),1+2*spread(y,4),k),(d,x,e,y,t,k)
    assert map14.era(d,x)==(e,y)
    return 1
if __name__=='__main__':
    assert __debug__
    full=len(sys.argv)>1
    check_seed()
    for d in range(5,65 if full else 13):check_equality(d,d<=(13 if full else 8))
    assert era(12,91)[:2]==(15,1<<14)
    print('equality checks passed')
    n=0
    for c in 'ABCDEF':
        for h in range(1 if c in 'EF' else (10 if full else 3)):
            for x in range(256 if full else 16):
                check_body(h,c,x,v=2048-(x%13));n+=1
    print('raw carries',n)
    for d in range(3,13 if full else 8):
        ok=sum(compare(d,x) for x in range(1<<d))
        print('width',d,'successful',ok,'guard',2**d-ok)
    for n in [1,2,3,10,22,81]:
        d,x,t=orbit(n)
        print(n,d,x%2**64,t.bit_length(),t%2**64)
