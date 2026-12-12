"""A timed reduction of snapshot 14. No empirical branching rules.

body(h,c,x) starts after the common initial decrement and 1000 sweep.
It returns (cost, gain, fee, start, next_h, next_c, next_x). The next raw
checkpoint L has left value v*2^gain-fee, before any subsequent discharge.
The right side is aligned T(start) if next_c is T. Otherwise it is the
word for (next_h,next_c,next_x), with its leading digits set to start.
"""
from map14 import v2

def gap(h):
    return 13+12*h+3*((4*h+4)//3)

def dest(t,g,fee,n,c,k=0,x=0):
    return t,g,fee,n,k,c,x

def body(h,c,x):
    if c=='A':
        return dest(17+4*h,0,1,0,'D',h,x)
    if c=='F':
        assert h==0
        k=v2(x+1)
        if k:return dest(73+10*k,2,3,2,'A',k,x>>(k+1))
        return dest(73,2,3,0,'D',0,x>>1)
    if c=='E':
        assert h==0
        if x%2:
            t,g,b,n,i,q,y=body(0,'D',x>>1)
            return t+19+gap(0),g+1,b+(1<<g),n,i,q,y
        t=19+gap(0)+6+21
        if x%4==2:return dest(t,1,2,0,'D',1,x>>2)
        if not x:return dest(t,1,2,4,'T')
        k=v2(x)
        return dest(t,1,2,4,'A',k,x>>(k+1))
    p,e=divmod(4*h+4,3)
    b=1<<(p-1)
    if c=='B':
        if e==0:
            if not x:return dest(5,p,b,0,'T')
            k=v2(x)
            return dest(5,p,b,0,'B',k,x>>(k+1))
        t=5+gap(h)
        if e==2:return dest(t+17,p,b+1,0,'E',0,x)
        if x%2:
            u,g,a,n,i,q,y=body(0,'C',x>>1)
            return t+u,g+p,a+(b<<g),n,i,q,y
        if not x:return dest(t+17,p,b+1,2,'T')
        k=v2(x)
        return dest(t+17,p,b+1,2,'C',k,x>>(k+1))
    if c=='C':
        k=v2(x+1)
        y=x>>(k+1)
        t=19+10*k
        if e==0:return dest(t,p,b,0,'C',k,y)
        t+=gap(h)
        if e==2:return dest(t+17,p,b+1,0,'D',0,x+1)
        return dest(t+(17 if k else 27+10*v2(y+1)),p,b+1,2*x+4,'T')
    assert c=='D'
    y=x>>1
    if x%2==0:
        t=19
        if e==0:return dest(t,p,b,0,'D',0,y)
        t+=gap(h)
        if e==2:return dest(t+17,p,b+1,0,'F',0,y)
        t+=6
        if y%2:return dest(t+5+gap(1)+17,p+2,4*b+3,0,'E',0,y>>1)
        if not y:return dest(t+21,p,b+1,4,'T')
        k=v2(x)
        return dest(t+21,p,b+1,4,'B',k,x>>(k+1))
    if e==0:
        if not y:return dest(8,p+1,2*b-1,0,'T')
        k=v2(y)
        return dest(8,p+1,2*b-1,0,'B',k,y>>(k+1))
    t=8+17+gap(h+1)
    if e==1:
        k=v2(y+1)
        return dest(t+17+10*k,p+1,2*b+1,0,'C',k,y>>(k+1))
    if not y:return dest(t+7,p+2,4*b+1,1,'T')
    k=v2(y)
    return dest(t+7,p+2,4*b+1,1,'A',k,y>>(k+1))

def approach(x):
    if x%2:return 0,0,'D',x>>1
    if not x:return 2,0,'T',0
    h=v2(x)
    return 2,h,'A',x>>(h+1)

def discharge(v,n,m):
    assert 0<=m<=v
    return 42*m+12*((v-m).bit_count()-v.bit_count())+10*(n.bit_count()-(n+m).bit_count())

def era(d,x):
    assert d>=1 and x>=0
    u=(1<<(d-1))-1
    time=12*d+21
    n,h,c,r=approach(x)
    while c!='T':
        m=(2<<h)-1-n
        assert m>=0
        if m>=u:return None
        time+=discharge(u,n,m);u-=m
        time+=13+12*v2(u)+6*h
        t,g,b,n,h,c,r=body(h,c,r)
        time+=t;d+=g;u=(u<<g)-b
        if u<=0:return None
    return d,u+n,time+discharge(u,n,u)

def orbit(count,d=12,x=1620):
    s=0
    for j in range(count):
        a=era(d,x)
        if a is None:raise ValueError(('unaligned exit',j,d))
        d,x,t=a;s+=t
    return d,x,s

def blank(limit):
    """Run at most limit complete returns and test equality each time,
    including the last checkpoint. The first raw prefix is checked in test14.
    """
    t,d,x=70717,12,1620
    for j in range(limit+1):
        b=1<<(d-1)
        assert 0<=x<2*b and x!=b//2 and x!=3*b//2
        if x==b:return 'halt',t+84*b+8*d-64,6*d+1
        if j==limit:return 'prefix',t,d,x
        d,x,dt=era(d,x)
        t+=dt
