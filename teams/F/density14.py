"""Construct artificial halting checkpoints for line 14.

Choose low bits, a width residue and a target near the leading bits. No
randomness and no appeal to a presumed halt on the all-blank computation.
The number of bits of an explicit witness can grow rapidly. The proof and
the small integer plan do not require expanding the witness.
"""
from math import gcd
from code14 import arcs
from map14 import era
import weighted14

def mask(n):return (1<<n)-1

def complete(bits,low,c='S',h=0):
    """Choose a complete code compatible with the supplied low bits."""
    assert 0<=low<=mask(bits)
    if c=='T':return 0,0,0,-4
    for j,r,g,w,q,i,o in arcs(c,h,bits+5):
        if (r^low)&mask(min(bits,j)):continue
        n=max(bits-j,0)
        l,v,p,f=complete(n,((low>>j)+o)&mask(n),q,i)
        assert v>=o
        return j+l,r+((v-o)<<j),g+p,(w<<p)+f
    raise AssertionError((bits,low,c,h))

def itinerary(bits,low,length):
    path=[]
    while bits>1:
        m,r,g,w=entry=complete(bits,low)
        assert m>=3 and 4*m==3*g+3
        path.append(entry)
        bits=max(1,bits-m+1)
        low=((2*(low>>m))-w)&mask(bits)
    if low==1:path.append(complete(3,3))
    while len(path)<max(length,1) or path[-1][3]&1:
        if path and path[-1][3]&1:path.append(complete(3,3))
        else:path.append(complete(6,18))
    assert all(not ((u[3]^v[1])&1) for u,v in zip(path,path[1:]))
    assert not path[-1][3]&1
    return path

def exponents(path,numerator,shift):
    assert 0<numerator<2<<shift
    E=[];q=0
    for j,(m,r,g,w) in enumerate(reversed(path)):
        if j:E.append(q)
        q+=m+g-1
    for i in range(shift,-1,-1):
        if (numerator>>i)&1:E.append(q+shift-i)
    assert all(a<b for a,b in zip(E,E[1:]))
    return E

def indices(a,E):
    i=7*a+3-E[0]
    yield i
    for prev,nxt in zip(E,E[1:]):
        assert i%3==2
        i+=4*(i+1)//3+prev-nxt
        yield i

def plan(bits,low,length,numerator,shift,modulus,residue,accuracy):
    assert modulus>=1 and 0<=residue<modulus and accuracy>=1
    path=itinerary(bits,low,length)
    E=exponents(path,numerator,shift)
    a=0;step=1
    for j in range(len(E)):
        i=list(indices(a,E[:j+1]))[-1]
        # Increasing a by 3^j increases i by 7^(j+1) = 1 mod 3.
        a+=step*((2-i)%3)
        step*=3
    total=sum(g for m,r,g,w in path)
    k=gcd(modulus,7)
    if k==7:
        a+=step*((residue+total-1-3*a)*pow(3*step,-1,7)%7)
        step*=7
    bound=2*E[-1]+accuracy+bits+64
    a+=step*max(0,(bound-3*a+3*step-1)//(3*step))
    h=3*a
    I=list(indices(a,E))
    assert all(i>=2 and i%3==2 for i in I)
    p=4*a+1
    m=h+3+sum(i+1 for i in I)
    g=p+2+sum(4*(i+1)//3 for i in I)
    assert 4*m-3*g==3
    d=h+2+g+m
    rem=residue+total-d
    assert rem%k==0
    loops=(rem//k*pow(7//k,-1,modulus//k))%(modulus//k)
    return path,E,h,I,loops,d+7*loops-total

def gate_input(h,I,loops,changes=()):
    """The designated final precursor, before pulling it back along path."""
    assert h>0 and h%3==0
    p=4*h//3+1
    g=p+1
    z=(((4<<h)-2)<<g)+(1<<p)+(2<<I[0])
    r=(1<<h)+(mask(I[0]+1)<<(h+1))
    m=h+I[0]+3
    pad=[2]*loops
    # A substitution replaces three C_2 to C_2 steps by C_2 to C_5 to C_2.
    # Process from the end so all earlier indices remain valid.
    old=loops+1
    for j in sorted(changes):
        idx=loops-j-3
        assert idx>=1 and idx+3<=old and pad[idx-1:idx+3]==[2]*4
        pad[idx:idx+3]=[5,2];old=idx
    all_i=I+pad+[0]
    for i,j in zip(all_i,all_i[1:]):
        q=4*(i+1)//3
        g+=q
        z=(z<<q)+(1<<(q-1))+(2<<j)-1
        r+=mask(j)<<m
        m+=j+1
    z=2*z+2;g+=1
    assert 4*m-3*g==3 and not r&1
    x=r+((z-4)<<(m-1))
    return h+2+g+m,x,g

def pull(path,d,x):
    for m,r,j,w in reversed(path):
        diff=x-(1<<(d-1))
        assert (diff+w)%2==0
        d-=j
        x=r+((diff+w)<<(m-1))
    return x

def period(q):
    assert q>1 and q%2
    a=2%q;p=1
    while a!=1:a=(a*2)%q;p+=1
    return p*((4+p-1)//p)

def adjustment(path,h,I,loops,modulus,odd,target):
    """Keep the width congruence while imposing a further odd modulus."""
    if odd==1:return loops,[]
    assert 0<=target<odd
    stride=period(odd)
    group0=[stride*(2*i) for i in range(odd-1)]
    group1=[1+stride*(2*i+1) for i in range(odd-1)]
    need=group1[-1]+4
    step=modulus//gcd(modulus,7)
    loops+=step*max(0,(need-loops+step-1)//step)
    d,x,g=gate_input(h,I,loops)
    base=pull(path,d,x)%odd
    t=sum(m-1 for m,r,j,w in path)
    m=(3*g+3)//4
    def coef(j):
        l=m-1-9-3*j
        return pow(2,l+t+2,odd)*(1+3554*pow(2,14+7*j,odd))%odd
    a,b=coef(0),coef(1)
    assert gcd(gcd(a,b),odd)==1
    # Solve a*u+b*v = target-base using Euclid, including composite odd q.
    f=gcd(b,odd)
    u=((target-base)*pow(a,-1,f))%f
    v=((target-base-a*u)//f*pow(b//f,-1,odd//f))%(odd//f)
    assert (base+a*u+b*v-target)%odd==0
    return loops,group0[:u]+group1[:v]

def witness(bits,low,length,numerator,shift,modulus,residue,accuracy,
            odd=1,target=0,maxbits=5000000):
    args=bits,low,length,numerator,shift,modulus,residue,accuracy
    path,E,h,I,loops,d0=plan(*args)
    if 2*d0+64*odd*odd+16*modulus>maxbits:
        raise ValueError(('large witness, use plan only',d0))
    newloops,changes=adjustment(path,h,I,loops,modulus,odd,target)
    d0+=7*(newloops-loops)
    d,x,g=gate_input(h,I,newloops,changes)
    assert x.bit_length()==d
    z=g+d
    assert era(d,x)==(z,1<<(z-1))
    end=weighted14.era(d,x)
    assert end[:2]==(z,1<<(z-1))
    for m,r,j,w in reversed(path):
        diff=x-(1<<(d-1))
        assert (diff+w)%2==0
        dx=d-j;prec=r+((diff+w)<<(m-1))
        assert 0<prec<1<<dx and prec&mask(m)==r
        assert prec not in (1<<(dx-2),1<<(dx-1),3<<(dx-2))
        assert era(dx,prec)==(d,x)
        assert weighted14.era(dx,prec)[:2]==(d,x)
        x=prec;d=dx
    assert d==d0 and d%modulus==residue and x&mask(bits)==low and x%odd==target
    assert abs((x<<shift)-(numerator<<(d-1)))<<accuracy < 1<<(d-1+shift)
    return d,x,z,len(path)+1

if __name__=='__main__':
    assert __debug__
    print('args / start width / low 64 / gate width / returns')
    for args in [(0,0,1,1,0,1,0,20),(1,1,2,1,0,7,4,30),
                 (4,7,3,3,2,25,17,16),(6,18,3,5,2,42,16,25),
                 (5,20,2,13,4,37,5,32),(11,1620,2,1,0,8,4,30),
                 (5,20,3,3,1,35,8,25,7,4),(7,53,3,1,1,22,10,31,15,5),
                 (3,2,2,3,2,14,0,12,127,65)]:
        d,x,z,n=witness(*args)
        print(args,d,x&mask(64),z,n)
    for i in range(8):
        for x in range(1<<i):
            path=itinerary(i,x,2)
            E=exponents(path,1,0)
            assert all(v%3==2 for v in plan(i,x,2,1,0,49,x%49,12)[3])
    print('all 255 suffixes of length at most seven passed planning checks')
