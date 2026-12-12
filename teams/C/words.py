"""Check the affine labels and finite word counts of ENTROPY.md."""
from collections import Counter
from itertools import product
from timed import START, tick

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')


def coordinates(line, s):
    a,b,k=s
    return (a+b,a) if line==447 else (a+b+2*k,2*b+k)


def label(line,s):
    """Return label, g, A, B, C, d with d Y' = A Y + B S + C."""
    a,b,k=s
    if line==447:
        p=b%2
        if b<a: return ('L',p),4-p,-2,2,3+2*p,1
        if b>=a+4: return ('R',p),1,2,0,5,1
        delta={0:(-1,-1),1:(4,5),3:(0,3)}
        g,c=delta[b-a]
        return ('E',b-a,p),g,2,0,c,1
    if b<=a//3: return ('R',k),3,4,0,4,1
    if a==1 and k==0: return ('U',k),1,4,-2,14,3
    if a==2 and k==1: return ('V',k),-2,4,-2,7,3
    r=a%3
    g=(2,3,0)[r]
    if b==a//3+1: return ('B',r,k),g+2,4,-2,2*r+6,3
    return ('L',r,k),g,4,-2,2*r-9,3


def verify_label(line,s,t):
    S,Y=coordinates(line,s)
    Sp,Yp=coordinates(line,t)
    word,g,A,B,C,d=label(line,s)
    assert (Sp,d*Yp)==(S+g,A*Y+B*S+C),(line,s,t,word)
    assert abs(A)==(2 if line==447 else 4)
    return word


def grid(line):
    count=0
    tables={}
    for a,b,k in product(range(72),range(72),range(2)):
        if line==447:
            if k or a%2==0 or (b and a%4!=3): continue
        elif (a if k else b)%2: continue
        s=(a,b,k)
        t=tick[line](*s)[0]
        if t is None: continue
        key=verify_label(line,s,t)
        data=label(line,s)[1:]
        assert tables.setdefault(key,data)==data
        count+=1
    print('affine rules',line,len(tables),'nonterminal samples',count)


def prefix(line,N,n):
    s=START[line][0]
    S0=coordinates(line,s)[0]
    lam=2 if line==447 else 4
    U=S0+5*(N+n)
    assert lam**(n-1)>4*U*U
    seq=[]
    points=[]
    for _ in range(N+n):
        points.append(coordinates(line,s))
        t=tick[line](*s)[0]
        assert t is not None
        seq.append(verify_label(line,s,t))
        s=t
    # Check the collinearity assertion directly on the two endpoints
    # of each shorter repeated window, extending to a third if available.
    pairs={}
    for i in range(N+1):
        w=tuple(seq[i:i+n-1])
        passed=pairs.setdefault(w,[])
        p=points[i]
        if passed:
            assert p[0]!=passed[0][0]
        if len(passed)==2:
            x,y=passed[0]
            u,v=passed[1]
            assert (u-x)*(p[1]-y)==(v-y)*(p[0]-x)
        else:
            passed.append(p)
    del pairs
    words=[tuple(seq[i:i+n]) for i in range(N)]
    freq=Counter(words)
    unique=sum(v==1 for v in freq.values())
    segment=set()
    for w in words:
        if freq[w]==1: segment.clear()
        else:
            assert w not in segment
            segment.add(w)
    assert N+1<=(unique+1)*(len(freq)-unique+1)
    print('finite windows',line,'length',n,'positions',N,'distinct',len(freq),'singletons',unique)


if __name__=='__main__':
    for line,n in ((447,36),(32,19)):
        grid(line)
        prefix(line,16384,n)
