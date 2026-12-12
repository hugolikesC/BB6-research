"""Exact run-length acceleration by certifying a parametric path.
Linear guards determine the admissible range of the integer parameter k.
"""
from proof import read
from collections import defaultdict,deque
from dataclasses import dataclass
S='1RB1RZ_1RC1RB_0LD1RE_1RA0LC_1LD0RF_1RA0RB' # IndHaltv1.tm102
@dataclass(frozen=True)
class Form:
    n:int
    d:int=0
    def __add__(self,x):
        if type(x) is int:return Form(self.n+x,self.d)
        return Form(self.n+x.n,self.d+x.d)
    def mul(self,c):return Form(self.n*c,self.d*c)
one=Form(1)
zero=Form(0)
def head(stack):return len(stack)&1 # first non-blank run on far end consists of ones

class Path:
    def __init__(self,table,q='A',a=(),b=()):
        self.tab=table
        self.shortcut=table==read(S)
        self.q=q;self.a=list(a);self.b=list(b)
        self.t=zero;self.bound=None
        for u in (*a,*b):assert self.nonzero(u)
    def restrict(self,k):
        assert k>=0
        if self.bound is None or k<self.bound:self.bound=k
    def nonzero(self,x):
        assert x.n>=0
        if x.n==0:
            if x.d:self.restrict(0)
            return False
        if x.d<0:self.restrict((x.n-1)//(-x.d))
        return True
    def pop(self,w):
        bit=head(w)
        if w:
            v=w[-1]+(-1)
            if self.nonzero(v):w[-1]=v
            else:w.pop()
        return bit
    def push(self,w,b,n=one):
        assert self.nonzero(n)
        if head(w)!=b:w.append(n)
        elif w:w[-1]=w[-1]+n
    def step(self):
        a,b,q=self.a,self.b,self.q
        assert q!='Z'
        if head(b)==1:
            if self.tab[q,1]==(1,'R',q):
                # Any number of literal right moves preserving 1.
                n=b.pop();self.push(a,1,n);self.t=self.t+n;return
            if self.shortcut and q=='D' and head(a):
                # D1 = 0LC, C1 = 1RE, E0 = 1LD. Move one left with both
                # adjacent 1s preserved, iterated over all 1s to the left.
                n=a.pop();self.push(b,1,n);self.t=self.t+n.mul(3);return
        w,d,self.q=self.tab[q,self.pop(b)]
        if d=='R':self.push(a,w)
        else:
            self.push(b,w);self.push(b,self.pop(a))
        self.t=self.t+1
    def key(self):return self.q,len(self.a),len(self.b)
    def vec(self):return tuple(v.n for v in self.a+self.b)
    def try_ray(self,past,depth):
        q,n,m=self.key()
        now=self.vec();inc=[x-y for x,y in zip(now,past)]
        param=[Form(x,d) for x,d in zip(now,inc)]
        u=Path(self.tab,q,param[:n],param[n:])
        for _ in range(depth):
            if u.q=='Z' or u.bound==0:return
            u.step()
        if u.key()!=self.key() or u.a+u.b!=[x+d for x,d in zip(param,inc)]:return
        if u.bound is None:
            assert u.t.n>0 and u.t.d>=0
            return 'infinite'
        r=u.bound+1
        if r<2:return
        assert u.t.n>0 and u.t.n+(r-1)*u.t.d>0
        dt=r*u.t.n+r*(r-1)//2*u.t.d
        v=[Form(x+r*d) for x,d in zip(now,inc)]
        assert all(a.n>0 for a in v)
        self.a=v[:n];self.b=v[n:];self.t=self.t+dt
        return r,dt
    def score(self):return sum(x.n for x in self.a[::2]+self.b[::2])

def search(s=S,q='A',cap=100000,verbose=False):
    path=Path(read(s),q)
    track=defaultdict(lambda:deque(maxlen=5));short=0;jumps=0
    for i in range(cap):
        if path.q=='Z':return ('halt',path.t.n,path.score(),i,jumps)
        if len(path.a)+len(path.b)>90:break
        key=path.key()
        history=track[key]
        leap=None
        for j,past in history:
            if i-j>300:continue
            leap=path.try_ray(past,i-j)
            if leap:break
        if leap=='infinite':return 'infinite',path.t.n,0,i,jumps
        if leap:
            if verbose and (jumps<16 or jumps%100==0):
                print(i,jumps,path.t.n,key,leap,path.vec(),flush=True)
            track.clear();jumps+=1
        else:
            history.append((i,path.vec()))
            path.step()
    return 'open',path.t.n,path.score(),i,jumps,path.vec()[:14]

if __name__=='__main__':
    print(search(verbose=True))
