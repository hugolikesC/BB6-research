"""Exact time and final ones of the first PR_SOBC machine at distance four.
The source proof settles halting. Here all finite rewrites are rechecked on
raw cells, and all skipped paths are weighted. No astronomical list is built.
"""
from dataclasses import dataclass
import sys
if not __debug__:raise RuntimeError('Assertions are required')
S='1RB0LF_1RC1RZ_1LD0RF_1RA0LE_0LD1LD_0RD0RB'
X='10'*9+'11010011000011'
END='0111100011011'
U='011'
V='010101'
def encode(x):return ''.join('100' if b=='0' else '111' for b in x)
def rc(m):return '1'+U*m+'01'

# Represent the current cell by the first symbol on the right, at zero.
# Both stacks have nearest symbol first, exactly as in PR_SOBC.TM1.
def L(x,r):return encode(x)+'1','E','1010'+r
def R(x,r):return encode(x)+'1','C','11'+r
def C(x,r):return encode(x)+'1','C','1'+r
def book(c):
    a,q,b=c
    return a+'11111',q,b   # include all six bits of the left header

def run(c,steps,blanks=''):
    a,q,b=c; w=S.replace('_','')
    for _ in range(steps):
        assert q!='Z'
        assert b or 'R' in blanks,('read beyond right',c,steps,_)
        i=(ord(q)-65)*6+int((b or '0')[0])*3
        x,d,q=w[i:i+3]
        if d=='R':a=x+a;b=b[1:]
        else:
            assert a or 'L' in blanks,('read beyond left',c,steps,_)
            b=(a or '0')[0]+x+b[1:];a=a[1:]
    return a,q,b

def clean(c,blanks):
    a,q,b=c
    return a.rstrip('0') if 'L' in blanks else a,q,b.rstrip('0') if 'R' in blanks else b

def micro():
    # These are equalities with arbitrary unexamined exterior cells, except
    # on a side explicitly marked blank. The proof uses no transition guesses.
    jobs=[
        (L('0','1'),19,L('','1'+U),''),
        (L('10','1'),40,R('11',U),''),
        (L('11','1'),6,L('','1'+V),''),
        (R('',U),3,R('0',''),''),
        (R('',U+V),28,R('10',U),''),
        (R('','01'),48,L('',rc(1)),'R'),
        (book(L('','1')),48,book(C('00','')),'L'),
        (C('',U),7,C('1',''),''),
        (C('0',V),28,C('001',''),''),
        (C('1',V),13,L('','1'+U+'01'),''),
        (R('',U+U+'01'),9,C('000',''),''),
        (C('1','01'),13,L('',rc(0)),'R'),
        (('','A',''),5406,book(L(X,rc(2))),'LR')
    ]
    for a,n,b,ends in jobs:
        got=run(a,n,ends)
        assert clean(got,ends)==clean(b,ends),(a,n,b,got)
    # The 896 steps in the Rocq proof reach the A..F instruction with no
    # nonhalting action. Here the write-one halt is another transition.
    c=run(book(L(END,'1')),896,'L')
    assert c[1]=='B' and c[2].startswith('1')
    a,q,b=run(c,1,'L')
    assert q=='Z'
    return a.count('1')+b.count('1')

# Mathematical terms are DAGs of nonnegative integers. 'low' is a rigorous
# lower bound, 'small' is present only if exact and small. Residues are a
# checksum, not a control-flow approximation.
MASK=(1<<64)-1
CAP=10**8
@dataclass(frozen=True,repr=False,eq=False)
class N:
    op:str
    args:tuple
    low:int
    mod:int
    small:object
    def __repr__(self):return str(self.small) if self.small!=None else f'big#{self.mod:016x}'
    def __add__(self,b):
        b=num(b)
        return term('+',self,b,self.low+b.low,self.mod+b.mod)
    __radd__=__add__
    def __mul__(self,b):
        b=num(b)
        return term('*',self,b,self.low*b.low,self.mod*b.mod)
    __rmul__=__mul__
    def __sub__(self,b):
        assert type(b) is int and 0<=b<=self.low
        return term('-',self,num(b),self.low-b,self.mod-b)
    def pow2(self):
        if self.small!=None and self.small<27:return num(1<<self.small)
        assert self.low>=27
        return N('pow2',(self,),CAP,0 if self.low>=64 else (1<<self.small)&MASK,None)
def num(x):
    if type(x) is N:return x
    assert type(x) is int and 0<=x<=CAP
    return N('lit',(),x,x,x)
def term(op,a,b,low,mod):
    if a.small!=None and b.small!=None and low<=CAP:return num(low)
    return N(op,(a,b),min(low,CAP),mod&MASK,None)
def circuit(values,out):
    cache={}
    def emit(t):
        if t.small!=None:return str(t.small)
        if t in cache:return cache[t]
        args=[emit(a) for a in t.args]
        v='v'+str(len(cache))
        cache[t]=v
        print(v,t.op,*args,file=out)
        return v
    for name,t in values:print(name,'=',emit(t),file=out)

def tokens(s):
    assert set(s)<={'0','1'}
    i=0
    while i<len(s):
        d=1+int(s[i])
        assert i+d<=len(s),('incomplete token',s)
        yield s[i:i+d]
        i+=d

def inc(s):
    out=[];i=c=0
    for a in tokens(s):
        i+=len(a)
        if a=='10':return ''.join(out)+'11'+s[i:],c+40
        out.append('0' if a=='0' else '10')
        c+=22 if a=='0' else 34
    raise ValueError('no carry stop')

def sat(s):
    return ''.join('0' if x=='0' else '11' for x in tokens(s))

def overflow(s,seed):
    y=seed;cost=0
    for a in reversed(list(tokens(s))):
        if a=='0':y='1'+y;cost+=26
        elif a=='11' and y[0]=='0':y='001'+y[1:];cost+=34
        else:
            assert a=='11' and y[0]=='1'
            z,t=inc(y[1:]);y='000'+z;cost+=28+t
    return y,cost

# X = (10)^a_1 b_1 ... (10)^a_l b_l. The exponents are symbolic.
def fill(parts):
    n=cost=num(0)
    for a,s in reversed(parts):
        for x in reversed(list(tokens(s))):
            if x=='0':cost+=22*n
            else:
                cost+=74*n+40*int(x=='10')
                n=2*n+int(x=='10')
        # Sum the geometric progression over a consecutive 10 tokens.
        delta=(n+1)*(a.pow2()-1)
        cost=cost+74*delta
        # delta >= a. Subtracting a huge term is encoded by an equivalent
        # positive recurrence, with this elementary lower-bound certificate.
        cost=discount(cost,a)
        n+=delta
    return n,cost

def discount(cost,a):
    # Called only on I+74*(n+1)*(2^a-1) >= 74*a.
    v=34*a
    if v.small!=None and v.small<=cost.low:return cost-v.small
    return N('-',(cost,v),min(CAP,40*a.low),(cost.mod-v.mod)&MASK,None)

def step(parts):
    n,intrinsic=fill(parts)
    total=intrinsic+22*n*n+140*n+137
    if parts[0][0].small==0:
        assert len(parts)==1
        y,o=overflow(sat(parts[0][1]),'00')
        assert y[0]=='0'
        return [(n,'11'+y[1:])],total+48+o
    ans=[(n,'110')]
    ov=num(48)
    for j,(a,b) in enumerate(parts):
        assert a.low>=2
        y,t=overflow(sat(b),'00' if j+1==len(parts) else '0010')
        ov+=t+34*a
        if y[0]=='0':w='1'+y[1:]
        else:
            z,c=inc(y[1:])
            w='0'+z;ov+=c-6
        ans.append((a-(1 if j==0 else 2),w))
    return ans,total+ov

def skip(parts):
    z=p=num(0)
    for j,(a,s) in enumerate(parts):
        w=sat(s)
        if j+1==len(parts):
            assert w.endswith(END) and len(w)==51
            w=w[:-len(END)]
        u=list(tokens(w))
        assert set(u)<={'0','11'}
        z+=u.count('0');p+=a+u.count('11')
    return z,p

def result(verbose=False,save=None):
    endscore=micro()
    parts=[(num(0),X)]
    time=num(5406)
    for i in range(9):
        parts,dt=step(parts)
        time+=dt
        if verbose:print('round',i+1,'leading pairs',parts[0][0],'word',parts[-1][1],'time',time)
        if i==0:assert parts[0][0].small==1535
    n,c=fill(parts)
    z,p=skip(parts)
    time+=c+22*n*n+92*n+19*z+6*p+897
    ones=endscore+2*(2+2*n)+1+2*z+3*p
    if save:circuit([('time',time),('ones',ones)],save)
    if verbose:print('end local ones',endscore,'T mod 2^64',time.mod,'N mod 2^64',ones.mod)
    return time,ones

if __name__=='__main__':
    if len(sys.argv)>1:
        with open(sys.argv[1],'w') as f:result(True,f)
    else:result(True)
