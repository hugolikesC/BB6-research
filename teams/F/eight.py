"""Exact times and scores for the eight initializations in BusyCoq
SOBCv3.v, TM5 through TM12. Full proof and source link in EIGHT.md.
No proof cache is an input to these checks."""
from proof import read,prefix
from dataclasses import dataclass

# Table, starting time at the common checkpoint, turn state, entrance,
# continuing state, four excess costs and terminal suffix.
@dataclass(frozen=True)
class Pattern:
    table:str
    start:int
    q:str
    h:str
    v:str
    b:int
    e:int
    l:int
    j:int
    terminal:str
    def extra(self):
        return self.b+self.e+self.l
samples={
 5: Pattern('1LB0RB_0RC1RE_1LD1RC_1RB0LC_1RF0RA_1RZ0RA',171737,'C','F','E',0,0,2,0,'001111'),
 6: Pattern('1LB0RB_0RC1RE_1LD1RC_1RB0LC_1RF0RA_1RZ1LB',172355,'C','F','E',0,2,2,0,'001111'),
 7: Pattern('1LB0RB_0RC1RF_1RZ1RD_1LE1RD_1RB0LD_1RF0RA',171737,'D','F','F',0,0,2,0,'0001'),
 8: Pattern('1RB0RD_1LC1RB_1RD0LB_0RB1RE_1RF0RA_1RZ1LD',171753,'B','F','E',0,2,0,0,'001111'),
 9: Pattern('1RB0RF_1LC1RB_0RD0LB_1RZ0LE_1RE0RA_1RD1RE',171751,'B','E','E',2,0,0,2,'0011'),
10: Pattern('1RB0RD_1LC1RB_1RD0LB_0RB1RE_1RF0RA_1RZ0RA',171135,'B','F','E',0,0,0,0,'001111'),
11: Pattern('1RB0RD_1LC1RB_1RD0LB_0RF1RE_1RE0RA_1RZ1RB',171135,'B','E','E',0,0,0,0,'0001'),
12: Pattern('1RB0RD_1LC1RB_1RD0LB_1RF1RE_1RE0RA_1RZ0LE',171143,'B','E','E',0,0,0,2,'0011')}

def check_initial(z):
    s,p,a=prefix(read(z.table),'A',z.start)
    left='11'+'100'*9+'1'+'100'*96
    want={i for i,b in enumerate(left+'0101',-10) if b=='1'}
    assert p==307 and s==z.q and a==want

def micro(z,common=False):
    tab=read(z.table)
    def local(x,p,q,n,y,k,u):
        a=list(map(int,x))
        for _ in range(n):
            assert 0<=p<len(a) and q!='Z'
            a[p],d,q=tab[q,a[p]]
            p+=1 if d=='R' else -1
        assert ''.join(map(str,a))==y and p==k and q==u,(x,p,q,n,y,k,u,a)
    q,h,v=z.q,z.h,z.v
    local('10',0,q,3,'01',-1,q)
    local('10',1,q,2,'01',-1,q)
    local('1',0,q,1,'1',1,q)
    local('000',1,q,4+z.b,'111',3,h)
    local('11',1,h,1+z.e,'10',2,'A')
    local('1',0,v,1,'0',1,'A')
    local('0',0,v,1,'1',1,h)
    local('11',0,'A',2,'01',2,v)
    local('00',1,'A',1+z.l,'01',2,q)
    if common:return
    local('101',0,'A',3+z.j,'001',3,q)
    f=z.terminal
    local('11'+'0'*(len(f)-2),0,v,8 if len(f)==6 else 4,f,len(f),'Z')

def sat(z,w,y,m):
    n=(1<<w)-1-y
    assert 0<=y<1<<w
    return n*(22+z.extra()+4*m)+2*n*(n-1)-12*(w-y.bit_count()),m+n

def first(z,n,m):
    return 12*n+5*m+18+2*(z.b+z.e)+z.l+z.j

def second(z,n):
    return 21*n+30+z.extra()

def final(z,m):
    assert m%3==2
    return m+1276+z.b+2*z.e+(4 if len(z.terminal)==6 else 0),110+(m-2)//3+z.terminal.count('1')

def answer(z):
    # Symbolic polynomial in M=2^p. Keep 3 times the score integral.
    t1,r=sat(z,96,0,1)
    assert r==1<<96 and r%3==1
    p=(r-1)//3
    assert p%2==1
    n3=(1<<105)-r-2
    assert n3>0 and n3%3==2
    # For T extract the constant directly. For the score use 3*s=M+c.
    C=z.start+t1+first(z,96,r)-22-z.extra()-12*p+second(z,p)
    dt,R=sat(z,105,r+1,3*p+4)
    assert R==3*p+4+n3 and (R+2)%3==2
    last,score=final(z,R+2)
    C+=dt+last-2
    A=21+z.extra()+4*n3
    B=3*score-2
    assert 0<A<1<<110 and 0<C<1<<220 and 0<B<1<<110
    return p,A,C,B

def residues(z):
    p,A,C,B=answer(z)
    d=1<<64
    return C%d,(B+pow(2,p,3*d))%(3*d)//3

def verify(z):
    check_initial(z)
    micro(z)
    return answer(z)

if __name__=='__main__':
    for i,z in samples.items():
        print(i,z.table,verify(z),residues(z))
