#!/usr/bin/env python3
"""Exact finite checks for ones.md. The asymptotic argument is in the note."""
from itertools import product
from pathlib import Path
import csv


def require(ok,why):
    if not ok:raise AssertionError(why)


def children(x,y):
    if y%3==0:yield "A",x+y//3,y//3
    if x%3==0:yield "B",x//3,y+x//3-2


def paths(x,y,n):
    if n==0:
        yield ""
    elif x and y:
        for letter,u,v in children(x,y):
            for w in paths(u,v,n-1):yield letter+w


def f(L):return 3*L**2+9*L+4


def off_axis():
    points=0
    for x,y in product(range(-10,11),repeat=2):
        if not x*y or abs(x)+abs(y)>10:continue
        points+=1
        require(next(paths(x,y,5),None) is None,("fifth move",x,y))
    require(next(paths(-9,-1,4),None) is not None,"depth four")
    print("all",points,"nonaxis pairs with |X|+|Y| <= 10, no five-step escape, four attained")
    mask={(2,1),(2,3),(1,0),(3,0),(3,1),(1,3)}
    for x,y in mask:
        require(((x-y)%4,-y%4) in mask,(x,y,"A"))
        require((-x%4,(y-x-2)%4) in mask,(x,y,"B"))
    C=lambda l:4*(l+3)+f(l+4)+6
    require(C(15)==1336 and 25*C(15)**2<4*12_000_000,"l=15")
    require(C(16)==1466 and 25*C(16)**2<4*3**15,"l=16")
    require(3*17**2==867 and 300*2<11*5*3400 and 3400**2<12_000_000,"remaining slack")
    require(36*578**2>12_000_000,"small-r cofactor")
    require(17**4<3*16**4,"ratio")
    require(83*(12_000_000-1)>20*(3*12_000_000+3),"exponent")
    require(12_000_000+577<12_973_698,"long run")
    for N in range(8):
        for a,b in product(range(1,17,3),repeat=2):
            for A,B in [(a,b),(a-18,b-18)]:
                x,y=1+3**N*A,3**N*B
                for _ in range(N):
                    items=list(children(x,y))
                    require(len(items)==1 and items[0][0]=="A",(x,y))
                    _,x,y=items[0]
                require((x%3,y%3)==(2,1) and not list(children(x,y)),(N,A,B))
    # Replacing the common unit residue by 2 invalidates the stopping rule.
    require(list(children(1+3*5,3*8))[0]==("A",24,8) and
            list(children(24,8))==[("B",8,14)],"second unit class")


def actual(x,y):
    yield x,y,0,None
    todo=[(x,y,0,None)]
    while todo:
        x,y,n,j=todo.pop()
        for letter,a,b in children(x,y):
            require(a>=2 and b>=4 and a%4==2 and b%4==0,(x,y,a,b))
            nxt=a,b,n+1,n if letter=="A" and j is None else j
            todo.append(nxt)
            yield nxt


def lifts():
    tested=nodes=longest=0
    for r in range(1,33):
        for q in range(1,80,6):
            for d in (0,1):
                X=2*3**r*q
                best=0
                for x,y,n,j in actual(X,X+4*d-2):
                    if d and j==1:continue
                    nodes+=1
                    best=max(best,n)
                    if j is None:
                        R=3**(r-n)*q
                        require(x==2*R and y==3**(r+1)*q-R-2*(n+1-2*d),(r,q,n))
                # This is only a finite probe. The theorem uses the
                # separate explicit threshold for the asymptotic proof.
                longest=max(longest,best-3*r)
                tested+=1
    print("full small trees",tested,"states after omitting exceptional BA",nodes,
          "max excess over 3r (cofactors 1..79)",longest)
    # A nontrivial axis after a short signed bridge. Taking the axis as
    # instant failure would lose a real integral continuation.
    r,q,j=21,1,17
    R=3**(r-j)*q
    x,y=2*R,-R-2*(j+1)
    _,x,y=next(z for z in children(x,y) if z[0]=="A")
    _,x,y=next(z for z in children(x,y) if z[0]=="B")
    require(x>1 and y==0,(x,y))
    pair=(2*3**r,2*3**r-2)
    for ch in "B"*j+"AB"+"A"*(r-1):
        _,a,b=next(z for z in children(*pair) if z[0]==ch)
        pair=a,b
    print("nontrivial signed axis",x,y,"actual pair after long A",pair)




def off(x,y):
    if not x or not y:return 0
    return max((1+off(a,b) for _,a,b in children(x,y)),default=0)


def repunits():
    # Check cutoff arithmetic and the extremal signed witnesses.
    with Path(__file__).with_name("ones_cutoff.tsv").open() as f0:
        table=list(csv.DictReader(f0,delimiter="\t"))
    high=12_000_000
    for row in table:
        H,l,s,h,u,v,E,L,cut=map(int,row.values())
        require(H==high and 3**(l-1)<=H<3**l,row)
        require(3<=h<=H+1 and h%3==0 and 1+off(-2*h//3,-2*h//3)==s,row)
        require(3<=v<=14*(H+1)+27 and v%6==3 and 1+off(v//3,v//3-2)==u,row)
        require(E==2*(l+3) and L==max(l+4,s+3,E+u+3) and cut==f(L)+E,row)
        high=cut
    require(high==8290,"cutoff")
    for d in (0,1):
        # B^r is always available. A maximal path not starting with
        # exceptional BA either has no A, or has a first A after j B's.
        result=list(range(high+1))
        branches=0
        for j in range(1+d,high+1):
            h=j+1-2*d
            max_s=1+off(-2*h//3,-2*h//3) if h%3==0 else 0
            for s in range(min(high-j,max_s)+1):
                R=3**s
                if (R+2*h)%3:continue
                r=j+s
                y=(3**(r+1)-R-2*h)//3
                k=j+1+max(a[2] for a in actual(2*R+y,y))
                result[r]=max(result[r],k)
                branches+=1
        require(all(k<=3*r-2 for r,k in enumerate(result) if r>0),(d,"excess"))
        require(all(3**k<((3**r-1)//2)**4 for r,k in enumerate(result) if r>=2),(d,"power"))
        print("repunits",d,"through",high,"first-A branches",branches,
              "max (depth-3r, r)",max((k-3*r,r) for r,k in enumerate(result) if r>0),
              "max (depth-2r, r)",max((k-2*r,r) for r,k in enumerate(result) if r>0),
              "BA excluded" if d else "all histories")


if __name__=="__main__":
    off_axis()
    lifts()
    repunits()
    print("OK")
