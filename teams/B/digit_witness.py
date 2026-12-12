#!/usr/bin/env python3
"""Find shortest local errors in a synchronized-digit invariant for the two counters.

Input JSON has base, initial, accept and transition. For digit pair (i,j) in
most-significant-first order use transition[state][base*i+j]. Coordinates
are positive. Leading pairs of zeroes are automatically ignored.
"""
from collections import deque
from dataclasses import dataclass
from itertools import product
import argparse
import json
from pathlib import Path
from random import Random


@dataclass
class DFA:
    base: int
    initial: int
    accept: list
    transition: list

    def __post_init__(self):
        g=self.base
        if type(g)!=int or g<2:
            raise ValueError("base must be an integer >= 2")
        n=len(self.transition)
        def is_state(x):
            return type(x)==int and 0<=x<n
        if not is_state(self.initial) or not all(map(is_state,self.accept)):
            raise ValueError("invalid initial or accepting state")
        if not all(len(r)==g*g and all(map(is_state,r)) for r in self.transition):
            raise ValueError("each transition row needs base squared valid states")
        self.accept=frozenset(self.accept)

    def step(self,q,i,j):
        if q==-1:
            if i==j==0:return -1
            q=self.initial
        return self.transition[q][self.base*i+j]

    def contains(self,x,y):
        if min(x,y)<1:return False
        g=self.base
        digits=[]
        while x or y:
            digits.append((x%g,y%g))
            x//=g
            y//=g
        q=self.initial
        for i,j in reversed(digits):
            q=self.transition[q][i*g+j]
        return q in self.accept


def shortest(g,start,transitions,final):
    """Breadth first search, storing only parent states and pairs of digits."""
    todo=deque([start])
    parent={start:None}
    while todo:
        state=todo.popleft()
        if final(state):
            x=y=k=0
            power=1
            while state!=start:
                state,i,j=parent[state]
                x+=power*i
                y+=power*j
                power*=g
                k+=1
            return k,x,y
        for i,j,nxt in transitions(state):
            if nxt not in parent:
                parent[nxt]=state,i,j
                todo.append(nxt)
    return None


def positive(a):
    g=a.base
    def edges(s):
        q,X,Y=s
        for i,j in product(range(g),repeat=2):
            yield i,j,(a.step(q,i,j),X or i>0,Y or j>0)
    return shortest(g,(-1,False,False),edges,lambda s:s[0] in a.accept and s[1] and s[2])


def diagonal(a):
    g=a.base
    def edges(s):
        q,delta,pos=s
        for i,j in product(range(g),repeat=2):
            d=g*delta+j-i
            if 0<=d<=1:
                yield i,j,(a.step(q,i,j),d,pos or i>0)
    return shortest(g,(-1,0,False),edges,lambda s:s[0] in a.accept and s[2])


def escape(a,letter):
    """Read synchronized pairs for a source and its image under A or B.

    Let u be the smaller subtrahend and v the larger coordinate at the input.
    The image consists of v-u and 3*u or 3*u+1 in the respective order.
    r is the high-digit borrow for v-u, s the high-digit carry for the triple.
    """
    g=a.base
    B=(letter=="B")
    threshold=1+int(B)
    def edges(z):
        q,Q,r,s,small,remaining=z
        for i,j in product(range(g),repeat=2):
            u,v=(i,j) if B else (j,i)
            q1=a.step(q,i,j)
            for R in range(2):
                w=g*r+v-u-R
                if not 0<=w<g:continue
                for S in range(3):
                    t=3*u+S-g*s
                    if not 0<=t<g:continue
                    X,Y=(t,w) if B else (w,t)
                    yield i,j,(q1,a.step(Q,X,Y),R,S,small or u>0,
                               min(threshold,g*remaining+w))
    def final(z):
        q,Q,r,s,small,remaining=z
        return q in a.accept and Q not in a.accept and r==0 and s==int(B) and small and remaining==threshold
    return shortest(g,(-1,-1,0,0,False,0),edges,final)


def local_error(a,x,y):
    if not a.contains(x,y):return None
    if y-x in (0,1):return "hit",None
    if x>y:letter,z="A",(x-y,3*y)
    else:letter,z="B",(3*x+1,y-x)
    if a.contains(*z):return None
    return letter,z


def witness(a):
    if positive(a) is None:return {"case":"empty on positive pairs"}
    options=[("hit",diagonal(a)),("A",escape(a,"A")),("B",escape(a,"B"))]
    candidates=[(k,x,y,name) for name,value in options if value is not None for k,x,y in [value]]
    if not candidates:
        raise ArithmeticError("nonempty closed diagonal-free set found, check the theorem and implementation")
    k,x,y,name=min(candidates)
    ans=local_error(a,x,y)
    if ans is None or ans[0]!=name or k>=36*(len(a.transition)+1)**2:
        raise ArithmeticError("invalid witness")
    return {"case":name,"digits":k,"start":[x,y],"image":ans[1]}


def brute(a,limit):
    """Independent search through short canonical integer pairs."""
    g=a.base
    found={}
    for x,y in product(range(1,g**limit),repeat=2):
        ans=local_error(a,x,y)
        if ans is None:continue
        tag,image=ans
        z=max(x,y) if not image else max(x,y,*image)
        size=1
        while z>=g**size:size+=1
        if size<=limit:found[tag]=min(found.get(tag,limit+1),size)
    return found


def trie(g,points):
    rows=[[-1]*(g*g)]
    accepting=set()
    for x,y in points:
        q=0
        digits=[]
        while x or y:
            digits.append(g*(x%g)+y%g)
            x//=g;y//=g
        for digit in reversed(digits):
            if rows[q][digit]==-1:
                rows[q][digit]=len(rows)
                rows.append([-1]*(g*g))
            q=rows[q][digit]
        accepting.add(q)
    reject=len(rows)
    rows.append([reject]*(g*g))
    return DFA(g,0,list(accepting),[[reject if w==-1 else w for w in r] for r in rows])


def selftest():
    rng=Random(446468)
    n=0
    for g,cut in [(2,4),(3,3),(4,3),(5,2)]:
        for _ in range(100):
            k=rng.randrange(1,10)
            a=DFA(g,rng.randrange(k),[i for i in range(k) if rng.randrange(2)],
                  [[rng.randrange(k) for _ in range(g*g)] for _ in range(k)])
            check=brute(a,cut)
            for name,ans in [("hit",diagonal(a)),("A",escape(a,"A")),("B",escape(a,"B"))]:
                digits=ans[0] if ans is not None and ans[0]<=cut else None
                if digits!=check.get(name):raise AssertionError((g,check,name,ans))
            witness(a)
            n+=1
    print("random complete automata versus direct short-input search",n)
    for line,start in [(446,(1,9)),(468,(4,2))]:
        x,y=start
        seq=[]
        for _ in range(18):
            seq.append((x,y))
            x,y=(x-y,3*y) if x>y else (3*x+1,y-x)
        a=trie(3,seq)
        w=witness(a)
        if tuple(w["start"])!=seq[-1] or w["image"]!=(x,y):raise AssertionError(w)
        print("finite-prefix trie",line,"states",len(a.transition),"first missing update",w)
    print("OK")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("file",nargs="?",type=Path)
    ap.add_argument("--selftest",action="store_true")
    args=ap.parse_args()
    if args.selftest:selftest()
    if args.file:print(json.dumps(witness(DFA(**json.loads(args.file.read_text()))),indent=2))
    if not args.selftest and not args.file:ap.error("supply a JSON automaton or --selftest")
