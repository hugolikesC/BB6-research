"""Falsification and differential tests for the symbolic round.
Compare literal transitions with the first complete round; compare symbolic
transforms with expanded words on every buffer shape in the other rounds.
"""
from overflow import *
from itertools import product
import subprocess,random
def small(t):
    if t.small is not None:return t.small
    a=small(t.args[0])
    if t.op=='pow2':assert a<10000;return 2**a
    b=small(t.args[1])
    x={'+':a+b,'-':a-b,'*':a*b}[t.op]
    assert x>=t.low and x&MASK==t.mod
    return x

def word(parts):
    return ''.join('10'*small(n)+w for n,w in parts)

def literal(parts,t):
    # Independent C++ interpretation, absolute cells and independent parsing.
    w=word(parts)
    line=subprocess.check_output(['./literal','30000','tape'],input=f'{S} A {t}\n',text=True)
    s,elapsed,q,ones,p,lo,hi,tape=line.split()
    assert s==S and int(elapsed)==t and q=='E'
    a,b=tape.split('|')
    assert (a.rstrip('0'),q,b.rstrip('0'))==book(L(w,rc(2)))
    assert int(ones)==tape.count('1')
    print('raw prefix',t,'head',p,'span',lo,hi,'ones',ones)

def expand_fill(s):
    n=cost=0
    for d in reversed(list(tokens(s))):
        if d=='0':cost+=22*n
        else:
            cost+=74*n+40*int(d=='10')
            n=2*n+int(d=='10')
    return n,cost

def expanded(part):
    # Preserve n as a plain count if the repeated word would be too big.
    n,c=expand_fill(word(part))
    y,o=overflow(sat(word(part)),'00')
    assert y[0]=='0'
    front,tm=step(part)
    assert small(front[0][0])==n and word([(num(0),front[0][1])]+front[1:])=='11'+y[1:]
    assert small(tm)==c+n*70+22*n*(n+1)+48+o+7*(2+2*n)+13+34*n+110

def trials():
    # Directly count the costs of individual increments and overflow on
    # every short parseable left word, including words starting in zeros.
    count=0
    for length in range(8):
        for group in product(('0','10','11'),repeat=length):
            u=''.join(group)
            s=book(L(u,rc(2)))
            want,cost=expand_fill(u)
            cur=u;d=0;n=0
            while '10' in tokens(cur):
                cur,dt=inc(cur);d+=dt;n+=1
            assert (cur,n,d)==(sat(u),want,cost)
            assert tuple(map(small,fill([(num(0),u)])))==(n,d)
            try:y,t=overflow(cur,'00')
            except ValueError:continue
            if n<30 and u.startswith('1'):
                nxt,dt=step([(num(0),u)])
                assert clean(run(s,small(dt),'LR'),'LR')==book(L(word(nxt),rc(2)))
                count+=1
    return count

if __name__=='__main__':
    micro()
    parts=[(num(0),X)]
    literal(parts,5406)
    parts,dt=step(parts)
    literal(parts,5406+small(dt))
    g=random.Random(798)
    for i in range(8):
        for a in [2,3,4,5,None]:
            expanded([(num(a or g.randint(2,22)),w) for _,w in parts])
        parts,_=step(parts)
    print('all 40 finite substitutions checked')
    print('short raw round tests',trials())
