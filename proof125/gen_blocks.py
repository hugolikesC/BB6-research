"""Generate small kernel goals for simultaneous producer and reader replay.

A leaf receives only actually accessed old items and may finish with one live item.
Every guessed number is checked. No hash or native computation enters Lean.
"""
from data import *
from types import SimpleNamespace as Box
from pathlib import Path
import json,re
sys.path.insert(0,str(root/'review/family'))
from replay import Reader
out=home/'blocks'
src=(root/'review/orbit125/Geo295.lean').read_text()
P,M,A,D3,D7,C,Q=[int(re.search(r'def '+s+r' : (?:Int|Nat) := (\d+)',src)[1]) for s in ('P','M','A','D3','D7','C','q')]
f=Box(M=M,A=A,S=P,C=C,cap=5*M,hit=D7-P-M,cut=(None,(M,),(D3+M,D3-M),(D7+M,D7-M,D7-M-P,D7-2*M-A)))
s=Reader(Box(n=48586,t=1,parity=1),0,f)
assert s.r==1
groups=[]
points=[]
CHUNK=48
GROUP=3
def save(p,ss):
    path=out/(p+'.lean')
    if not path.exists() or path.read_text()!=ss:path.write_text(ss)
def nat(i):return hex(i) if i>=10**8 else str(i)
def ls(a):return '['+','.join(map(nat,a))+']'
def point(state):
    n,a,b,x,p,front=state
    r='.reached' if s.hit else f'.more ⟨{s.r},{nat(s.y)},{s.t}⟩'
    return f'⟨⟨{n},{nat(a)},{nat(b)},{nat(x)},{p},{ls(front)}⟩,{r},{nat(count)}⟩'
def join(lst,op):
    if len(lst)==1:return lst[0]
    k=len(lst)//2
    return '('+join(lst[:k],op)+op+join(lst[k:],op)+')'
pre='''namespace Check295.Pieces
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 32768
set_option exponentiation.threshold 16384
set_option maxHeartbeats 24000000
local infixr:61 " ⋄ " => Piece.trans
'''
def emit(start):
    name=f'Block{len(groups):03d}'
    buf='import blocks.Piece\n\n'+pre+'\nnamespace '+name+'\n'
    N=len(points)-start-1
    for i,(t,k,old,_) in enumerate(points[start:]):
        buf+=f'def p{i} : Point := {t}\n'
        if i>0:
            buf+=f'def q{i} : List Nat := {ls(old)}\n'
            buf+=f'theorem part{i} : Piece p{i-1} p{i} q{i} := checked {k} (by decide +kernel)\n\n'
    buf+=f'def input : List Nat := '+join([f'q{i+1}' for i in range(N)], ' ++ ')+'\n'
    buf+=f'theorem ok : Piece p0 p{N} input := '+join([f'part{i+1}' for i in range(N)],' ⋄ ')+'\n'
    buf+=f'end {name}\nend Check295.Pieces\n'
    save(name,buf)
    groups.append((name,N))
    if len(groups)%25==1:print(name,k,flush=True)
lastUsed=lastK=count=0
def feed(k,state,batches,old,used,boundary):
    global lastUsed,lastK,count
    for b,u in batches:
        if b>0:
            s.single(b,u,state[0]);count+=1
        else:
            s.run(u,-b);count-=2*b
    if not k:
        points.append((point(state),0,[],0))
    if (boundary and k-lastK>=CHUNK) or s.hit:
        s.eq()
        points.append((point(state),k-lastK,old[lastUsed:used],used))
        lastUsed=used
        lastK=k
        if (len(points)-1)%GROUP==0 or s.hit:emit(len(groups)*GROUP)
anchor,k,batches,branches,pairsMin=data(feed)
assert anchor[-1]==Q
assert lastUsed==8615 and lastK==k
assert sum(len(pt[2]) for pt in points)==lastUsed
a=json.loads((root/'review/family/125.json').read_text())
assert s.hit[1:]==(a['output']-20481,a['reader'],1,a['exponent'])
assert count==s.hit[1]+2
overall=''.join(f'import blocks.{n}\n' for n,_ in groups)+'\n'+pre+'''
def input : List Nat :=
  '''+join([n+'.input' for n,_ in groups], ' ++\n  ')+'''
abbrev first := Block000.p0
abbrev last := '''+groups[-1][0]+'.p'+str(groups[-1][1])+'''
theorem complete : Piece first last input :=
  '''+join([n+'.ok' for n,_ in groups], ' ⋄\n  ')+'''
#print axioms complete
end Check295.Pieces
'''
save('Complete',overall)
print('Generated',len(groups),'modules,',len(points)-1,'replay checks,',lastUsed,'old entries,',lastK,'rows and',len(batches),'batches')
