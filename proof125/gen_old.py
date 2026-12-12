"""Arithmetical witnesses for the old values consumed by the compressed writer."""
from pathlib import Path
from warm.emit import State
import sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(60000)
root=Path(__file__).resolve().parent
def save(path,buf):
    path=root/'old'/(path+'.lean')
    if not path.exists() or path.read_text()!=buf:path.write_text(buf)
def nat(i):return hex(i) if i>=10**8 else str(i)
def ls(seq):return '['+','.join(map(nat,seq))+']'
def join(seq,op):
    if len(seq)==1:return seq[0]
    k=len(seq)//2
    return '('+join(seq[:k],op)+op+join(seq[k:],op)+')'
b=[0,1]
while len(b)<32:b.append(sum(b[-2:])+2)
front=[4,12,26,49];s=State()
for i in range(3):front.extend(s.tick(front,b))
assert s.q==12127 and front[-1]==6068
pre='''namespace Check125.WarmTrace
open Bell295 Bell295.Writer Bell295.WarmReader
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 16384
local infixr:61 " ⋄ " => Trace.trans
local infixr:61 " ○ " => Tail.trans
'''
def point():return f'⟨{s.n},{s.x},{nat(s.q)},{ls(front)}⟩'
def group(start,end,step,name,full):
    items=[]
    for k in range(start,end,step):
        t=point()
        vs=[]
        g=min(end,k+step)
        for _ in range(k,g):vs.extend(s.tick(front,b))
        u=point()
        items.append((t,u,g-k,vs if full else []))
    parts=[];lsize=4
    for j in range(0,len(items),lsize):
        pos=items[j:j+lsize]; z=len(pos)
        mod=name+f'{j//lsize:02d}'
        stmt='import old.Trace\n\n'+pre+f'namespace {mod}\n'
        stmt+=f'def p0 : Front := {pos[0][0]}\n'
        for i,(t,u,k,seq) in enumerate(pos,1):
            stmt+=f'def p{i} : Front := {u}\n'
            if full:
                stmt+=f'def seq{i} : List Nat := {ls(seq)}\n'
                stmt+=f'theorem e{i} : Trace p{i-1} p{i} {k} seq{i} := trace {k} (by decide +kernel)\n'
            else:
                stmt+=f'theorem e{i} : Tail p{i-1} p{i} {k} := only_front {k} (by decide +kernel)\n'
        n=sum(t[2] for t in pos)
        if full:stmt+='def vs : List Nat := '+join([f'seq{i+1}' for i in range(z)],' ++ ')+'\n'
        stmt+='theorem ok : '+(f'Trace p0 p{z} {n} vs' if full else f'Tail p0 p{z} {n}')+' := '+join([f'e{i+1}' for i in range(z)],' ⋄ ' if full else ' ○ ')+'\n'
        stmt+=f'end {mod}\nend Check125.WarmTrace\n'
        save(mod,stmt)
        parts.append((mod,z))
    return parts
one=group(3,4320,96,'Fresh',True)
assert s.count==8620
two=group(4320,10252,96,'Later',False)
assert s.count==20480 and front==[6068]
imports=''.join(f'import old.{name}\n' for name,_ in one+two)
parts=join([name+'.vs' for name,_ in one],' ++\n  ')
early=join([name+'.ok' for name,_ in one],' ⋄\n  ')
late=join([name+'.ok' for name,_ in two],' ○\n  ')
middle=one[-1][0]+'.p'+str(one[-1][1])
last=two[-1][0]+'.p'+str(two[-1][1])
save('Full',imports+'\n'+pre.replace('maxRecDepth 16384','maxRecDepth 200000')+f'''
def numbers : List Nat := {parts}

theorem produced : Trace initialFront {middle} 4317 numbers :=
  {early}

theorem remaining : Tail {middle} {last} 5932 :=
  {late}

theorem front_ok : ∃ tail, anchor.cfg.Q = 6068 :: (numbers ++ tail) :=
  old_front produced remaining rfl

#print axioms front_ok
end Check125.WarmTrace
''')
print(len(one),len(two))
