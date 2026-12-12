"""Exact two-sided prefixes, lines 136, 472 and 481. L and R are nearest first.

In D or Z the first symbol of R is under the head. In B the head is on
the first symbol of L. In P the head is there too, the state is C and
one extra 0 stands between L and R. In U the right side is 01R instead.
"""
from pathlib import Path
from itertools import product
import csv

HERE=Path(__file__).resolve().parent
M="1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC"
STARTS={136:'A',472:'D',481:'C'}
RULES=[
  ('D','','1','P','','',1,-1),
  ('D','','01','D','11','',2,2),
  ('D','','0010','Z','1001','',4,4),
  ('D','','00110','D','10001','',5,5),
  ('D','','00111','B','11001','',6,4),
  ('D','','0001','B','101','1',4,2),
  ('D','','0000','B','111','0',6,2),
  ('B','1','','B','','1',1,-1),
  ('B','0','','P','','',1,-1),
  ('P','0','','D','1','0',1,1),
  ('P','11','','D','100','',4,2),
  ('P','10','','B','11','0',2,0),
]
def model(m):
    return {(q,str(b)):a[3*b:3*b+3].replace('---','1RZ')
            for q,a in zip('ABCDEF',m.split('_')) for b in (0,1)}

def verify_starts():
    mapping={136:'ABCDEF',472:'DEABCF',481:'CDEABF'}
    lines=(HERE/'../sources/515.txt').read_text().splitlines()
    assert lines[135]==M
    for i,q in STARTS.items():
        m=dict(zip('ABCDEFZ',mapping[i]+'Z'))
        assert len(set(m.values()))==7 and m['A']==q
        for (state,bit),(w,d,r) in model(lines[i-1]).items():
            assert model(M)[m[state],bit]==w+d+m[r]

def coords(q,l,r,p):
    b=0 if q in 'DZ' else 1
    i=p+b
    a={i-1-j:x for j,x in enumerate(l)}
    if q=='P':r='0'+r
    if q=='U':r='01'+r
    a.update({i+j:x for j,x in enumerate(r)})
    return 'C' if q in 'PU' else q,a

def verify(rule,blank=False):
    q,l,r,b,x,y,t,d=rule
    q,a=coords(q,l,r,0)
    end,z=coords(b,x,y,d)
    p=0;tab=model(M)
    for _ in range(t):
        assert q!='Z'
        w,h,q=tab[q,a.get(p,'0') if blank else a[p]]
        a[p]=w
        p+=1 if h=='R' else -1
    assert p==d and q==end,(q,p,end,d)
    if blank:
        assert {i for i,x in a.items() if x=='1'}=={i for i,x in z.items() if x=='1'}
    else:
        assert a==z,(a,z)

def primitive():
    verify_starts()
    for q in 'DBP':
        rs=[r for r in RULES if r[0]==q]
        # Ensure a unique branch on every infinite suffix.
        for x in product('01',repeat=max(len(r[1]) for r in rs)+max(len(r[2]) for r in rs)):
            s=''.join(x)
            assert sum(s.startswith(r[2] or r[1]) for r in rs)==1
    for r in RULES: verify(r)
    for q,t,d,n in [('A',10,0,1),('C',15,1,3),('D',13,1,2)]:
        # Head displacements verified independently on blank tape.
        verify((q,'','','D','111','1'*n,t,d),True)

def derived(h):
    for r in [
        ('U','11','','U','','10',10,-2),
        ('U','10'+'1'*h+'0','','U','','1'*(h+1)+'01',h+5,-h-3),
        ('U','0','','D','111','',3,3),
        ('D','','11','U','','',1,-1),
        ('D','11','10'*h+'1','D','1'*(2*h+1)+'00','',5+2*h,1+2*h),
        ('D','','001101','D','1111','10',14,4),
        ('D','','00111','D','1111','1',12,4),
        ('D','1'*h+'0','0000','U','','1'*(h+2)+'0',h+10,-h-2),
        ('D','11','10000','D','111','1110',19,1)]:
        verify(r)

if __name__=='__main__':
    primitive()
    for k in range(401):derived(k)
    print('PASS. Starts from list, all 12 disjoint exhaustive rules on arbitrary tails,')
    print('3 blank entrances and 9 derived formulas at each of 401 parameters.')
