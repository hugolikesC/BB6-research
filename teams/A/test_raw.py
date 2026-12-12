#!/usr/bin/env python3
"""Check the printed rule tables against literal byte tape traces, including costs."""
from itertools import product
from pathlib import Path
from collections import Counter
import re

if not __debug__:
    raise SystemExit("Run without -O")

IDS={33:'1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA',
     446:'1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD',
     468:'1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE'}
HERE = Path(__file__).resolve().parent

def verify_identifiers():
    # Use the named tables offline. A full copy of the holdout list is optional.
    source=(HERE/'Snapshot.lean').read_text(encoding='utf-8')
    displayed=re.findall(r'def id([0-9]+) : String := "([A-Z0-9_-]+)"',source)
    assert len(displayed)==3 and {int(k):v for k,v in displayed}==IDS
    snapshot=HERE.parents[1]/'sources/515.txt'
    if snapshot.is_file():
        rows=snapshot.read_text(encoding='ascii').splitlines()
        assert len(rows)==515 and all(rows[k-1]==v for k,v in IDS.items())
        print('Three printed IDs agree with the 515-row source and Lean.')
    else:
        print('Three printed IDs agree with Lean. Full source list absent.')

def parse(i):
    rules={}
    for state,row in zip('ABCDEF',IDS[i].replace('---','1RZ').split('_')):
        for b in (0,1):
            w,d,q=row[3*b:3*b+3]
            rules[state,b]=int(w),1 if d=='R' else -1,q
    return rules

tables={i:parse(i) for i in IDS}
counts=Counter()
steps=0

def test(i,start,end,cost,shift=None,score=None):
    global steps
    # Inputs and outputs use the left-to-right convention, head just after state.
    left,q,right=start
    h0=cost+1+len(left)
    tape=bytearray(cost+1)+bytearray(map(int,left+right))+bytearray(cost+1)
    h=h0
    table=tables[i]
    for t in range(cost):
        assert q!='Z',(i,start,'halt before endpoint',t)
        tape[h],d,q=table[q,tape[h]]
        h+=d
        assert 0<=h<len(tape)
    if end is None:
        assert q=='Z',(i,start,cost,q)
    else:
        l,exp,r=end
        assert q==exp and q!='Z'
        assert tape[:h].lstrip(b'\0')==bytearray(map(int,l.lstrip('0'))),(i,start,l)
        assert tape[h:].rstrip(b'\0')==bytearray(map(int,r.rstrip('0'))),(i,start,r)
    if shift is not None:
        assert h-h0==shift,(start,h-h0,shift)
    if score is not None:
        assert sum(tape)==score
    counts[i]+=1
    steps+=cost

def E(p,a,b,c):
    return '1'*(2*a+2+p),'E','11'*(b+1)+'0'+'11'*(c+1)

def K(k,m,f):
    return '11'*k+'0'+'11'*m+'0','D','1'*(f+1)

def P(a,b,c):
    return '1'*a+'0'+'1'*b,'E','0'+'1'*c

def main():
    verify_identifiers()
    blank='','A',''
    test(446,blank,E(0,4,0,1),127)
    test(468,blank,K(3,1,2),76)
    test(33,blank,P(0,4,0),11,1,4)
    ns=(*range(8),13,31)
    for p,a in product((0,1),ns):
        test(446,E(p,a,0,0),None,7)
        test(446,E(p,a,0,1),E(0,1,0,a+3) if p else E(1,2,2,a+1),
             52+10*a if p else 115+22*a)
        for b in ns:
            test(446,E(p,a,0,b+2),E(p,1+p,a+3,b),61+6*p+10*a+12*b)
            test(446,E(p,a,b+1,0),E(1-p,a+1+p,0,b),15+12*b)
            for c in ns:
                test(446,E(p,a,b+1,c+1),E(p,a+3,b,c),30+12*b+12*c)
    for j in ns:
        test(468,K(0,1,j),None,6)
        test(468,K(0,2,2*j+4),K(j+4,1,2),49+10*j)
        test(468,K(0,2,2*j+5),K(j+3,3,5),134+22*j)
        for v in ns:
            test(468,K(0,v+3,2*j+4),K(v+1,j+4,5),64+10*j+12*v)
            test(468,K(0,v+3,2*j+5),K(v+1,j+5,2),68+10*j+12*v)
            test(468,K(j+1,1,v),K(0,j+1,v+3),3)
            for f in ns:
                test(468,K(j+1,v+2,f),K(j,v+1,f+6),18+12*j+12*v)
    for k in (*range(36),64,100):
        test(33,P(0,2*k+3,0),None,3*k*k+15*k+12,-2*k-4,3*k+6)
        for a in ns:
            test(33,P(a,2*k+2,0),P(a+2,3*k+5,0),3*k*k+18*k+2*a+26,k+2)
            test(33,P(a+1,2*k+3,0),P(a,3*k+6,0),3*k*k+18*k+20,k+2)
    print('Complete raw endpoints by snapshot line:',dict(sorted(counts.items())))
    print('Steps including final Z moves:',steps)

if __name__=='__main__':
    main()
