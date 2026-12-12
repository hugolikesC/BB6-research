"""Exact short integer checks for the score theorem in magnitude.md."""
from pathlib import Path
import json,re,csv
from math import isqrt
if not __debug__: raise RuntimeError("Assertions required")
base=Path(__file__).resolve().parent
a=base.parent/'orbit295'
j=json.loads((a/'audit.json').read_text())
g=(a/'Geo295.lean').read_text()
P,M,C,q=[int(re.search(r'def '+s+r' : (?:Nat|Int) := (\d+)',g)[1]) for s in ['P','M','C','q']]
I,N,e=[j[k] for k in ['output','level','relative_exponent']]
assert 10**250<I<N<10**251 and 2**800<e<2**850 and e<N
assert P==2**2240
w=(N-1)*M-C-e*P
assert 926*P<1000*w<927*P
assert 1891**1000 < 2**925*1000**1000
assert 2**928*1000**1000 < 1910**1000
assert 1515*2**4603<1000*q<1516*2**4603
# (1.890 - 1.001) * 1.515 * 1.5 > 2.01
assert 3*889*1515>2*2010*1000
assert 3*(1911-999)*1516<2*2080*1000
assert 1000*(100*N+50000)<2**900
print('Output I',I)
print('Reader level N',N)
print('Score bit length has exactly',e+4605,'binary digits.')
# Independently test the telescoping score on all terminal samples.
b=[0,1]
t=[3,7]
while len(t)<=6:
    b.append(b[-1]+b[-2]+2)
    t.append(t[-2]+b[-1]+4)
hits=0
for row in csv.DictReader((base/'samples.csv').open()):
    if row['branch']=='halt':
        n=int(row['n'])
        q1=int(row['oldest'])+4
        assert int(row['main_score'])==16*q1-4*b[n]+4+17+t[n]
        hits+=1
assert hits==8
print('All',hits,'constructed terminal tape scores agree.')
