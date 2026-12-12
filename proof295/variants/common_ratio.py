"""Apply the ending-block bound to lines 125 and 295.

The reader endpoints and bounds use the separate family proof.
This small check only consumes its two published JSON reports.
"""
from pathlib import Path
import json
from phase135.second import K,expansion

def fibonacci(n,m):
    a,b=0,1
    for _ in range(n):
        a,b=b,(a+b)%m
    return a,b

def verify(line):
    here=Path(__file__).resolve().parent
    r=json.loads((here.parents[1]/'review'/'family'/f'{line}.json').read_text())
    assert r['line']==line and r['delay']==1
    assert r['terminal']=={125:18614,295:1199}[line]
    assert r['tests'][-1][0:2]==[r['terminal'],1]
    n=r['reader']
    width=r['anchor_bits']
    bound=r['cut_bit_bound']
    e=r['exponent']
    m=e+width+40
    # Q>=2^(e+width-1). Avoid evaluating this power.
    assert e>=2**100 and 1000*m<e*e
    assert 1000*(100*n+50000)<1<<(bound+32)
    assert bound+32<e and width>=2*bound+300
    lo=r['fib_log_floor']//1000
    assert lo*1000+2<r['fib_log_floor']<(lo+1)*1000-2
    assert 1376**1000<1000**1000<<lo
    assert 1000**1000<<(lo+1)<1910**1000
    # phi^2 < 2.62 and 1.375/2.62 > .524.
    assert 162**2>162*100+10000 and 1375*100>524*262
    assert 524-501>20
    # Both 2 and 7 divide 14. Fibonacci modulo 14 has period dividing 48.
    assert fibonacci(48,14)==(0,1)
    u,v=fibonacci(n%48+2,14)
    a,b=u-2,v-2
    seed=r['seed']
    assert len(seed)=={125:3,295:4}[line]
    parity=(len(seed)+n+a+b)%2
    assert parity==1
    assert n%48=={125:31,295:40}[line]
    assert K(a,b)%784==94
    x=expansion(a,b)
    assert x['numerator_over_392']==298 and x['initial_bits']=='11'
    assert x['repeating_bits']=='000010100111001011110'
    print(line,'n mod 48',n%48,'J mod 784',K(a,b)%784,
          'score parity',parity,'6T/N prefix',x['initial_bits'],x['repeating_bits'])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep Python assertions enabled')
    for line in (125,295):verify(line)
