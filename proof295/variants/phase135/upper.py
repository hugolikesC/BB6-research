"""Interval endpoints and a raw-path inventory for UPPER.md.

The phase is taken from the supplied C evaluation transcript. Run the
calculation in ANALYSIS.md to generate this transcript independently.
The source inventory is an aid for the path count, not a Lean parser.
"""
from pathlib import Path
from math import isqrt
from fractions import Fraction
import re
import sys

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]
sys.path.insert(0,str(BASE))
from inspect_sources import declarations
from phase_report import parse
from tail import checkphase, verify, TOL, P

FILES='''Atoms295 Hub295 Streams295 Bounce295 Last295 Front295 Rows295
         variants/Extras135 variants/Exceptional135'''.split()
ROOTS='''up_raw hit_raw small_raw pair_raw mid_raw large_raw gate_raw
         mergeB mergeZM haltZ restore2Z shiftLow shiftHigh haltShift'''.split()
PRIMITIVES=set('''sARB_sweep_encBlocks sEL1_r1_4_sweep_revL_step climbTk_pass
    eatStream_nonempty sARA_sweep_Q sEL1_00_drain_to_hub hub_drain_list
    sEL1_10_flush_revL hub_eat_stream_to_arb hub_eat_stream_to_hub'''.split())

def inventory():
    public={}
    table={}
    for f in FILES:
        local={}
        for name,t in declarations(BASE/(f+'.lean')):
            t=t.split('\n#print')[0]
            if 'theorem ' not in t.split('\n')[0]:continue
            header=t.split(':= by')[0]
            if not re.search(r'\b(BR|Back|Stops|ReachesIn)\b',header):continue
            private=t.startswith('private ')
            key=f+'.'+name if private else name
            body=t.split(name,1)[1]
            refs=[x for x in re.findall(r"[\w']+",body)
                  if x in public or x in local or x==name]
            links=[local.get(x,public.get(x,'self')) for x in refs]
            leaf=(f in FILES[:2] or name in PRIMITIVES or
                  ('ReachesIn tm ' in header and f=='variants/Extras135') or
                  name=='final_two')
            if private:local[name]=key
            else:public[name]=key
            table[key]=f,leaf,body,links
    depths={}
    def depth(n):
        if n in depths:return depths[n]
        f,leaf,t,links=table[n]
        if leaf:d=0
        else:
            assert links and 'self' not in links,n
            d=max(map(depth,links))+1
        depths[n]=d
        return d
    levels=[depth(n) for n in ROOTS]
    wrappers=[n for n in depths if depths[n]]
    joins=sum(len(re.findall(r'\btrans\b',table[n][2])) for n in wrappers)
    helpers=sum(len(re.findall(r'\b(?:four|stopAt)\b',table[n][2])) for n in wrappers)
    chars=sum(len(table[n][2]) for n in wrappers)
    assert set(depths)>=PRIMITIVES and joins+helpers<1024 and chars<2**18
    print('Primitive paths',len(depths)-len(wrappers),'wrappers',len(wrappers))
    print('Maximum dependency depth',max(levels),'characters',chars)
    print('Concatenation sites',joins,'extra path argument sites',helpers)
    return len(depths),len(wrappers),max(levels),chars,joins,helpers

def phi_pow(y):
    """Enclose phi^(y/2^112) using integer roots at scale 2^256."""
    n=112
    s=2**256
    assert 0<y<2**n
    lo=(s+isqrt(5*s*s))//2
    hi=lo+1
    a=b=s
    for i in reversed(range(n)):
        lo=isqrt(lo*s)
        hi=isqrt(hi*s)+1
        if (y>>i)&1:
            a=a*lo//s
            b=b*hi//s+1
    return Fraction(a,s),Fraction(b,s)

def enclosure(log):
    p,b=verify(False)
    assert p.e0==4599 and (sum(p.prefix)+49).bit_length()<5000
    h=int(parse(log)['phase128'],0)
    stop,t,m=checkphase(b,h,False)
    assert stop and t==1
    proxy=m+b.gate[7]
    assert b.C+2*b.L+t*P+proxy+h*(P//(2**128))==6637*P
    assert 888149*P<10**6*(proxy-TOL)<10**6*(proxy+TOL)<888150*P
    lo=phi_pow((proxy-TOL)*2**112//P)[0]
    hi=phi_pow((proxy+TOL)*2**112//P+1)[1]
    assert 1533<1000*lo<1000*hi<1534
    # 3A/2^E with an allowance much larger than 2^-3900 for
    # the pair count error and the complete clock and score bounds.
    factor=Fraction(3*p.anchor,2**4598)
    left=factor*(lo-1)-Fraction(1,2**3000)
    right=factor*(hi-1)+Fraction(1,2**3000)
    ans=[]
    for label,multiple in [('score',1),('time',2)]:
        scale=10**24
        a=int(multiple*left*scale)
        z=int(multiple*right*scale)+1
        assert z-a==1
        print(label, 'coefficient',a,z,'in units of 10^-24')
        ans.append((a,z))
    return ans

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep Python assertions enabled')
    log=Path(sys.argv[1] if len(sys.argv)>1 else HERE/'evaluation.log')
    assert inventory()==(129,88,7,201307,497,5)
    assert enclosure(log.read_text())==[
        (166042571003845641347598633,166042571003845641347598634),
        (332085142007691282695197266,332085142007691282695197267)]
    print('PASS line 135 upper-bound arithmetic and inventory')
