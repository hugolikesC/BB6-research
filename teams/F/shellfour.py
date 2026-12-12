"""Fourth shell, after either ./audit 4 or the original tree program.
Only nonhalting proofs transfer to an arbitrary extension. For finite runs
we check the actual table, or require full isomorphism, including the gate.
"""
from residual import *
import rays,overflow,returncheck
M8696='1RB1RA_1LC0RD_1RA0LB_1LB0RE_1RF1RB_1RB1RZ'
A8696='1RC1RA_1RC1RZ_1LD0RF_1RA0LC_1RB1RC_1LC0RE'
A102='1RB1RZ_1RE1RB_1LD0RF_1RA0LE_0LD1RC_1RA0RB'
LATE={
    '1RE0LA_1RC1RZ_1LD0RF_1RA1LD_1RB1RC_1RA0RE':(211566,544),
    '0LC1RB_1RC1RZ_1LD0RF_1RA0LE_0RA1RC_1RC0RE':(123005,217),
    A8696:(20454715,6912)
}

def finite(s,q,n):
    m=read(s)
    # Absolute integer cell coordinates; stop at the first halt.
    p=0;tape=set()
    for k in range(1,n+1):
        w,d,q=m[q,int(p in tape)]
        if w:tape.add(p)
        else:tape.discard(p)
        p+=1 if d=='R' else -1
        if q=='Z':return k,len(tape)
    raise AssertionError((s,n))

def same(p,s,q):
    # All six states are matched and all other slots are immediate halts.
    names=embeds(p,s,q)
    assert len(names)==6 and p.count('1RZ')==s.count('1RZ')
    assert '???' not in s

def special(s,q):
    assert q=='A'
    if s==overflow.S:
        t,b=overflow.result()
        assert (t.mod,b.mod)==(55600528,4711)
        return 'overflow',0,0  # counted separately, dominates finite integer maxima
    if s==A102:
        same(rays.S,s,q)
        status,t,b,*_=rays.search()
        assert (status,t,b)==('halt',28733857691,235447)
        return 'halt',t,b
    if s in LATE:
        if s==A8696:same(M8696,s,q)
        t,b=LATE[s]
        assert finite(s,q,t)==(t,b)
        return 'halt',t,b

def known(certificates):
    rules=load_proofs(certificates)
    for s in (returncheck.LEFT,returncheck.RIGHT):rules[s,'A']=('returns',None)
    return rules

def review(source,certs,permit=False):
    # Require a matching transcript from the coverage pass.
    transcript = Path(source).with_suffix('.log').read_text().splitlines()
    r=transcript[0].split()
    assert r[::2]==['total','nodes','halts','infinite','pending']
    total,nodes,early,infinite,pending=map(int,r[1::2])
    assert total==math.comb(12,4)*24**4==early+infinite+pending
    assert nodes==8325994 and early==31157707 and pending==214347
    assert transcript[1].split()[:2]==['longest','4013']
    assert transcript[2].split()[:2]==['most','90']
    k,h,n=check_rows(source,known(certs),special=special,allow_open=permit)
    if not permit:
        assert 'open' not in k and k['overflow']==1
        assert sum(k.values())==pending
        assert max(h)==28733857691 and max(n)==235447
        print('ordinary late halts',sum(h.values()),'including overflow',sum(h.values())+1)
        stops=early+sum(h.values())+1
        print('total halting',stops,'nonhalting',total-stops)

if __name__=='__main__':
    args=sys.argv[1:]
    review(args[0] if args else 'review4.pending',args[1:] if len(args)>1 else ['four.cert'])
