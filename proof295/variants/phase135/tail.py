"""Check the finite final window from an enclosed phase.

Input h is the floor, possibly with error at most two units, of
 (E - 4599)*log_phi(2)*2^128 modulo 6*2^128.
A negative result at this particular item leaves the global question open.
"""
from formula import LEVEL
from prefix import verify,delay,hbit,P

WINDOW=320
TOL=P>>100
UNIT=2**128
# Each entry is (multiplier, reader bit AFTER its read). A final
# odd up emission precedes the two even preparatory emissions.
STEPS=[(3,1),(1,1)]*WINDOW+[(1,0)]*3

def dist(x):
    u=x%P
    return min(u,P-u)

def highperiod(b):
    assert 7132*P-b.C>2*P
    for d in (1,3,7):
        for k,cut in enumerate(b.cut[d],1):
            assert 100*(cut+k*P-d.bit_length()*b.L)>2*P
    assert 4320*P<3000*b.L<4322*P
    # Parity is fixed across an even pair. For k=1 the map on
    # z = n+3p mod 6 is z -> z+1+delay(z+1,0).
    for r in range(6):
        z=r
        for _ in range(2):z+=1+delay(z+1,0)
        for _ in range(2):z+=1+delay(z+1,0)
        m=z
        for _ in range(6):z+=1+delay(z+1,0)
        assert z-m==12
    # Bounds over all rational ratios of adjacent unincremented values.
    # phi is bracketed by 1.618033 and 1.618034.
    p,q,u=1618033,10**6,1618034
    assert p*p<p*q+q*q and u*u>u*q+q*q
    assert p**9>64*q**9 and (1008**100)*q>u*(1000**100)
    assert (p-q)*1000>q*64*9
    for d,w in [(1,1),(1,3),(1,7),(3,1),(3,3),(7,1)]:
        s=(d+1)*w
        assert 7*s>=8*d
        # All ratios here have denominator d. No comparison after
        # a shifted or merged item can reach a second adjacent strip.
        for numerator in [s,s+d]:
            for k in range(1,18):
                for multiple in [1,2]:
                    assert (1000*numerator+d)*q**k < 1000*d*multiple*p**k or \
                        (1000*numerator-d)*q**k > 1000*d*multiple*u**k

def checkphase(b,h,verbose=True):
    assert isinstance(h,int) and 0<=h<6*UNIT
    highperiod(b)
    # At the checkpoint before the two preparatory ones the exact
    # p is 0. Just before the final up emission it is 1.
    target=(b.C+h*(P//UNIT))%(6*P)
    base=(target-(3*WINDOW+1)*b.L)%(6*P)
    # Exclude any transfer of one unit or merging across the cut.
    for shift,d in [(-6,3),(-4,1),(-3,3),(-1,1)]:
        D=b.cut[d][0]-P
        assert min(dist(base+shift*b.L+D),dist(base+shift*b.L+D-b.L))>TOL
    # All earlier groupings have ended now, and y <= 64. Its possible
    # exact integer levels differ from this representative by multiples
    # of 6. Consider every integer shift in the proved interval.
    active=[]
    for n in range(71):
        y=n*P-base
        if -TOL<=y<=64*P+TOL:active.append((n,y))
    assert 63<=len(active)<=65
    initial=len(active)
    mindist=P
    for d,p_after in STEPS:
        D=b.cut[d][0]-P
        # All possibilities have the same fractional part of y.
        v=active[0][1]
        mindist=min(mindist,dist(v-D),dist(v-D+b.L))
        assert mindist>TOL
        new=set()
        for n,y in active:
            assert (y-v)%P==0 and y>=-TOL
            # Excluding nontrivial cuts suffices. The final index in
            # the list has a strictly negative true comparison cut.
            k=next((k for k,cut in enumerate(b.cut[d][:-1],1) if y>cut),len(b.cut[d]))
            t=delay(n+k,p_after)
            move=k+t
            y1=y+move*P-d.bit_length()*b.L
            assert y1-t*P>10*TOL
            new.add((n+move,y1,t))
        active=sorted(set((n,y) for n,y,t in new))
    assert len(new)==1
    n,y,t=new.pop()
    assert (hbit(n)-t)%2==0 and y>=t*P
    margin=y-t*P-b.gate[7]
    assert abs(margin)>TOL
    stop=t>0 and margin<0
    if verbose:
        print('Representative count',initial,'window pairs',WINDOW)
        print('Working margin floor in millionths',10**6*margin//P,'t',t)
        print('Minimum cut separation times 10^12 floor',10**12*mindist//P)
        print('Conditional on the phase input, this gate is', 'forced' if stop else 'not forced')
    return stop,t,margin

def cells(b):
    # Determine the gate intervals of the exact piecewise-affine proxy,
    # with all shifts taken modulo six. Used for orientation only.
    rows=[((j-1)*P,j*P,j,0) for j in range(1,7)]
    e=0
    for d,p_after in STEPS:
        new=[]
        for a,c,n,_ in rows:
            for k,low in enumerate(b.cut[d],1):
                hi=b.cut[d][k-2] if k>1 else 100000*P
                x=max(a,n*P-e*b.L-hi)
                z=min(c,n*P-e*b.L-low)
                if x<z:
                    t=delay(n+k,p_after)
                    new.append((x,z,n+k+t,t))
        new.sort()
        rows=[]
        for a,c,n,t in new:
            if rows and rows[-1][1:]==(a,n,t):
                a=rows.pop()[0]
            rows.append((a,c,n,t))
        assert sum(c-a for a,c,n,t in rows)==6*P
        e+=d.bit_length()
    assert e==3*WINDOW+3
    hits=[]
    for a,c,n,t in rows:
        a=max(a,(n-t)*P-e*b.L-b.gate[7])
        if t and a<c:
            lo=(a-b.C+(3*WINDOW+1)*b.L)%(6*P)
            hi=lo+(c-a)
            hits.append((lo,min(6*P,hi)))
            if hi>6*P:hits.append((0,hi-6*P))
    out=[]
    for lo,hi in sorted(hits):
        if out and out[-1][1]==lo:lo=out.pop()[0]
        out.append((lo,hi))
    return out

if __name__=='__main__':
    import sys
    _,b=verify(False)
    highperiod(b)
    if len(sys.argv)==2:
        checkphase(b,int(sys.argv[1],0))
    else:
        intervals=cells(b)
        print('Target intervals for ((E - 4599)*log_phi 2) mod 6, rounded here to billionths')
        for a,c in intervals:
            print(10**9*a//P,10**9*c//P)
            assert checkphase(b,(a+c)*UNIT//(2*P),False)[0]
        print('Total length in millionths',10**6*sum(c-a for a,c in intervals)//P)
