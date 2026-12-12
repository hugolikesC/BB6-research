"""Second-order time estimate for a long final pair block.

Only the small verification in test() needs the separate arithmetic clock.
See ../LAST_BLOCK.md for the analytic argument and the domain of this result.
"""
from pathlib import Path
import sys

def K(a,b):
    return 56000*a+204400*b+135838

def correction(a,b,z):
    return 50*z+(K(a,b)+391)//392

def expansion(a,b):
    # Read the residue modulo 392 from Fibonacci data mod 7 only.
    r=392-K(a,b)%392
    head,t=divmod(4*r,392)
    cycle,z=divmod(t<<21,392)
    assert z==t and r%8==2 and r%7==4
    for j in range(1,21):
        assert (t<<j)%392!=t
    return {'numerator_over_392':r,'initial_bits':f'{head:02b}',
            'repeating_bits':f'{cycle:021b}'}

def verify_tail(F,k,base,v):
    from clock295 import Summary,pairs,row
    # F is the terminal level.  Start k pairs back at F.n-1.
    initial=Summary.fifo([v,base+2,5,12,42,base])
    level=F.down()
    x=level.b+2-2*k
    assert x>=2 and v>=2*F.z
    final,y,dt=pairs(level,initial,x,k)
    G,s,x_end,up=row(level,final,y)
    assert G==F and x_end==1
    state,_,_,gate=row(G,s,x_end,v)
    assert state is None
    # An artificial starting clock tests stability under a prefix error.
    initial_time=50*initial.q**2//3 + initial.q*F.b**3
    time=initial_time+dt+up+gate
    X=s.q
    a,b=F.a,F.b
    z=s.length-3*b+a+F.n+(F.n%2)+21
    score=16*X+z
    diff=147*time-156800*X*X+K(a,b)*X
    assert abs(diff)*2**k<X
    assert (25*score-correction(a,b,z))==6*time//score
    ratio=2352*time-score*(9800*score-19600*z-K(a,b))
    assert abs(ratio)*2**k<score
    assert 6*time<25*score**2
    return X.bit_length()

def parity():
    # Raw invariant in the original line 135 orientation.
    table='1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC1LZ'
    colour=dict(zip('ABCDEFZ',[1,1,0,0,1,0,1]))
    for q,pair in zip('ABCDEF',table.split('_')):
        for r in (0,1):
            w,_,t=pair[3*r:3*r+3]
            assert (int(w)!=r) != (colour[q]!=colour[t])
    assert colour['A']==colour['Z']

def raw_clock(executable):
    from subprocess import check_output
    from clock295 import Level,Summary,row
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from prepare import encoded
    t=60454
    q=[3,6,12,28]
    f=Level()
    a=Summary.fifo(q)
    x=5
    fixture=check_output([str(Path(executable).resolve())],text=True)
    data=[list(map(int,z.split())) for z in fixture.splitlines()]
    assert len(data)==4
    for j,r in enumerate(data):
        assert r[:3]==[j,t,encoded(f.n,q,x).count('1')]
        if j==3:break
        g,b,y,c=row(f,a,x)
        if x>f.b+1:
            q.append(sum(q)+x-1)
        else:
            assert 2<=x<=f.b
            q.append(3*sum(q)+f.b+x-3)
            q.append(sum(q)+x+f.a+2)
        assert b==Summary.fifo(q)
        t+=c
        f,a,x=g,b,y
    assert (f.n,x,t,a)==(3,1,46444647,Summary(1660,8,1423))
    print('PASS literal clock and tape checks through',t,'steps')

def test():
    sys.path.insert(0,str(Path(__file__).resolve().parents[3]/'teams'/'G'))
    from clock295 import Level,Summary
    assert Summary.fifo([3,6,12,28])==Summary(49,4,33)
    f=Level()
    count=maximum=0
    for _ in range(1,55):
        f=f.up()
        if f.n<17:continue
        for k in (129,251,1024):
            for base in (347,1<<72,1<<333):
                maximum=max(maximum,verify_tail(f,k,base,2*f.z))
                count+=1
    assert (K(1,1)%8,K(1,1)%7)==(6,3)
    print('PASS',count,'artificial terminal blocks, maximum live sum width',maximum)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep Python assertions enabled')
    if len(sys.argv)>2:sys.exit('usage: second.py [RAW_CLOCK_EXECUTABLE]')
    parity()
    test()
    if len(sys.argv)==2:raw_clock(sys.argv[1])
