"""Absolute-coordinate checks of the formulas in RETURNS.md."""
from inspect_starts import simulate
LEFT='1RB1RA_1RC1LB_1LD0RF_1RA0LE_1RZ1LD_1RA1RF'
RIGHT='1RB1RA_1RC1RZ_1LD0RE_1LF1LC_0LD1RC_1RA0LE'
def checkpoints(s,limit=20):
    if s==LEFT:
        t=141
        for n in range(3,limit+3):
            yield t,'F','1'*n+'0'+'1'*(4*n-1)
            t+=5*n*n+21*n+18
    else:
        assert s==RIGHT
        t=188;p=0;q=3
        for _ in range(limit):
            yield t,'E','1'*(4*p+1)+'01'*(2*q+1)+'0'
            g=2*q+p;j=p+1
            t+=(4*q+4)+sum(8*(2*q+i)+18 for i in range(p))+(2*g+4*j*j+10*j+19)
            p,q=q,p+1
def check(s,n=32):
    schedule=list(checkpoints(s,n));count=0
    for t,q,p,a in simulate(s,stop=schedule[-1][0]):
        t0,u,w=schedule[count]
        if t!=t0:continue
        assert q==u and a=={i for i,b in enumerate(w,p-len(w)) if b=='1'},(s,t,count)
        count+=1
    assert count==n
    return s,n,t
if __name__=='__main__':
    assert __debug__
    print(*check(LEFT));print(*check(RIGHT))
