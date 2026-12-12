"""Executable versions of the local timed theorems. Python integers throughout.
Return (next parameters or None, exact elapsed transitions, head displacement).
Tuples match the logs, so X32(m,k,b) is stored in the order (m,b,k).
"""
IDS = {
 447: "1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE",
 32:  "1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---"
}
START = {447: ((1,0,0),7,-1),32: ((0,2,0),2,0)}

def tick447(a,b,unused=0):
    assert a>0 and a%2 and b>=0 and unused==0
    k=a//2
    if b==0:
        return (3,a+1,0), a+13, 1-a
    if b<a:
        t,e=divmod(b-1,2)
        y=k-1-t
        pre=2*k+5+4*(y+1)*t+2*t*t+12*t
        cost=pre+(2*y+9)+(2+2*e)+(2*y+2*e+4*(2*t+2)+8)
        return (4*t+7,2*y+2*e,0), cost, 4*t+5-a
    base=2*k*k+14*k+9
    d=b-a
    if d==0:
        return (4*k+1,0,0), base, a-2
    if d==1:
        return (4*k+7,0,0), base+8*k+23, a+3
    if d==2:
        return None, base+8, a+4
    if d==3:
        return (4*k+5,0,0), base+10, a+2
    return (4*k+7,d-4,0), base+12, a+4

def single32(m,b,k):
    assert min(m,k,b)>=0
    if b==0:
        return (m+1,2*k+2,0),4*k+3,1-2*k
    if m>=3:
        return (m-3,b-1,k+2),6*k+9,1
    if m==1 and k==0:
        return (0,b+2,0),4,-2
    if m==2 and k==0:
        if b==1:
            return (0,0,1),8,2
        return None,8,2
    if m==2 and k==1:
        return (0,b,1),10,0
    x=2*k+2+(2 if m==1 else 0)
    base=4*k+(7,33,17)[m]
    if b==1:
        return (x+1,2,0),base,1
    return (x,b-2,1),base+1,2

def tick32(m,b,k):
    t=min(m//3,b)
    nxt,c,dx=single32(m-3*t,b-t,k+2*t)
    return nxt,c+6*t*(k+t)+3*t,dx+t

tick={32:tick32,447:tick447}

def tape(line,state):
    m,b,k=state
    if line==447:
        return '1'*m, 'A', '1'*(b+1)
    return '1'*m+'10'*k, 'C', '1'*b

def terminal(line,state):
    m,b,k=state
    if line==447:
        assert k==0 and b==m+2
        return '1'*(2*m+2)+'011','Z',''
    assert (m,k)==(2,0) and b>=2
    return '11','Z','1'*(b-2)

def orbit(line,n):
    state,steps,head=START[line]
    for j in range(n):
        ns,dt,dx=tick[line](*state)
        steps+=dt
        head+=dx
        if ns is None:
            return j, state, steps, head, True
        state=ns
    return n,state,steps,head,False

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('line',type=int,choices=IDS)
    p.add_argument('n',type=int)
    a=p.parse_args()
    n,state,steps,head,halted=orbit(a.line,a.n)
    print('GATE' if halted else 'AT',a.line,n,*state,'steps',steps,'head',head)
