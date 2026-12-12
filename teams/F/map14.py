"""Arithmetic version of the local failure of alignment from soc14.py.
Carries A-F are names for words, unrelated to the six TM control states.
"""
def v2(n):return (n&-n).bit_length()-1

def carry(h,c,x):
    # Output g,w,h',c',x'. Left width gains g and v' = v 2^g - w.
    if c=='A':
        return 0,2<<h,h,'D',x
    if c=='F':
        assert h==0
        if x%2==0:return 2,4,0,'D',x>>1
        k=v2(x+1)
        return 2,2<<k,k,'A',x>>(k+1)
    if c=='E':
        assert h==0
        if x%2==1:
            g,w,i,q,y=carry(0,'D',x>>1)
            return g+1,w+(1<<g),i,q,y
        if not x:return 1,2,0,'T',4
        if x&2:return 1,5,1,'D',x>>2
        k=v2(x)
        return 1,(2<<k)-3,k,'A',x>>(k+1)
    p,e=divmod(4*(h+1),3)
    b=1<<(p-1)
    if c=='B':
        if e==2:return p,b+2,0,'E',x
        if not x:return p,(b if e==0 else b+1),0,'T',(0 if e==0 else 2)
        if e==1 and x%2:return p+1,2*b+2,0,'T',x+3
        k=v2(x)
        return p,b+(2<<k)-(1 if e==0 else 2),k,('B' if e==0 else 'C'),x>>(k+1)
    if c=='C':
        if e==1:return p,b+1,0,'T',2*x+4
        if e==2:return p,b+2,0,'D',x+1
        k=v2(x+1)
        return p,b+(2<<k)-1,k,'C',x>>(k+1)
    assert c=='D'
    if e==1:
        if not x:return p,b+1,0,'T',4
        if x%2:
            k=v2(x+1)-1
            return p+1,2*b+(2<<k),k,'C',x>>(k+2)
        if x%4==2:return p+2,4*b+4,0,'E',x>>2
        k=v2(x)
        return p,b+(2<<k)-4,k,'B',x>>(k+1)
    if x%2==0:return p,b+(1 if e==0 else 2),0,('D' if e==0 else 'F'),x>>1
    if x==1:
        if e==0:return p+1,2*b-1,0,'T',0
        return p+2,4*b+1,0,'T',1
    k=v2(x-1)-1
    if e==0:return p+1,2*b+(2<<k)-2,k,'B',x>>(k+2)
    return p+2,4*b+(2<<k)-1,k,'A',x>>(k+2)

def seed(x):
    if not x:return 1,0,'T',2
    if x%2:return 2,0,'D',x>>1
    h=v2(x)
    return (2<<h)-2,h,'A',x>>(h+1)

def era(d,x,trace=False,check=True):
    z,h,c,r=seed(x)
    if trace:print(d,z,h,c,r)
    while c!='T':
        if check and z.bit_length()>=d:return None
        g,w,h,c,r=carry(h,c,r)
        d+=g;z=(z<<g)+w
        if trace:print(d,z,h,c,r)
    if check and z.bit_length()>=d:return None
    return d,(1<<(d-1))+r-z

if __name__=='__main__':
    import sys
    d,x=12,1620
    count=int(sys.argv[1]) if len(sys.argv)>1 else 100
    for j in range(count+1):
        if x==1<<(d-1):
            print('gate',j,d)
            break
        if j==count:
            print('prefix',j,d,x%(1<<64))
            break
        result=era(d,x)
        assert result
        d,x=result
