"""Independent absolute-tape tests of all phases and symbolic accounting."""
from eight import samples,sat,first,second,final,answer
from inspect_starts import simulate
from itertools import product

def digits(w,y):
    return ''.join('111' if b=='1' else '100' for b in format(y,'0%db'%w)) if w else ''

def compare(z,x,m,t,b,r):
    # Origin at the expected last digit of x, before the 010 separator.
    old=x+'010'+'1'*m
    for step,q,p,a in simulate(z.table,z.q,x[:-1],old[len(x)-1:],t):
        if step==t:break
    assert step==t and q==z.q and p==len(b)-len(x)
    assert a=={i for i,c in enumerate(b+'010'+'1'*r,1-len(x)) if c=='1'}

def tests(z):
    count=0
    for w in range(1,6):
        for y,m in product(range(1<<w),(0,1,2,8)):
            dt,n=sat(z,w,y,m)
            compare(z,'11001'+digits(w,y),m,dt,'11001'+'111'*w,n)
            count+=1
    for n,i in product(range(14),range(17)):
        m=3*i+1
        compare(z,'001011001'+'111'*n,m,first(z,n,m),
                '00101111'+'100'*n+'1011'+'100'*i,1)
        m+=1
        compare(z,'001011001011'+'111'*n,m,second(z,n),'00101111',3*n+4+m)
        count+=2
    for j in range(150):
        m=2+3*j
        dt,b=final(z,m)
        x='11'+'111'*105
        for t,q,p,a in simulate(z.table,z.q,x[:-1],'1010'+'1'*m,dt):
            if t==dt:break
        assert q=='Z' and t==dt and len(a)==b
        count+=1
    p,A,C,B=answer(z)
    # Compare the expanded polynomial to separate summations on small
    # values of the second exponent. The first and last widths remain
    # unchanged. Use a symbolic adjustment to replace p consistently.
    for e in range(1,62,2):
        base=1<<e
        t1,r=sat(z,96,0,1)
        t2,m=sat(z,e,0,1)
        t3,v=sat(z,105,r+1,3*e+4+m)
        t4,n=final(z,v)
        dt=z.start+t1+first(z,96,r)+t2+second(z,e)+t3+t4
        difference=p-e
        n3=(1<<105)-r-2
        assert dt+difference*(-12+21+12*n3+3)==2*base**2+A*base+C
        assert 3*n+3*difference==base+B
        count+=1
    return count

if __name__=='__main__':
    for i,z in samples.items():
        print(i,tests(z),flush=True)
    t={i:answer(z)[1:3] for i,z in samples.items()}
    a={i:answer(z)[3] for i,z in samples.items()}
    assert [i for i in t if t[i]==max(t.values())]==[6]
    assert sorted(i for i in a if a[i]==max(a.values()))==[5,6,8,10]
