"""Small-precision tests of scaled-root AGM against a separate directed series."""
from math import isqrt

def natural(a,b,U):
    # U times ln(a/b), with 1 <= a/b <= 2. At most one unit of omitted tail.
    assert 0 < b <= a <= 2*b
    def ceil(A,B):return (A+B-1)//B
    u,v=(a-b)*U,a+b
    z,y=u//v,ceil(u,v)
    zl,yh=z*z//U,ceil(y*y,U)
    low,high=0,0
    steps=(U.bit_length()+2)//3
    assert U<3**(2*steps)
    for i in range(steps):
        low+=2*z//(2*i+1)
        high+=ceil(2*y,2*i+1)
        z,y=z*zl//U,ceil(y*yh,U)
    return low,high+1


def reference(bits):
    B=1<<bits
    U=B<<128
    R=isqrt(5*U*U)
    L,H=natural(2,1,U)
    a=natural(U+R,2*U,U)[0]
    b=natural(U+R+1,2*U,U)[1]
    assert (B*L)//b==(B*H)//a
    return B*L//b


def mean(bits,inverse):
    n=bits+160
    m=bits+128
    a=1<<n
    b=(isqrt(5*a*a)-a)//2 if inverse else a
    s=m-2
    for j in range(151):
        assert min(a,b)>=1<<(n-40) and (a<<s)>=b
        if s==0 and a-b<=2:return a,j
        t=(s+1)//2
        aa=(a+(b>>s))//2
        bb=isqrt((a*b)<<(s%2))
        if t==1:bb//=2;t=0
        a,b,s=aa,bb,t
    raise ArithmeticError('did not converge')


def check(n):
    a,i=mean(n,False)
    b,j=mean(n,True)
    den=(n+128)*(a-b)
    q=(b<<n)//den
    r=reference(n)
    assert abs(q-r)<=1
    # Compare the quotient computed by chunking to exact division.
    assert den<b<2*den
    out,z=1,b-den
    width=(n+15)//16
    for u in range(0,n,width):
        w=min(width,n-u)
        limb,z=divmod(z<<w,den)
        out=(out<<w)+limb
    assert q==out
    print(n,'bits, iterations',i,j,'difference from directed-series floor',q-r)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    for bits in [1000,1001,1535,2048,2049,3072,4096]:
        check(bits)
