"""High-precision enclosures using integer square roots and atanh."""
from math import isqrt

def enclosure(bits,q):
    rounds=128
    extra=rounds+80
    prec=bits+extra
    U,P=1<<prec,1<<bits
    def reduced(l):
        assert U<=l<=2*U
        # x in [l,l+2]/U implies sqrt(x) in [j,j+2]/U,
        # j=floor(sqrt(lU)), since sqrt has derivative at most 1/2.
        for _ in range(rounds):
            l=isqrt(l<<prec)
        zl=((l-U)<<prec)//(l+U)
        zh=((l+2-U)<<prec)//(l+2+U)+1
        assert 0<=zl<zh<=U>>rounds
        ll=(zl*zl)>>prec
        hh=((zh*zh)>>prec)+1
        lo=hi=0
        terms=(prec+2)//(2*rounds)+1
        for i in range(terms):
            lo+=(2*zl)//(2*i+1)
            hi+=(2*zh)//(2*i+1)+1
            zl=(zl*ll)>>prec
            zh=((zh*hh)>>prec)+1
        assert rounds*(2*terms+1)>prec+2
        return lo<<rounds,(hi+1)<<rounds
    den0,den1=reduced((U+isqrt(5<<(2*prec)))//2)
    ln20,ln21=reduced(2*U)
    def lg(a):
        m=a.bit_length()-1
        assert m>=0
        l,h=(0,0) if a==1<<m else reduced((a<<prec)>>m)
        l+=m*ln20
        h+=m*ln21
        assert den0>0 and P*l//den1==P*h//den0
        return P*l//den1
    return [lg(x) for x in (2,3,5,7,q)]

class Scale:
    def __init__(self,bits,q):
        P=self.P=1<<bits
        L,d3,d5,d7,lq=enclosure(bits,q)
        self.L=L
        a=d5//2
        self.C=lq+a-5*P
        self.D={1:0,3:d3,7:d7}
        self.cut={1:[P,0],3:[d3+P,d3-P,0],7:[d7+P,d7-P,d7-P-L,d7-2*P-a,0]}
        self.gate={d:z-P-L for d,z in self.D.items()}
        self.a=a
        assert self.gate[1]<self.gate[3]<0<self.gate[7]
        for d,cuts in self.cut.items():
            assert cuts==sorted(set(cuts),reverse=True)
            for k,lo in enumerate(cuts,1):assert lo+k*P>=d.bit_length()*L
    def separate(self,nbits):
        P=self.P
        N=1<<nbits
        gap=P>>(nbits+80)
        # Find a convergent. Only the direct final inequalities are needed.
        a,b=self.L,P
        h,k,u,v=1,0,0,1
        while k.bit_length()<nbits+20:
            s,r=divmod(a,b);a,b=b,r
            h,k,u,v=s*h+u,s*k+v,h,k
        D=abs(k*self.L-h*P)
        offsets=[self.C+z+s for z in self.D.values() for s in [0,-self.L]]
        offsets.append(self.C+self.D[7]-self.a)
        dist=min(min((k*x)%P,(-k*x)%P) for x in offsets)
        assert dist>k*gap+N*D
        return k.bit_length(),(P//dist).bit_length()
