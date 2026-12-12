#!/usr/bin/env python3
"""Streaming arithmetic verifier of the Fibonacci word-run family.

A direct blank reaching test and running exact writer feed a separate reader.
No modules imported from the discovery programs. No float, decimal log or
third-party dependencies. Run with Python >=3.9, assertions enabled.
"""
import argparse,json,re,sys
from pathlib import Path
from collections import deque, Counter
from math import isqrt
if not __debug__: raise RuntimeError('Run with assertions enabled')
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(50000)
HERE=Path(__file__).resolve().parent
IDS=(HERE/'../../sources/515.txt').read_text().splitlines()
SUBJECT='1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---'
# line: permute its state names into SUBJECT, mirror?, startup time, seed, first pending(n,t)
SPECS={295:('ABCDEF',False,53561,(4,4,12,26),4,(2,0)),
       125:('CDEABF',True,52581,(4,12,26),8,(4,1))}
TAU=(1,1,2,0,0,0)

def raw(line):
    m=IDS[line-1]
    perm,flip,steps,seed,x,pending=SPECS[line]
    assert sorted(perm)==list('ABCDEF')
    for j in range(6):
        for bit in range(2):
            pos=j*7+3*bit
            v,d,t=m[pos:pos+3]
            trans='---' if t=='-' else v+({'R':'L','L':'R'}[d] if flip else d)+perm[ord(t)-65]
            k=(ord(perm[j])-65)*7+3*bit
            assert trans==SUBJECT[k:k+3],(j,bit,trans,SUBJECT[k:k+3])
    ones=set();head=0;st='A'
    for _ in range(steps):
        j=(ord(st)-65)*7+3*(head in ones)
        b,d,st=m[j:j+3]
        assert d in 'LR' and st!='-'
        (ones.add if b=='1' else ones.discard)(head)
        head+=1 if d=='R' else -1
    P='01101'
    word=''.join(P*t+'0111' for t in reversed(seed))+P*x+'00001'*2+'0001'+'0111'+'011'
    assert perm[ord(st)-65]=='C'
    assert ones=={head+(1 if flip else -1)*(k+1) for k,a in enumerate(word) if a=='1'}
    # Ignore emitted values when following control prior to the first pending test.
    # All these initial steps do not consume.
    n=1;a=0;b=1;y=x
    while y>=2 and y!=b+1:
        if y>b+1:
            n+=1;y-=b+1;a,b=b,b+a+2
        else:y+=2
    assert (n,0) == pending if y>1 else (n+int(b%2==0),1+int(b%2==0))==pending
    return {'line':line,'id':m,'seed':list(seed),'x':x,'startup':steps,
            'head':head,'state':st,'ones':len(ones),'pending':pending}

class Exact:
    def __init__(self,n,t):
        self.n,self.t=n,t
        b,c=0,1
        for _ in range(n):b,c=c,b+c+2
        self.b,self.c=b,c
        self.parity=(1+n//3-t)%2
        self.read=0
        self.tests=0

    def take(self,v):
        n,t,b,c=self.n,self.t,self.b,self.c
        for j in range(t):
            assert n-t+1+j>=3
            x,z=(b,b+c+2) if j==t-1 else (c-b-2,c)
            assert v+j<x or x+2<=v+j<=z-2 or z+1<=v+j<=2*z-2
            self.tests+=1
        # Pay widths until the first strictly positive deficit.
        carry=v+t
        while True:
            n+=1
            b,c=c,b+c+2
            carry-=b+1
            if carry<0:break
        nt=0
        if carry%2:
            nt=1+int(n%3==2)
            for _ in range(nt):
                b,c=c,b+c+2
                n+=1
        self.parity^=v%2
        assert self.parity==(1+n//3-nt)%2
        self.n,self.t,self.b,self.c=n,nt,b,c
        self.read+=1

def ceildiv(a,b):return -(-a//b)

class Scale:
    def __init__(self,q,bits):
        # For 125 use bit bound 13050, 26612 bits of precision and 96 square roots.
        self.H=H=1<<bits
        self.S=S=1<<(2*bits+512)
        self.U=U=S<<256
        self.bits=bits
        assert q>1<<(2*bits+300)
        self.log2range=self.ln(2,1)
        root=isqrt(5*U**2)
        assert root**2<=5*U**2<(root+1)**2
        self.M=M=self.log(U+root,2*U)
        assert M==self.log(U+root+1,2*U)
        self.A=A=self.log(5)//2
        self.D=D=(None,0,self.log(3),self.log(7))
        self.C=C=self.log(q)+A-5*M
        assert 0<2*M and M<S
        self.hit=D[3]-S-M
        assert D[1]-S-M<D[2]-S-M<0<self.hit
        self.cut=(None,(M,), (D[2]+M,D[2]-M),
            (D[3]+M,D[3]-M,D[3]-M-S,D[3]-2*M-A))
        for i in range(1,4):
            stops=self.cut[i]+(0,)
            assert all(stops[j]>stops[j+1] for j in range(len(stops)-1))
            assert all(v+(k+1)*M>=i*S for k,v in enumerate(stops))
        # Independently check the inhomogeneous lower bounds. Divisibility
        # and triangle inequality suffice, irrespective of the source of u/v.
        x,y=S,M
        v0,v=0,1
        while v < H<<40:
            d,r=divmod(x,y)
            x,y=y,r
            v0,v=v,d*v+v0
        u=(v*M+S//2)//S
        def dist(t):
            w=t%S
            return min(w,S-w)
        err=abs(v*M-u*S)
        low=min((dist(v*(C+z-w))-H*err)//v for z in D[1:] for w in [0,A])
        assert low > S>>(bits+96)
        self.gapbits=S.bit_length()-low.bit_length()+1
        self.den=v;self.num=u
        self.cap=5*M
        assert self.cap>D[2]+M and self.cap+M-2*S>M

    def ln(self,a,b):
        """Enclose U log(a/b) for 1 <= a/b <= 2 by tiny atanh series."""
        U=self.U
        assert 0<b<=a<=2*b
        l,h=U*a//b,ceildiv(U*a,b)
        rounds=96
        for _ in range(rounds):
            l=isqrt(l*U)
            h=isqrt(h*U-1)+1
        l,h=U*(l-U)//(l+U),ceildiv(U*(h-U),h+U)
        assert 0<=l<=h<=U>>rounds
        l2,h2=l*l//U,ceildiv(h*h,U)
        lo=hi=0
        count=U.bit_length()//(2*rounds)+2
        for i in range(count):
            lo+=l//(2*i+1)
            hi+=ceildiv(h,2*i+1)
            l,h=l*l2//U,ceildiv(h*h2,U)
        assert 1 << (rounds*(2*count+1)-2)>U
        return lo<<(rounds+1),(hi+1)<<(rounds+1)

    def log(self,a,b=1):
        assert a>=b>=1
        k=a.bit_length()-b.bit_length()
        if a<b<<k:k-=1
        l,h=self.ln(a,b<<k)
        bot,top=self.log2range
        z=l*self.S//top
        assert z==h*self.S//bot
        return k*self.S+z

class Reader:
    def __init__(self,warm,base,f):
        self.f=f
        self.n=warm.n
        self.t=warm.t
        self.r=(self.n+3*warm.parity)%6
        self.y=self.n*f.M-f.C
        self.i=base
        self.e=0
        self.cap=f.cap
        self.special=[]
        self.hit=None
        self.work=Counter()
        assert self.y>=self.t*f.M
        self.windows=self.prove_window()

    def eq(self):
        assert self.y==self.n*self.f.M-self.f.C-self.e*self.f.S
        assert self.y>=self.t*self.f.M
        assert (self.n+3*((1+self.n//3-self.t)%2))%6==self.r

    def prove_window(self):
        """Partition each base residue's entire strip simultaneously on five lifts."""
        f=self.f; M=f.M
        out=[]
        for residue in range(6):
            cells=[]
            z=0
            while z<M:
                hi=M-1-z
                image=None
                for i in range(5):
                    y=z+i*M;r=(residue+i)%6
                    for b in (2,1)*20:
                        k=1
                        for cut in f.cut[b]:
                            if y<cut:
                                hi=min(hi,cut-y-1)
                                k+=1
                        t=TAU[(r+k)%6]
                        y+=(k+t)*M-b*f.S
                        r=(r+k+t)%6
                    if image is None:image=(r,y,t)
                    else:assert image==(r,y,t)
                assert 0<=hi and 0<=y and y+hi<5*M
                cells.append((z,z+hi+1,r,y,t))
                z+=hi+1
                assert len(cells)<100
            assert z==M
            out.append(cells)
        return out

    def single(self,b,u,producer):
        if self.hit:return
        f=self.f
        if b==3:
            self.eq()
            err=self.y-self.t*f.M-f.hit
            val=err*1000000//f.M
            self.special.append((producer,self.t,val))
            if self.t>0 and err<0:
                self.hit=(producer,self.i,self.n,self.t,self.e)
                return
        # All multiplier-1 and -3 entries are safe.
        k=1
        for cut in f.cut[b]:
            if self.y<cut:k+=1
        j=(self.r+3*u+k)%6
        t=TAU[j]
        self.n+=k+t;self.t=t;self.e+=b;self.i+=1
        self.r=(j+t)%6
        self.y+=(k+t)*f.M-b*f.S
        assert self.y>=t*f.M
        self.work['single']+=1

    def run(self,u,count):
        f=self.f;M=f.M;S=f.S
        assert count>=1
        before=self.i
        remain=count
        effort=0
        while remain:
            effort+=1
            assert effort<512
            if self.y>=5*M:
                # All residue transitions are computed in this loop.
                r=self.r
                dn=0
                need=5*M
                for length in range(1,4):
                    need=max(need,5*M+3*(length-1)*S-dn*M)
                    for _ in (2,1):
                        tax=TAU[(r+3*u+1)%6]
                        r=(r+3*u+1+tax)%6
                        dn+=1+tax
                    if r==self.r:break
                if r==self.r and self.y>=need and remain>=length:
                    delta=dn*M-3*length*S
                    reps=remain//length
                    if delta<0:reps=min(reps,(self.y-need)//(-delta)+1)
                    assert reps>=1 and self.y+(reps-1)*delta>=need
                    self.y+=reps*delta;self.t=tax;self.n+=dn*reps
                    self.e+=3*length*reps;self.i+=2*length*reps
                    self.work['cycle']+=length*reps
                    remain-=length*reps
                    continue
            elif u==0 and remain>=20:
                k=remain//20*20
                # Recover the last 20-pair image. The lift is immaterial.
                h,z=divmod(self.y-3*(k-20)*S,M)
                base=(self.r-h)%6
                for l,r,tgt,y,tax in self.windows[base]:
                    if l<=z<r:
                        self.r=tgt
                        self.y=y+z-l
                        self.t=tax
                        break
                else:raise AssertionError('partition incomplete')
                self.e+=3*k;self.i+=2*k
                numerator=self.y+f.C+self.e*S
                self.n,rem=divmod(numerator,M)
                assert rem==0
                self.work['window']+=k
                remain-=k
                continue
            self.single(2,u,None)
            self.single(1,u,None)
            remain-=1
        assert self.i==before+2*count
        self.eq()

def replay(line,level,precision,anchor_target,verbose=False):
    info=raw(line)
    if verbose:print('raw seed',info,file=sys.stderr,flush=True)
    warm=Exact(*info['pending'])
    Q=deque(info['seed'])
    for v in Q:warm.take(v)
    n,x,a,b=1,info['x'],0,1
    q=sum(Q);i=0;consumed=0;phase=None
    def emit(bits,h,corr=0):
        nonlocal q,i
        v=((1<<bits)-1)*q+h
        if phase is None:
            Q.append(v)
            warm.take(v)
            q+=v+corr
        else:
            assert abs(h)<f.H and abs(h+corr)<f.H
            phase.single(bits,v%2,n)
            q=(h+corr)%2
        i+=1
    while n<=level:
        if phase is None and i>=anchor_target:
            assert q==sum(Q) and warm.read==i+len(info['seed'])
            if verbose:print('anchor',i,q.bit_length(),warm.n,warm.t,file=sys.stderr,flush=True)
            anchor=i
            info.update(anchor=i,anchor_bits=q.bit_length(),mantissa_floor=q*10**6//(1<<(q.bit_length()-1)),warm_n=warm.n,warm_t=warm.t)
            f=Scale(q,precision)
            if verbose:print('separation',f.gapbits,file=sys.stderr,flush=True)
            phase=Reader(warm,i,f)
            q%=2
        assert (len(Q)>=1 and n>=1 and x>=1) and (n>=2 or x>=3)
        c=a+b+2
        z=b+c+2
        if x>b+1:
            emit(1,x-1)
            n,x,a,b=n+1,x-b-1,b,c
        elif x==b+1:
            assert n>=2
            v=Q.popleft()
            consumed+=1
            emit(1,z,-v)
            x=v+b+3
        elif x>1:
            assert n>=2
            emit(2,b+x-3)
            emit(1,x+a+2)
            x+=2
            if phase and x<=b:
                assert q==(a+x)%2
                h=(b-x)//2+1
                assert 2*b+4<f.H
                phase.run((a+b-1)%2,h)
                i+=2*h
                x+=2*h
                assert x==b+1 or x==b+2
        else:
            assert n>=3
            v=Q[0]
            Q[0]=v+1
            if v<b:
                emit(2,b-2*v-2,1);emit(1,a+2)
                x=2
            else:
                assert b+2<=v
                emit(1,0,-v)
                if v<=z-2:
                    emit(2,c+v-b-3,v+1)
                    x=2
                else:
                    assert z+1<=v<=2*z-2
                    emit(1,v-b-1)
                    emit(3,b+3*v-6,v+1)
                    emit(1,a+4)
                    x=4
                    if phase and phase.hit:break
    assert phase and phase.hit
    origin,I,N,t,e=phase.hit
    assert N+100<f.H and i==I+2 and i*8+1000<f.H and e<3*i
    assert I==anchor+phase.work['single']+2*(phase.work['cycle']+phase.work['window'])
    assert t==1 and origin==level
    assert len(Q)==anchor+len(info['seed'])-consumed and Q
    phase.eq()
    info.update(cut_bit_bound=precision,log_bits=f.S.bit_length()-1,gap_loss=f.gapbits,
        num=f.num,den=f.den,terminal=origin,tests=phase.special,output=I,reader=N,delay=t,
        exponent=e,fib_log_floor=(phase.y-f.M)*10**6//f.S,consumed=consumed,partition=[len(l) for l in phase.windows],counts=phase.work)
    return info

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('line',choices=SPECS,type=int)
    ap.add_argument('-v',action='store_true')
    opt=ap.parse_args()
    args={295:(1199,850,3072),125:(18614,13050,20480)}
    print(json.dumps(replay(opt.line,*args[opt.line],verbose=opt.v),indent=2))
