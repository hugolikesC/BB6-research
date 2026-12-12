"""Raw and counter-level arithmetic for line 14 of sources/515.txt.
In either integer stack the low bit is nearest. L has a separator zero
to its right, E a separator zero to its left. C and B are right-facing.
"""
S='1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE1RZ'
def ones(n):return (1<<n)-1
def ctz(n):return (n&-n).bit_length()-1
def unit(q,a,b):
    if q=='L':
        # L(a1,b) -> L(a,1b) in 3. Then B on a zero, before another zero.
        n=ctz(a+1)
        return 'C',((a>>(n+1))<<2)+3,(b<<n)+ones(n),3*n+4
    if q=='E':
        if b&1==0:return 'L',a<<1,b>>1,1
        return 'C',(a<<2)+1,b>>1,1
    if q=='C':
        if b&1:
            if b&2:return 'E',2*a+1,b>>2,2
            return 'B',4*a+3,b>>2,2
        n=ctz(a+1)
        if not n:return 'C',(a<<1)+3,b>>1,3
        return 'L',a>>(n+1),(((b>>1)*2+1)<<n)+1,n+6
    assert q=='B'
    if b&1==0:return 'C',a<<1,b>>1,1
    if b&2:return 'Z',4*a+1,b>>2,2
    return 'L',a,1+(b>>2)*2,3

def unpack(x,w,bits):
    n=0
    for j in range(bits):n|=((x>>(j*w))&1)<<j
    return n
def spread(n,w):
    out=0
    while n:
        k=ctz(n)
        out|=1<<(w*k);n&=n-1
    return out

def pulse(a,b):
    # Left digits 011,111 (1,0). Leading erased zero may be implicit.
    # Right digits lie at 1+4j and are preceded by the mandatory bit 1.
    if b&1==0:return None
    k=0;y=a
    while y&3==3:k+=1;y>>=3
    if not k:return None
    v=ones(k)^unpack(a>>2,3,k)
    if not v:return None
    h=0;y0=b>>1
    while y0 and not(y0&14):h+=1;y0>>=4
    lim=h+1
    n=unpack(b>>1,4,lim)
    d=min(v,ones(lim)-n) if y0 else v
    if not d:return None
    dt=42*d+12*((v-d).bit_count()-v.bit_count())+10*(n.bit_count()-(n+d).bit_count())
    aa=a^(spread(v^(v-d),3)<<2)
    bb=b^(spread(n^(n+d),4)<<1)
    return 'L',aa,bb,dt

def toint(s):return int(s[::-1] or '0',2)
def rstr(n):return bin(n)[:1:-1] if n else ''
def lstr(n):return bin(n)[2:] if n else ''
def cfg(q,a,b):
    # Left and right stacks after accounting for orientation.
    if q=='L':return 'B',a>>1,(b<<2)+(a&1)
    if q=='E':return 'E',a<<1,b
    return q,a,b
def literal(q,a,b,dt):
    q,a,b=cfg(q,a,b)
    for t in range(dt):
        assert q!='Z'
        i=6*(ord(q)-65)+3*(b&1)
        z=S.replace('_','')
        v,d,q=z[i:i+3]
        if d=='R':a=(a<<1)+int(v);b>>=1
        else:b=((b>>1)<<2)+(2*int(v))+(a&1);a>>=1
    return q,a,b

def orbit(count,verbose=True,check=False):
    # A0 on blank writes the initial 1.
    a,b,q,t=1,0,'B',1
    eras=0;skips=0
    for j in range(count):
        if q=='L' and not a&(a+1):
            eras+=1
            if verbose and (eras<=26 or eras%100==0):
                print('era',eras,'ticks',j,'log2t',t.bit_length()-1,'left',a.bit_length(),'right',b.bit_length(),rstr(b)[:90],flush=True)
        r=pulse(a,b) if q=='L' else None
        if r:skips+=1
        else:r=unit(q,a,b)
        p,c,d,u=r
        if check and u<200000:
            assert literal(q,a,b,u)==cfg(p,c,d),(q,lstr(a),rstr(b),r,u)
        q,a,b,t=p,c,d,t+u
        if q=='Z':return 'halt',j,t,a.bit_count()+b.bit_count(),eras
    return 'prefix',count,eras,skips,t.bit_length(),a.bit_length(),b.bit_length()
if __name__=='__main__':
    import sys
    print(orbit(int(sys.argv[1]) if len(sys.argv)>1 else 10000,True,len(sys.argv)>2))
