"""Independent dense-bit replay of the line 14 certificate.

Uses the prepared, timed body from weighted14.py to compute a prefix rule
on demand. run14.cpp uses one-bit intervals and different carry formulas.
Neither the code list nor the C++ output controls this execution.
"""
from collections import deque
from itertools import islice
from pathlib import Path
import sys
from weighted14 import body,approach

CH=256
BYTES=CH//8
MASK=(1<<CH)-1
M64=(1<<64)-1

def response(x):
    # Compute the deficit W, width gain g and terminal right value.
    n,h,c,r=approach(x)
    z=1;gain=0
    while c!='T':
        m=(2<<h)-1-n
        assert m>=0
        _,g,a,n,h,c,r=body(h,c,r)
        gain+=g
        z=((z+m)<<g)+a
    return gain,z,n

class Tape:
    def __init__(self):
        self.b=deque([1620])
        self.s=0
        self.d=12
    def prefix(self,count):
        if count==1:return self.b[0]>>self.s
        raw=b''.join(a.to_bytes(BYTES,'little') for a in islice(self.b,count))
        return int.from_bytes(raw,'little')>>self.s
    def transfer(self,t,g,cost):
        # x <- 2^(d+g-1) + floor(x/2^t) - cost.
        assert t>=2 and g>=3 and cost>0
        q,self.s=divmod(self.s+t,CH)
        for _ in range(q):
            if self.b:self.b.popleft()
        self.d+=g
        high,bit=divmod(self.d-1+self.s,CH)
        while len(self.b)<=high:self.b.append(0)
        assert len(self.b)==high+1 and self.b[-1]>>bit==0
        self.b[-1]+=1<<bit
        cost<<=self.s
        if self.b[0]>=cost:
            self.b[0]-=cost
            return
        # Process an arbitrary number of base-2^CH limbs, linear in the
        # length of this subtraction, including a possible long borrow.
        borrow=0
        blocks=[]
        raw=cost.to_bytes((cost.bit_length()+7)//8,'little')
        for i in range(0,len(raw),BYTES):
            diff=self.b.popleft()-int.from_bytes(raw[i:i+BYTES],'little')-borrow
            blocks.append(diff&MASK)
            borrow=int(diff<0)
        if borrow:
            while not self.b[0]:
                self.b.popleft();blocks.append(MASK)
            self.b[0]-=1
        self.b.extendleft(reversed(blocks))
    def advance(self):
        last=len(self.b)
        count=1
        while True:
            n=CH*count-self.s
            x=self.prefix(count)
            # The synthetic bit ensures that any constant-output branch
            # would need to read at least n bits. The phase equation for
            # such a branch gives 4n <= 3g+2. A genuine finished prefix
            # uses exactly m = (3g+3)/4 bits. We accept only when m < n.
            synthetic=x+(1<<n)
            g,z,r=response(synthetic)
            if 4*n>3*g+3:
                assert g%4==3 and z.bit_length()<self.d+g,(self.d,g,z.bit_length(),n)
                m=(3*g+3)//4
                assert r==2*(synthetic>>m)+4
                self.transfer(m-1,g,z-4+((x>>(m-1))&1))
                return g
            assert count<last or n<self.d+4
            count*=2
    def summary(self):
        h=len(self.b)
        for x in reversed(self.b):
            if x:break
            h-=1
        size=(h-1)*CH+x.bit_length()-self.s
        offset=(len(self.b)-1)*CH-self.s
        z=self.b[-1]
        if len(self.b)>1:
            z=(z<<CH)+self.b[-2];offset-=CH
        pos=max(0,self.d-64)-offset
        assert pos>=0
        return size,self.prefix(min(len(self.b),2))&M64,(z>>pos)&M64
    def digest(self):
        import hashlib
        data=hashlib.sha256()
        # Remove the discarded bits which lie below the current low digit.
        for j,v in enumerate(self.b):
            if not j:v=(v>>self.s)<<self.s
            data.update(v.to_bytes(BYTES,'little'))
        return self.s,data.hexdigest()

def verify(count):
    assert __debug__
    refs={}
    for line in Path('long14.log').read_text().splitlines():
        j,d,g,l,lo,hi,*_=map(int,line.split())
        refs[j]=(d,g,l,lo,hi)
    t=Tape()
    from map14 import era
    d,x=12,1620
    n=0
    for j in range(9,count+9):
        g=t.advance()
        if j<1000:
            d,x=era(d,x)
            assert d==t.d and x==t.prefix(len(t.b))
        if j in refs:
            assert (t.d,g,*t.summary())==refs[j],j
            n+=1
    print('verified rows',n,'returns',count,'d',t.d,'bits, low, high',*t.summary())
    print('shift and sha256 of little-endian limbs',*t.digest())

if __name__=='__main__':
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 1000000)
