"""Exact production of the relevant queue entries for the line 295 proof.

A queue entry becomes visible to the reader in FIFO order. A run in the
certificate describes either one output or many successive (3,1) pairs.
Output numbers start at zero, after the four seed entries.
"""

from dataclasses import dataclass
from collections import deque
from bounds import N

SEED = (4, 4, 12, 26)
FINAL_LEVEL = 1199
ANCHOR = 2048

def fib(n):
    """Return F_n with F_0=0 and F_1=1."""
    a,b = 0,1
    for bit in bin(n)[2:]:
        a,b = a*(2*b-a), a*a+b*b
        if bit == '1':
            a,b = b,a+b
    return a

def B(n):
    return fib(n+3)-2

def H(n):
    return fib(n+5)-n

@dataclass(frozen=True)
class Run:
    index: int          # emission number
    exponent: int       # exponent relative to anchor
    level: int          # producer's n
    kind: str
    d: int              # multiplier of current sum
    parity: int         # parity of each emitted value
    pairs: int = 0      # >0 for a constant-parity run of (3,1) pairs

    @property
    def size(self):
        return 2*self.pairs if self.pairs else 1

    @property
    def bits(self):
        return 3*self.pairs if self.pairs else self.d.bit_length()

class Source:
    def __init__(self):
        self.prefix = []
        self.runs = []
        self.q = sum(SEED)
        self.queue = deque(SEED)
        self.n, self.x, self.i, self.e = 1,4,0,0
        self.anchor = None
        self.popped = 0
        self.max_offset = 0
        self.generate()

    def put(self, kind, d, constant, correction=0):
        """Write d*q+constant. correction is a net change at the old end."""
        v = d*self.q + constant
        assert d in (1,3,7)
        if self.anchor is None:
            assert v > 0
            self.queue.append(v)
            self.prefix.append(v)
            self.q += v+correction
        else:
            self.runs.append(Run(self.i,self.e,self.n,kind,d,v%2))
            self.max_offset = max(self.max_offset,abs(constant),abs(constant+correction))
            assert self.max_offset < N
            self.e += d.bit_length()
            self.q = (self.q+v+correction)%2
        self.i += 1

    def generate(self):
        # After the anchor only the parity of q and already stored old
        # entries are needed. No newly compressed entry is ever read here.
        while True:
            if self.anchor is None and self.i >= ANCHOR:
                assert self.q == sum(self.queue)
                self.anchor = self.q
                self.q %= 2
            n,x = self.n,self.x
            a,b = B(n-1),B(n)
            c,z = b+a+2,2*b+a+4
            assert n>=1 and x>=1 and (n>1 or x>=3)
            assert self.queue and self.i+4-self.popped>=4
            if x >= b+2:
                self.put('up',1,x-1)
                self.n, self.x = n+1,x-b-1
            elif x == b+1:
                assert n>=2
                v = self.queue.popleft()
                self.popped += 1
                self.put('take',1,z,-v)
                self.x = v+b+3
            elif x >= 2:
                assert n>=2
                self.put('down',3,b+x-3)
                self.put('return',1,x+a+2)
                x += 2
                if self.anchor is not None and x<=b:
                    # q before each further pair is x+a (mod 2).
                    assert self.q == (x+a)%2
                    count = (b+2-x)//2
                    assert count>0 and x+2*count in (b+1,b+2)
                    self.runs.append(Run(self.i,self.e,n,'pairs',3,(c-1)%2,count))
                    self.max_offset = max(self.max_offset,2*b+2)
                    assert self.max_offset < N
                    self.i += 2*count
                    self.e += 3*count
                    x += 2*count
                self.x = x
            else:
                assert n>=3
                v = self.queue[0]
                self.queue[0] += 1
                if v < b:
                    self.put('small',3,b-2*v-2,1)
                    self.put('small-return',1,a+2)
                    self.x = 2
                elif b+2 <= v <= z-2:
                    self.put('enter-M1',1,0,-v)
                    self.put('exit-M1',3,c+v-b-3,v+1)
                    self.x = 2
                else:
                    assert z+1 <= v <= 2*z-2, (n,v)
                    self.put('enter-M1',1,0,-v)
                    self.put('enter-M2',1,v-b-1)
                    self.put('exit-M2',7,b+3*v-6,v+1)
                    self.put('M2-return',1,a+4)
                    self.x = 4
                    if n==FINAL_LEVEL:
                        break
            if self.anchor is None:
                assert self.q==sum(self.queue)
            assert self.n<=FINAL_LEVEL
        assert self.i*8 < N and self.e < N
        assert self.runs[-2].d==7
