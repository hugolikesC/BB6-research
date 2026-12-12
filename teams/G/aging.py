"""Recheck the charge bound for score digits without a large-epoch simulation.

A structural Lean proof in gscore/ handles unbounded queues and the orbit.
This small independent check uses explicit entries, lengths and head values.
"""
from dataclasses import dataclass
from functools import reduce
from pathlib import Path
import re
from source import B, SEED

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')


@dataclass(frozen=True)
class State:
    n: int
    x: int
    Q: tuple

    @property
    def q(self):
        return sum(self.Q)

    def step(self):
        n, x = self.n, self.x
        b, a, c, z = B(n), B(n-1), B(n+1), B(n+2)
        v, R = self.Q[0], self.Q[1:]
        s = self.q
        if x >= b+2:
            return 'up', State(n+1,x-b-1,self.Q+(s+x-1,)), 1, 1
        if x == b+1:
            return 'take', State(n,v+b+3,R+(s+z,)), 1, 1
        if x >= 2:
            u = 3*s+b+x-3
            return 'pair', State(n,x+2,self.Q+(u,s+u+x+a+2)), 3, 2
        assert n >= 3 and x == 1
        if v < b:
            u = 3*sum(R)+b+v-2
            extra = u,s+1+u+a+2
            name = 'small'
        elif b+2 <= v <= z-2:
            extra = s,3*(sum(R)+s)+c+(v-b)-3
            name = 'mid'
        elif z+1 <= v <= 2*z-2:
            v2 = sum(R)+s+v-b-1
            d = sum(R)+s+v2
            v3 = 7*d+b+3*v-6
            extra = s,v2,v3,d+v+1+v3+a+4
            name = 'large'
        else:
            raise ValueError('omitted strip or gate')
        return (name,State(n,4 if name=='large' else 2,(v+1,)+R+extra),
                3*len(extra)//2, len(extra))

    def profile(self):
        cap = 1 << len(self.Q)
        reg = self.x + B(self.n+1)
        age = reduce(lambda z,u: 2*z+u,self.Q,0)
        charge = cap*(reg+len(self.Q)+100)+2*age
        energy = charge+1024*self.q
        pace = 2+int(self.x == B(self.n)+1)
        return cap,reg,age,charge,energy,pace,32*pace*energy


def check_step(s):
    name, t, exp, _ = s.step()
    D,r,W,A,V,p,J = s.profile()
    d,_,_,a,w,u,j = t.profile()
    c = d//D
    m = 1 << exp
    v = s.Q[0] if name == 'take' else 0
    S,T = s.q,t.q
    f = s.Q[0]
    b0,b1,z = B(s.n-1),B(s.n),B(s.n+2)
    drift = {'up': s.x-1, 'take': z-f, 'pair': 2*b1+b0+3*s.x-4,
             'small': 2*b1+b0-4*f, 'mid': b0-2*f, 'large': b0-14*b1-8*f-22}
    assert T-m*S == drift[name]
    assert c*D == d and 1 <= c and 4*u <= 3*c*p
    assert T <= m*(S+4*r) and m*S <= T+m*4*r+v and D*v <= 2*W
    assert a <= m*(A+8*D)+32*T
    if D >= 32768:
        assert 5*w <= 6*m*V
        assert j+c*m*4*A <= c*m*J
        assert d*T+j <= c*m*(D*S+J)
        assert d*T-j >= c*m*(D*S-J)
    return name


def check_cases():
    names = set()
    count = 0
    for n in (3,4,5,6,8,25,128):
        b,z = B(n),B(n+2)
        for length in (4,14,15,16,61):
            for tail in ((1,)*(length-1),
                         (1 << 300,)+(3,)*(length-2),
                         (5,)*(length-2)+(1 << 330,)):
                cases = [(1,v) for v in (1,b-1,b+2,z-2,z+1,2*z-2)]
                cases += [(x,v) for v in (1,1<<370) for x in (2,b-1,b,b+1,b+2,b+z+1,1<<350)]
                for x,v in cases:
                    s = State(n,x,(v,)+tail)
                    names.add(check_step(s))
                    count += 1
    assert names == {'up','take','pair','small','mid','large'}
    return count


def warm():
    s = State(1,4,SEED)
    steps = outputs = exponent = 0
    while outputs < 3072:
        _, s, e, new = s.step()
        exponent += e
        outputs += new
        steps += 1
    assert (steps,outputs,exponent) == (1546,3072,4598)
    assert (s.n,s.x,len(s.Q)) == (14,1272,3069)
    defs = Path(__file__).with_name('writer').joinpath('Definitions.lean').read_text()
    assert s.q == int(re.search(r'baseSum : Nat := (\d+)',defs).group(1))
    return s


def leading_bounds():
    s = warm()
    D,r,W,A,V,p,J = s.profile()
    assert (D,r,p) == (1<<3069,3854,2)
    assert W <= 1<<4606 and J <= D << 1553
    lo, hi = s.q - (1<<1553), s.q + (1<<1553)
    assert 2**4607 <= 16*lo < 16*hi < 2**4608
    common = s.q >> 1556
    assert (16*lo)>>1560 == common == (16*hi)>>1560
    assert common.bit_length() == 3048
    # With h=G-4598 and X between 2^h*lo and 2^h*hi, the clock
    # estimate in COST.md gives abs(3*T - 3200*X**2) < 2^(2*h).
    a = 3200*lo**2-1
    b = 3200*hi**2+1
    assert 3*2**9217 <= a < b < 3*2**9218
    divisor = 3 << (9218-3048)
    assert a//divisor == b//divisor
    return common, a//divisor


if __name__ == '__main__':
    print('Verified rows',check_cases())
    print('Warm anchor shift 4598, length 3069, correction at most 2^1553.')
    score, time = leading_bounds()
    print('Leading 3048 score bits',hex(score))
    print('Leading 3048 time bits ',hex(time))
