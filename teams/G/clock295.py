"""An exact step count for each queue row, derived from proof295.

All arguments are integers. Queue summaries use the NEWEST-first order of
the raw path lemmas (including the index in the moment). A caller supplies
the oldest value separately only at a take or a zero test. See CLOCK.md.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Summary:
    q: int
    length: int
    moment: int

    @staticmethod
    def fifo(entries):
        return Summary(sum(entries), len(entries),
                       sum(j*a for j,a in enumerate(reversed(entries))))

    def new(self,v):
        return Summary(self.q+v,self.length+1,self.moment+self.q)

    def old(self,v):
        return Summary(self.q+v,self.length+1,self.moment+self.length*v)

    def pop(self,v):
        return Summary(self.q-v,self.length-1,self.moment-(self.length-1)*v)


def climb_part(b,a):
    return 50*b*b+152*b+57*a+224


@dataclass(frozen=True)
class Level:
    n: int = 1
    a: int = 0        # B_(n-1)
    b: int = 1        # B_n
    previous: int = 159  # C_(n-1)
    climb: int = 412     # C_n

    @property
    def c(self):
        return self.b+self.a+2

    @property
    def z(self):
        return self.b+self.c+2

    def up(self):
        return Level(self.n+1,self.b,self.c,self.climb,
                     self.previous+climb_part(self.c,self.b))

    def down(self):
        assert self.n >= 2
        return Level(self.n-1,self.b-self.a-2,self.a,
                     self.climb-climb_part(self.b,self.a),self.previous)


# Closed forms for Streams295 and the exact polynomials of Hub295.
def hub(c,p,q=0,l=0):
    return c*(50*(p+q)+44*l+93+50*c)


def sub(c,p,q=0,l=0):
    return hub(c,p,q,l)-54*c


def core(a,q=0,l=0):
    return 50*(a+q)+44*l+42


def eat(A):
    return 50*A.q**2+63*A.q+44*A.moment+6*A.length+15


def drain(H,A):
    return 50*(H+A.q)**2+93*H+137*A.q+44*A.moment


def turn(H,A):
    return 35*(A.q+H)+36*A.length+71


def sweep(A,x):
    return 20*(A.q+x)+14*A.length+28


def wrap(x):
    return 13*x+21


def bounce(m,q=0,l=0):
    return 20*(q+m)+14*l+49


def chain(A,H,c):
    # Includes the final era_hub_entry_16.
    return 37*(A.q+H+c)+36*A.length+87


def sub1(a):
    return 50*a+70


def sub2(m):
    return 50*m+200


def hubstep(p,m,A,second=False):
    return 50*(p+m+A.q)+44*A.length+(345 if second else 265)


def finish(b,c,C,d,p,w,A):
    """finish_hub_climb with B_k=b, B_(k+1)=c, climb(k)=C."""
    return (hub(d,p,A.q+w,A.length+1)+16+13*(p+d+1)+8
            +13*A.q+8*A.length+wrap(w+d)+C+bounce(c+1)
            +chain(A,p+d+1,w+d-b-1))


def up_cost(F,A,x):
    return (sweep(A,x)+eat(A.old(x-1))+F.climb+bounce(F.c+1)
            +chain(A,A.q+x-2,x-F.b-2))


def take_cost(F,A,v):
    a,b,c,z = F.a,F.b,F.c,F.z
    q,l = A.q,A.length
    D = A.pop(v)
    H = q+b-1
    mid = sub(b,1)+wrap(1+2*b)+F.down().previous+bounce(a+1)+37*c
    to_z = 20*c+152+chain(D,H,v-1)+hub(c+1,H,q,l)
    w,y = q+z-1,v+c+1
    z_sweep = 13*(D.q+w+y)+8*(l+1)+13
    z_exit = F.previous+bounce(b+1)+chain(D,w,y-a-1)
    return sweep(A,b+1)+eat(A.old(b))+mid+to_z+z_sweep+z_exit


def middle_cost(F,A,x):
    """Down segment only. The subsequent upper segment is separate."""
    a,b,c = F.a,F.b,F.c
    R,H = F.down(),A.q+x-2
    t = (sweep(A,x)+eat(A.old(x-1))+sub(x-1,1)+core(2*x-1)+47
         +turn(H,A)+drain(H,A))
    if x < b:
        return t+core(2*x+1)+finish(R.a,a,R.previous,b-x-1,2*H+A.q,2*x+2,A)
    return t+wrap(2*b+1)+R.previous+bounce(a+1)+37*c+16


def zero_climb(F):
    a,b = F.a,F.b
    return 13*b+8+wrap(b+1)+F.down().previous+bounce(a+1)+37*(a+2)+73+37*(b-1)


def small_cost(F,A,v):
    R,D,H = F.down(),A.pop(v),A.q-1
    t = (sweep(A,1)+eat(A)+197+sub(v-1,1,2,1)+core(v,v+1,1)+47
         +turn(H,D)+drain(H,D))
    if v < F.b-1:
        return (t+core(v+1,v+2,1)
                +finish(R.a,F.a,R.previous,F.b-v-2,2*H+D.q,v+3,D.old(v+1)))
    return t+zero_climb(F)+16


def enter_cost(F,A,v):
    a,b = F.a,F.b
    return (sweep(A,1)+eat(A)+197+sub(b-1,1,2,1)+zero_climb(F)+47
            +bounce(a+2,b+1,1)+chain(A.pop(v),A.q-1,v-b-1))


def m1_climb(F):
    a,b,c = F.a,F.b,F.c
    return 13*(b+c+1)+8+wrap(a+2)+F.previous+bounce(b+1)+37+73+37*(b+c)


def m1_upper(F,A,x):
    a,b,c,z = F.a,F.b,F.c,F.z
    return (sweep(A,x)+eat(A.old(x-1))+sub(b,1)+sub1(2*b+1)+47+sub2(2*b+1)
            +47+sub(a,2*b+3,2,1)+m1_climb(F)+47+bounce(1,z,1)
            +chain(A,A.q+x-2,x-c-2))


def m1_middle(F,A,x):
    a,b,c = F.a,F.b,F.c
    H = A.q+x-2
    p = 2*H+A.q
    t = sweep(A,x)+eat(A.old(x-1))+turn(H,A)+drain(H,A)
    B = A.old(x+b+1)
    if x < b:
        q = p+b-x-1
        return (t+sub(x-1,1)+core(2*x-1)+47+core(2*x+1)
                +hub(b-x-1,p,A.q+2*x+2,A.length+1)
                +hubstep(q,x+b,A)+hubstep(q+1,x+b,A,True)
                +finish(a,b,F.previous,a,q+2,2,B))
    if x == b:
        return (t+sub(b-1,1)+core(2*b-1)+47+sub1(2*b+1)
                +hubstep(p,2*b,A,True)+finish(a,b,F.previous,a,p+1,2,B))
    t += sub(b,1)+sub1(2*b+1)+47+sub2(2*b+1)
    if x == b+1:
        return t+finish(a,b,F.previous,a,p,2,B)
    t += 47
    if x == b+2:
        return t+core(2*b+3,2,1)+finish(a,b,F.previous,a-1,p,3,B)
    t += sub(x-b-3,2*b+3,2,1)+core(b+x,x-b-1,1)+47
    if x < c:
        return t+core(b+x+1,x-b,1)+finish(a,b,F.previous,c-x-1,p,x-b+1,B)
    return t+m1_climb(F)+16


def m2_middle(F,A,x):
    R,z = F.down(),F.z
    H = A.q+x-2
    p = 2*H+A.q
    t = (sweep(A,x)+eat(A.old(x-1))+sub(x-1,1)+core(2*x-1)+47
         +turn(H,A)+drain(H,A))
    if x < z-1:
        t += core(2*x+1)+hub(z-x-2,p,A.q+2*x+2,A.length+1)
        t += hubstep(p+z-x-2,z+x-1,A)
        p += z-x-1
    else:
        t += sub1(2*z-1)
    c = z+x
    B = A.old(c)
    return (t+13*(p+c+1+A.q)+8*A.length+37+713+turn(c,A.new(p+1))
            +drain(p+1,B)+finish(R.a,F.a,R.previous,F.b-3,2*(p+1)+B.q,6,B))


def gate_cost(F,A,x):
    z = F.z
    return (sweep(A,x)+eat(A.old(x-1))+sub(z-1,1)+sub1(2*z-1)+47
            +13*(2*z+1)+713+10+15*2*z+2)


def row(F,A,x,v=None):
    """Return next level, new queue summary, register and exact raw duration.

    At a terminal gate the first three returned fields are None. The supplied
    oldest entry v is required exactly when x is 1 or B_n+1.
    """
    a,b,c,z = F.a,F.b,F.c,F.z
    q = A.q
    if x >= b+2:
        return F.up(),A.new(q+x-1),x-b-1,up_cost(F,A,x)
    if x == b+1:
        return F,A.pop(v).new(q+z),v+b+3,take_cost(F,A,v)
    if x >= 2:
        U = A.new(3*q+b+x-3)
        return F,U.new(U.q+x+a+2),x+2,middle_cost(F,A,x)+up_cost(F.down(),U,x+a+3)
    assert x==1 and F.n>=3 and v>=1
    if v < b:
        U = A.pop(v).old(v+1).new(3*q+b-2*v-2)
        return F,U.new(U.q+a+2),2,small_cost(F,A,v)+up_cost(F.down(),U,a+3)
    assert v >= b+2
    t = enter_cost(F,A,v)
    D = A.pop(v).new(q)
    if v <= z-2:
        return F,D.old(v+1).new(3*D.q+c+v-b-3),2,t+m1_middle(F,D,v-b)
    assert v >= z+1
    t += m1_upper(F,D,v-b)
    U = D.new(D.q+v-b-1)
    if v >= 2*z:
        return None,None,None,t+gate_cost(F,U,v-z+1)
    assert v <= 2*z-2
    t += m2_middle(F,U,v-z+1)
    R = U.old(v+1).new(7*U.q+b+3*v-6)
    return F,R.new(R.q+a+4),4,t+up_cost(F.down(),R,a+5)


def pair_matrix(F):
    """On (1,q,l,m,x,q^2,q*x,x^2,l*x,T), for a fixed level throughout."""
    a,b = F.a,F.b
    u = a+2*b-4
    const = 50*(a+b)**2+64*a-75*b+F.previous+F.climb+208
    return (
        (1,0,0,0,0,0,0,0,0,0),
        (u,8,0,0,3,0,0,0,0,0),
        (2,0,1,0,0,0,0,0,0,0),
        (b-3,5,0,1,1,0,0,0,0,0),
        (2,0,0,0,1,0,0,0,0,0),
        (u*u,16*u,0,0,6*u,64,48,9,0,0),
        (2*u,16,0,0,u+6,0,8,3,0,0),
        (4,0,0,0,4,0,0,1,0,0),
        (4,0,2,0,2,0,0,0,1,0),
        (const,400*a+600*b+155,44*(a+b)+156,132,200*a+300*b+221,
         1050,900,200,44,1),
    )


def pairs(F,A,x,k,modulus=None):
    """Return summary, x, exact duration for k ordinary pairs.

    Substantial unbounded inputs should be kept symbolic as a matrix power.
    Set modulus to a positive integer to compute residues in bounded space.
    """
    assert k>=0 and x>=2 and (k==0 or x+2*(k-1)<=F.b)
    assert modulus is None or modulus>0
    compress = (lambda y:y) if modulus is None else (lambda y:y%modulus)
    base = pair_matrix(F)
    q,l,m = A.q,A.length,A.moment
    state = (1,q,l,m,x,q*q,q*x,x*x,l*x,0)

    def dot(r,c):
        return compress(sum(u*v for u,v in zip(r,c) if u and v))

    while k:
        if k&1:
            state = tuple(dot(r,state) for r in base)
        k >>= 1
        if k:
            cols = tuple(zip(*base))
            base = tuple(tuple(dot(r,c) for c in cols) for r in base)
    return Summary(*(compress(y) for y in state[1:4])),compress(state[4]),compress(state[-1])
