"""Independent small-depth checker for the necessary filters of INVERSE.md.
Uses actual large positive gate examples instead of affine residue trees.
Every surviving inverse edge is checked by running the forward timed map.
"""
from pathlib import Path
from timed import tick32,tick447
if not __debug__:
    raise RuntimeError('Run without Python optimization so assertions are active.')
def inv447(a,b):
    assert a%4==3
    # Test the high and both low rows independently.
    for p in range(2):
        y=(a-3-2*p)//2
        x=b+y-1+3*p
        if x%4==3 and y%2==p and b%2==0:
            yield x,y
    x=(a-5)//2
    if x%4==3:
        yield x,b+x+4

def inv32(m,b,k):
    assert (m if k else b)%2==0
    for j in range(2):
        if k:
            for r in range(3):
                d=m-2*j-2-2*(r==1)
                if d%4:
                    continue
                t=d//4
                u,v=3*t+r,b+t+2
                if (u if j else v)%2==0:
                    yield u,v,j
        elif (b-2*j-2)%4==0:
            v=(b-2*j-2)//4
            u=m-1+3*v
            if (u if j else v)%2==0:
                yield u,v,j

def count(line,d,n):
    if line==447:
        state=(4*n+3,4*n+5)
        inv=inv447
        f=lambda s: (tick447(*s)[0] or ())[:2]
        weight=lambda s: 2-s[1]%2
    else:
        state=(2,2*n,0)
        inv=inv32
        f=lambda s: tick32(*s)[0]
        weight=lambda s: 1+2*s[2]
    assert not f(state)
    nodes=[state]
    for step in range(d):
        after=[]
        for end in nodes:
            for u in inv(*end):
                assert f(u)==end,(line,d,n,step,u,f(u),end)
                after.append(u)
        nodes=after
        if not nodes: break
    return len(nodes), sum(map(weight,nodes))

def check(line,maxdepth):
    data=Path(__file__).with_name(f'sieve{line}.txt').read_text().splitlines()[1:]
    for d in range(maxdepth+1):
        period=(2 if line==447 else 4)**d
        totals=[line,d,period,0,0,0]
        for c in range(period):
            k,mass=count(line,d,c+period)
            assert (k,mass)==count(line,d,c+4*period)
            totals[3]+=int(k>0)
            totals[4]+=k
            totals[5]+=mass
        assert totals==list(map(int,data[d].split())),totals
    print('forward-verified inverse tree through depth',maxdepth,totals)
def modular_mass(inv,weight,root,depth):
    # No forward replay here. These signed pairs are formal representatives.
    if not depth: return weight(root)
    return sum(modular_mass(inv,weight,u,depth-1) for u in inv(*root))

def exit_averages():
    for d in range(10):
        total=0
        for c in range(2**(d+2)):
            if c%2: continue
            pair=(c-5,-4) if not c%4 else (c-3,-5)
            assert pair in list(inv447(-5,c))
            total+=modular_mass(inv447,lambda s:2-s[1]%2,pair,d)
        assert total==3*2**d
    for d in range(7):
        for odd in range(2):
            total=0
            for v in range(0,2*4**d,2):
                end=(-9 if odd else -11,v,0)
                if odd:
                    assert (-10,v+1,1) in list(inv32(-12,v+3,1))
                    assert end in list(inv32(-10,v+1,1))
                else:
                    assert end in list(inv32(-12,v+2,1))
                total+=modular_mass(inv32,lambda s:1+2*s[2],end,d)
            assert total==4**d
    print('signed exit averages verified through depths 9 and 6')

if __name__=='__main__':
    exit_averages()
    check(447,12)
    check(32,6)
