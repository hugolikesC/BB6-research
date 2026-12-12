"""Check raw tape semantics, including exact head positions, and compare the C++ searches."""
from pathlib import Path
from subprocess import check_output
from timed import *
from itertools import product
import argparse
from hashlib import sha256

here=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Run without Python optimization so assertions are active.')
binpath=here/'.build'

def snapshot(filename):
    path=filename or here/'../../sources/515.txt'
    if not filename and not path.exists():
        print('Snapshot unavailable. Using the two literal IDs in timed.py.')
        return
    data=path.read_bytes()
    assert sha256(data).hexdigest()=='7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca'
    source=data.decode().splitlines()
    assert len(source)==515
    for line,table in IDS.items():
        assert source[line-1]==table
    print('Both IDs agree with the pinned 515-machine snapshot.')
ops={m:[('1RZ' if t=='---' else t) for pair in table.split('_')
        for t in (pair[:3],pair[3:])] for m,table in IDS.items()}

def cells(l,r,h):
    return {i+h-len(l) for i,c in enumerate(l+r) if c=='1'}

def raw(line,cfg,dt):
    l,q,r=cfg
    x=cells(l,r,0)
    h=0
    trs=ops[line]
    for j in range(dt):
        if q=='Z':
            raise AssertionError(('early',j,cfg))
        w,d,q=trs[2*(ord(q)-65)+(h in x)]
        if w=='1': x.add(h)
        else: x.discard(h)
        h+=1 if d=='R' else -1
    return h,q,x

def compare(line,cfg,expected,dt,dx):
    out=raw(line,cfg,dt)
    l,q,r=expected
    assert out==(dx,q,cells(l,r,dx)),(line,cfg,expected,dt,dx,out[:2])

def one(line,s,f):
    ns,dt,dx=f(*s)
    out=terminal(line,s) if ns is None else tape(line,ns)
    compare(line,tape(line,s),out,dt,dx)
    return ns is None

def grid():
    for line in IDS:
        start,t,h=START[line]
        compare(line,('','A',''),tape(line,start),t,h)
    for line,f,states in (
        (447,tick447,product(range(1,64,2),range(72),[0])),
        (32,single32,product(range(11),range(17),range(20))),
        (32,tick32,product(range(65),range(28),range(2)))):
        hits=0
        for n,s in enumerate(states,1):
            hits+=one(line,s,f)
        print('raw grid',f.__name__,n,'including gates',hits)
        assert hits>0
    for line,limit in [(32,190),(447,220)]:
        n,s,t,h,halted=orbit(line,limit)
        assert not halted
        compare(line,('','A',''),tape(line,s),t,h)
        print('raw blank',line,n,s,t,h)

def cpp():
    for line in IDS:
        f=tick[line]
        s,t,h=START[line]
        n=1000000
        stride=10000
        exes=[[str(binpath/'search'),str(line)]]
        exes.append([str(binpath/('fold' if line==447 else 'skew'))])
        if line==32: exes.append([str(binpath/'quick32')])
        outputs=[iter(check_output(e+[str(n),str(stride)],text=True).splitlines()) for e in exes]
        for i in range(1,n+1):
            s,dt,dh=f(*s)
            t+=dt
            h+=dh
            if not i%stride:
                for output in outputs:
                    assert next(output).split()[:6]==['AT',*map(str,(line,i,*s))]
        print('C++ matching',line,n,s,'steps',t,'head',h)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--snapshot',type=Path,help='Also require an exact copy of BB6_holdouts_515.txt.')
    snapshot(parser.parse_args().snapshot)
    grid()
    cpp()
