"""Reconstruct the shifted 4-item warm prefix and the fixed-point tables."""
from collections import deque
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'family'))
import replay

def anchor():
    items=deque([4,12,26,49])
    n,x,a,b=2,6,1,3
    total=sum(items)
    count=0
    reader=replay.Exact(4,1)
    for v in items: reader.take(v)
    def emit(v):
        nonlocal total,count
        total+=v
        items.append(v)
        reader.take(v)
        count+=1
    while count<20480:
        c=a+b+2
        z=b+c+2
        if x>b+1:
            emit(total+x-1)
            n,x,a,b=n+1,x-b-1,b,c
        elif x==b+1:
            v=items.popleft()
            emit(total+z)
            total-=v
            x=v+b+3
        elif x>=2:
            emit(3*total+b+x-3)
            emit(total+x+a+2)
            x+=2
        else:
            v=items[0]
            items[0]+=1
            if v<b:
                emit(3*total+b-2*v-2)
                total+=1
                emit(total+a+2)
                x=2
            else:
                assert b+2<=v
                emit(total)
                total-=v
                if v<=z-2:
                    emit(3*total+c+v-b-3)
                    total+=v+1
                    x=2
                else:
                    assert z+1<=v<=2*z-2
                    emit(total+v-b-1)
                    emit(7*total+b+3*v-6)
                    total+=v+1
                    emit(total+a+4)
                    x=4
    assert count==20480 and sum(items)==total and total.bit_length()==30715
    assert (reader.n,reader.t)==(48586,1)
    print('warm',count,reader.n,reader.t,'writer',n,x,a,b,'q mod 2',total%2,flush=True)
    return total

if __name__=='__main__':
    q=anchor()
    bits=26880
    scale=replay.Scale(q,(bits-512)//2)
    P,M,A,D,C=scale.S,scale.M,scale.A,scale.D,scale.C
    L=C-A+5*M
    H=2**13050
    assert P==1<<bits
    source=Path('../orbit295/Geo295.lean').read_text()
    import re
    for name,x in [('P',P),('M',M),('A',A),('D3',D[2]),('D7',D[3]),('C',C),('L',L),('q',q)]:
        source=re.sub(f'def {name} : (Int|Nat) := [0-9]+',lambda m:f'def {name} : {m[1]} := {x}',source)
    source=source.replace('2^850','2^13050').replace('7000 ≤ n','48000 ≤ n')
    Path('Geo295.lean').write_text(source)
    print('precision',bits,'gap',scale.gapbits,flush=True)
