"""Cross-check two analogous seven events by the full reader and terminal map."""
from formula import WARM,SEEDS,produce,fib
from tail import checkphase,UNIT,WINDOW,P
from search import Reader,Bounds,synchronize
from deep import warm

def run():
    if not __debug__:raise RuntimeError('enable assertions')
    seed=SEEDS[135]
    prefix,q,runs,_,_=produce(seed,limit=1200,warm=WARM)
    n,t,p,_=warm(seed,prefix)
    b=Bounds(q)
    synchronize(b)
    reader=Reader(b,n,t,p)
    stream=seed[2]+prefix
    matched=[]
    for j,rec in enumerate(runs):
        if rec.d==7 and rec.level in (296,1178):
            r=rec.level
            k={296:141,1178:550}[r]
            D=sum(stream[:k])
            E,rem=divmod(3*(fib(r+4)-D-9)-(r-1)-4*k,2)
            assert rem==0 and E-4599+2==rec.exponent
            assert runs[j-4].pairs>WINDOW and runs[j-4].parity==0
            assert [(u.d,u.parity) for u in runs[j-3:j]]==[(1,1),(1,0),(1,0)]
            assert reader.p==0 and reader.y<8*P
            phase=((E-4599)*b.L*UNIT//P)%(6*UNIT)
            stop,t,gap=checkphase(b,phase,False)
            assert not stop and t==reader.t
            assert abs(gap-(reader.y-t*P-b.gate[7]))<=2*P//UNIT
            print('Matched level',r,'input',k,'t',t,'millionths y proxy',reader.y*10**6//P)
            matched.append(r)
        if rec.pairs:reader.pairs(rec.parity,rec.pairs)
        else:reader.advance(rec.d,rec.parity)
    assert matched==[296,1178]

if __name__=='__main__':run()
