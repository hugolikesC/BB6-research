"""Apply independently checked lockstep odometer modules on lines 67 and 237."""
import json
import sys
from guard import FIRST, IMAGE, read, need

CERT = read()
TABLE = []
for row in FIRST.split('_'):
    for x in (row[:3],row[3:]):
        if x=='---':
            x = '1RZ'
        TABLE.append((int(x[0]), 1 if x[1]=='R' else -1, 'ABCDEFZ'.index(x[2])))


def bits(w):
    return int(w[::-1],2)


def compile_left(row):
    z, o, g, _, _, low, t, a, u, b, v = row
    width = len(z)
    z, o = int(z,2), int(o,2)
    return (len(g), int(g,2), width, z, o, (z ^ o).bit_length()-1,
            (1 << (width-low))-1, t+u+v, a+b)


POPCOUNT = int.bit_count if hasattr(int,'bit_count') else lambda n: bin(n).count('1')


def decode_left(w,rule):
    n,g,d,z,o,k,last,_,_ = rule
    if w&((1<<n)-1)!=g:
        return 0,0
    w >>= n
    m = (1<<d)-1
    x = 0
    for j in range(4096):
        sym = w&m
        if sym==o:
            x |= 1<<j
        elif sym!=z:
            # At the highest zero digit the pivot only reads a suffix.
            return x,j+int((sym^z)&last==0)
        w >>= d
    return x,4096


def flipped(w,x,n,position):
    changed = x^(x+n)
    while changed:
        i = (changed&-changed).bit_length()-1
        w ^= 1<<position(i)
        changed &= changed-1
    return w


def carry(x,n):
    return n+POPCOUNT(x)-POPCOUNT(x+n)


class Engine:
    def __init__(self,left,right):
        self.guards = [compile_left(r) for r in left]
        z,o,self.stop,self.fwd,self.back = right[0]
        self.rw = len(z)
        self.zero,self.one = bits(z),bits(o)
        self.rshift = (self.zero^self.one).bit_length()-1
        self.spacers = [(len(w),bits(w),f+r) for w,f,r in right[1:]]
        need(all(code for _,code,_ in self.spacers), 'zero tail would repeat indefinitely')

    def decode_right(self,w,n):
        y = shift = 0
        positions, fees = [], []
        mask = (1<<self.rw)-1
        zero, one = self.zero,self.one
        while len(positions)<n:
            symbol = w&mask
            if symbol in (zero,one):
                if symbol==one:
                    y |= 1<<len(positions)
                positions.append(shift+self.rshift)
                w >>= self.rw
                shift += self.rw
            else:
                for d,code,cost in self.spacers:
                    if w&((1<<d)-1)==code:
                        fees.append((len(positions),cost))
                        w >>= d
                        shift += d
                        break
                else:
                    break
        return y,positions,fees

    def jump(self,l,r,remaining):
        best = None
        for index,rule in enumerate(self.guards):
            x,width = decode_left(l,rule)
            available = (1<<width)-1-x
            if not available:
                continue
            y,positions,fees = self.decode_right(r,width)
            limit = min(available,(1<<len(positions))-1-y)
            if not limit:
                continue
            g,_,d,_,_,k,_,base,rate = rule

            def ticks(n):
                fee = sum(c*(((y+n)>>i)-(y>>i)) for i,c in fees)
                return (base+self.stop)*n+rate*carry(x,n)+(self.fwd+self.back)*carry(y,n)+fee

            if ticks(limit)>remaining:
                lo,hi = 0,limit
                while hi-lo>1:
                    mid = (lo+hi)//2
                    if ticks(mid)<=remaining:
                        lo = mid
                    else:
                        hi = mid
                limit = lo
            if limit:
                dt = ticks(limit)
                if best is None or best[0]<dt:
                    best = (dt,index,limit,
                            flipped(l,x,limit,lambda i:g+d*i+k),
                            flipped(r,y,limit,positions.__getitem__))
        return best

jump = Engine(CERT['left'],CERT['right']).jump


def run(line,budget,log=None,max_raw=1000000):
    need(line in (67,237) and budget>=0,'expected line 67 or 237 and nonnegative cutoff')
    q = 0 if line==67 else 3
    l = r = p = t = raw = gap = groups = returns = 0
    while t<budget and q!=6:
        a = jump(l,r,budget-t) if q==0 else None
        if a:
            dt,index,n,l,r = a
            if log is not None:
                log.append([gap,index,n])
            groups += 1
            returns += n
            t += dt
            gap = 0
            continue
        if raw>=max_raw:
            raise ValueError('inconclusive raw work limit')
        mark,direction,q = TABLE[2*q+(r&1)]
        if q==6 and line==237:
            direction = -1  # normalized --- is 1RZ in the original table
        if direction>0:
            l = (l<<1)|mark
            r >>= 1
        else:
            r = ((r&~1)|mark)<<1 | (l&1)
            l >>= 1
        p += direction
        t += 1
        raw += 1
        gap += 1
    if log is not None:
        log.append([gap])
    state = 'ABCDEFZ'[q]
    nleft = l.bit_length()
    word = (bin(l)[2:] if l else '')+bin(r)[:1:-1]
    lo = p-nleft+len(word)-len(word.lstrip('0'))
    word = word.strip('0')
    hi = lo+len(word)-1
    if line==237:
        lo,hi,p,word = -hi,-lo,-p,word[::-1]
        if q!=6:
            state = chr(65+IMAGE.index(state))
    if not word:
        lo,hi,word = 0,-1,'.'
    result = [line,t,state,p,word.count('1'),lo,hi,word]
    return result,dict(literal=raw,skipped=t-raw,batches=groups,returns=returns)


def main():
    need(len(sys.argv)==2 and sys.argv[1] in ('query','trace'), 'usage: paired.py query|trace')
    for request in sys.stdin:
        line,budget = map(int,request.split())
        trace = [] if sys.argv[1]=='trace' else None
        result,stats = run(line,budget,trace)
        if trace is None:
            print(*result,*(f'{k}={v}' for k,v in stats.items()))
        else:
            print(json.dumps([line,budget,trace,result],separators=(',',':')))


if __name__=='__main__':
    main()
