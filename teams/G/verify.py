#!/usr/bin/env python3
"""Exact finite certificate for the line 295 queue dynamics.

No downloads, nonstandard packages, floating-point arithmetic or unbounded
search. Run python3 verify.py from this directory. See RESULT.md for proof.
"""

from pathlib import Path
from bounds import P, N, Bounds
from source import SEED, Source, B, H

TABLE = '1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---'
HERE = Path(__file__).resolve().parent
WINDOW = 32
CAP = 8*P

def hbit(m):
    return (1+m//3)%2

def delay(m,p):
    return 0 if hbit(m)==p else (2 if m%3==2 else 1)

def first_part(queue):
    """Exact event recurrence through the anchor, no approximations."""
    n,t = 2,0
    for v in queue:
        # First check the zero tests inherited from the previous pop.
        for j in range(t):
            r = n-t+1+j
            b,z = B(r),B(r+2)
            assert r>=3
            assert v+j < b or b+2 <= v+j <= z-2 or z+1 <= v+j <= 2*z-2
        target = H(n)+v+t
        p = (H(n)-t+v)%2
        m = n+1
        while H(m)<=target:
            m += 1
        assert H(m-1)<=target<H(m)
        t = delay(m,p)
        n = m+t
        assert (H(n)-t)%2 == p
    return n,t,p

def synchronize(bounds):
    """Prove synchronization of 32 even pairs by exact interval splitting.

    For fixed p and n modulo 6, a row [lo,hi) labelled j says that the
    final n is the original n plus j. The final y is then forced.
    """
    largest = 0
    for p in (0,1):
        rows = []
        for residue in range(6):
            cells = [(0,CAP,0)]
            e = 0
            for d in (3,1)*WINDOW:
                out = []
                for lo,hi,j in cells:
                    # y_current = y_initial - shift.
                    shift = e*bounds.L-j*P
                    assert lo>=shift
                    cuts = bounds.cut[d]
                    for k in range(len(cuts),0,-1):
                        left = max(lo,shift+cuts[k-1])
                        right = hi if k==1 else min(hi,shift+cuts[k-2])
                        if left>=right:
                            continue
                        move = j+k+delay(residue+j+k,p)
                        assert left==(out[-1][1] if out else 0)
                        if out and out[-1][2]==move:
                            left = out.pop()[0]
                        out.append((left,right,move))
                assert out[-1][1]==CAP
                cells = out
                largest = max(largest,len(out))
                e += d.bit_length()
            for lo,hi,j in cells:
                assert 0<=lo+j*P-e*bounds.L<hi+j*P-e*bounds.L<=CAP
            rows.append(cells)
        # Compare each input to its representative with 0 <= y < P.
        for z,cell in enumerate(rows):
            for lo,hi,j in cell:
                for h in range(lo//P, (hi-1)//P+1):
                    a,b = max(0,lo-h*P),min(P,hi-h*P)
                    for l,r,k in rows[(z-h)%6]:
                        if max(a,l)<min(b,r):
                            assert j+h==k
    return largest

class Reader:
    def __init__(self,bounds,n,t,p):
        self.b = bounds
        self.n,self.t,self.p = n,t,p
        self.y = n*P-bounds.C
        assert self.y >= t*P
        self.cycles = self.synced = self.individual = 0

    def advance(self,d,u):
        self.individual += 1
        self.p ^= u
        k = next(j for j,low in enumerate(self.b.cut[d],1) if self.y>=low)
        self.t = delay(self.n+k,self.p)
        self.n += k+self.t
        self.y += (k+self.t)*P-d.bit_length()*self.b.L
        assert self.y>=self.t*P

    def cycles_above_cuts(self,u,count):
        # Try up to six pairs. Assume k=1 and compute ALL necessary
        # lower bounds for this cycle at its entry point.
        dn = bits = need = 0
        for length in range(1,7):
            for d,p in ((3,self.p^u),(1,self.p)):
                need = max(need, self.b.cut[d][0]-dn*P+bits*self.b.L)
                dn += 1+delay(self.n+dn+1,p)
                bits += d.bit_length()
            if dn%6==0:
                drift = dn*P-bits*self.b.L
                rep = count//length
                if self.y<need:
                    return 0
                if drift<0:
                    rep = min(rep,(self.y-need)//(-drift)+1)
                if rep:
                    assert self.y+min(0,(rep-1)*drift)>=need
                    self.n += rep*dn
                    self.y += rep*drift
                    self.cycles += rep*length
                    return rep*length
                return 0
        return 0

    def pairs(self,u,count):
        # t is not used to advance the map for d<=3. Evaluate the last
        # pair directly to recover t for the next, possibly large, entry.
        assert count>0
        while count>1:
            if self.y>=CAP:
                used = self.cycles_above_cuts(u,count-1)
                if used:
                    count -= used
                    continue
            elif not u and count>2*WINDOW:
                skip = ((count-1)//WINDOW-1)*WINDOW
                shift = self.y-3*skip*self.b.L
                self.n -= shift//P
                self.y = shift%P
                self.synced += skip
                count -= skip
                # Actual and substitute states coincide in (n,y) after
                # WINDOW pairs. Compute those pairs without skipping.
                for _ in range(WINDOW):
                    self.advance(3,0)
                    self.advance(1,0)
                count -= WINDOW
                assert count>=1
                continue
            self.advance(3,u)
            self.advance(1,u)
            count -= 1
        self.advance(3,u)
        self.advance(1,u)

def check(verbose=True):
    if not __debug__:
        raise RuntimeError('Run without -O. The assertions verify the certificate.')
    # A standalone copy checks the same printed table. The snapshot, when
    # distributed separately, supplies the additional source-line check.
    snapshot = HERE.parent.parent/'sources'/'515.txt'
    if snapshot.is_file():
        assert snapshot.read_text().splitlines()[294]==TABLE
    elif verbose:
        print('Using embedded table. The optional 515-line snapshot was not supplied.')
    s = Source()
    b = Bounds(s.anchor)
    cells = synchronize(b)
    n,t,p = first_part(SEED+tuple(s.prefix))
    assert n>4000
    R = Reader(b,n,t,p)
    if verbose:
        print('Line 295',TABLE)
        print('Explicit outputs',len(s.prefix),'anchor bits',s.anchor.bit_length())
        print('Prefix consumed during production',s.popped,'max offset bits',s.max_offset.bit_length())
        print('Log separation certified for 0 <= e < 2^840')
        print('Synchronized window',WINDOW,'pairs, max intervals per row',cells)
        print('Reader at anchor',n,t,p)
    i,e = len(s.prefix),0
    sevens = []
    for run in s.runs:
        assert (i,e)==(run.index,run.exponent)
        assert R.y==R.n*P-b.C-e*b.L and R.y>=R.t*P
        assert (hbit(R.n)-R.t)%2==R.p
        assert e<N and R.n<N
        if run.d==7:
            sevens.append(run.level)
            hit = R.t>0 and R.y-R.t*P < b.gate[7]
            if verbose:
                print('Producer level',run.level,'zero tests',R.t,'HALT' if hit else 'safe')
            if hit:
                assert run==s.runs[-2] and R.t==1
                assert 133*P < (R.y-R.t*P)*100 < 134*P
                assert 160*P < b.gate[7]*100 < 161*P
                if verbose:
                    print('Zero-based output',i)
                    print('Exponent',e)
                    print('Reader halt level',R.n)
                    print('1.33 < y-t < 1.34 < 1.60 < gate < 1.61')
                    print('Pairs skipped by cycles',R.cycles)
                    print('Pairs skipped by synchronization',R.synced)
                    print('Individual map evaluations',R.individual)
                    print('PASS: the queue reaches the prehalt branch.')
                assert 2*(R.cycles+R.synced)+R.individual==i-len(s.prefix)
                return i,e,R.n,sevens
        if run.pairs:
            assert run.d==3
            R.pairs(run.parity, run.pairs)
        else:
            R.advance(run.d, run.parity)
        i += run.size
        e += run.bits
    raise AssertionError('Missing halt')

if __name__=='__main__':
    check()
