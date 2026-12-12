"""Use a certified early reader to locate the next multiplier-seven level.

The first records after the warm prefix in the *input* here were generated
very early. Their zero-test effects occur at much larger producer levels.
"""
from search import SEEDS,produce,B,delay,hbit,Reader,Bounds,P,N,initial_tests
import verify
class Located(Exception):pass
class Limit(Exception):pass
class Future(Reader):
    def advance(self,d,u):
        if self.individual>500000:raise Limit('many unskipped steps')
        if self.t:
            g=self.y-self.t*P-self.b.gate[d]
            if g<0: raise ArithmeticError(('early halt',self.n,self.t,d))
            # Above z at the first pending test. Later tests are easier.
            if g<self.b.L:
                print('level',self.n-self.t+1,'reader n',self.n,'delay',self.t,
                      'd',d,'margin x1000',g*1000//P,flush=True)
                raise Located
        self.i+=1
        super().advance(d,u)
    def pairs(self,u,count):
        assert count>0
        while count>0:
            if self.y>=8*P:
                n=self.n%6
                used=self.cycles_above_cuts(u,count)
                if used:
                    # The forced k=1 cut on each half is D_d+1,
                    # so even an incoming delay 2 cannot generate a large row.
                    # Reconstruct the final delay from one period of the cycle.
                    old=n
                    for length in range(1,7):
                        for p in (self.p^u,self.p):
                            t=delay(n+1,p)
                            n+=1+t
                        if n%6==old:break
                    assert n%6==old==self.n%6 and used%length==0
                    self.t=t
                    self.i+=2*used
                    count-=used
                    continue
            self.advance(3,u)
            self.advance(1,u)
            count-=1

def find(row):
    seed=SEEDS[row]
    prefix,q,runs,maxo,p=produce(seed,limit=1200,warm=3072)
    assert maxo<N
    n,t,p,checks=initial_tests(seed,prefix)
    f=Future(Bounds(q),n,t,p)
    f.i=len(prefix)+len(seed[2])
    for rec in runs:
        assert rec.index+len(seed[2])==f.i
        assert f.y==f.n*P-f.b.C-rec.exponent*f.b.L
        assert f.y>=f.t*P and (hbit(f.n)-f.t)%2==f.p
        assert rec.exponent<N and f.n<N
        try:
            if rec.pairs:f.pairs(rec.parity,rec.pairs)
            else:f.advance(rec.d,rec.parity)
        except (Located,Limit) as err:
            print(row,type(err).__name__,str(err),'entry',f.i,'history level',rec.level,
                  'direct',f.individual,'cycles',f.cycles,flush=True)
            return
    print('nothing through',f.n)
if __name__=='__main__':
    for row in [125,135]:find(row)
