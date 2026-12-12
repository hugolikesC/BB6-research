"""Exact integer-word simulator for holdouts 136, 472 and 481.

Y_k=(10)^k 1 is token k. Token -1 is the marker 00. Left groups are pairs
(a,g) denoting 1^a 0^g. In each stack the last item is nearest to the head.
Every turn begins and ends in state D of the line-136 labelling. A rejected
word is inconclusive. Run without -O to retain the domain checks.
"""
from basis import STARTS, M, model, verify_starts
from pathlib import Path
if not __debug__:
    raise RuntimeError("This verifier needs assertions enabled.")
SEEDS={136:(10,0,1),472:(13,1,2),481:(15,1,3)}

class Turn:
    def __init__(self,line):
        self.line=line
        self.t,self.p,n=SEEDS[line]
        self.L=[(3,2)]
        self.R=[0]*n
        self.turns=0

    def words(self):
        left=''.join('1'*a+'0'*g for a,g in reversed(self.L)).rstrip('0')
        right=''.join('00' if k<0 else '10'*k+'1' for k in reversed(self.R)).rstrip('0')
        return left,right

    def ones(self):
        l,r=self.words()
        return {self.p-1-i for i,b in enumerate(l) if b=='1'}|{self.p+i for i,b in enumerate(r) if b=='1'}

    def step(self):
        L,R=self.L,self.R
        t,p=self.t,self.p
        pending=False
        while True:
            a,g=L.pop()
            assert a>=1 and g in (1,2)
            if not R:
                t+=a+10; p-=a+2
                R.extend([0]*(a+2))
                if g==2:L.append((0,1))
                break
            k=R.pop()
            if k==-1:
                assert R and R.pop()==0 and R
                h=R.pop()
                if h==0:
                    assert R and R[-1]>=0
                    t+=12; p+=4
                else:
                    assert h==1 and R and R[-1]>=0
                    t+=14; p+=4; R[-1]+=1
                L.append((a+4,g));continue
            if k==0 and not R:
                assert a>=2
                t+=19;p+=1
                L.append((a+1,g));R.extend([0,0,0]);continue
            if k==0 and R[-1]>=0:
                t+=1;p-=1;L.append((a,g))
                value=R.pop()
                assert value in (0,1),('unhandled 11(01)^k',value,self.turns,self.t)
                pending=value==1
                break
            assert k>=0 and a>=3
            t+=5+2*k;p+=1+2*k
            L.extend(((a-2,g),(2*k+1,2)))
        while True:
            a,g=L.pop() if L else (0,2)
            n=a//2
            t+=10*n;p-=2*n
            if n:
                if pending:
                    R.extend((0,-1,n-1));pending=False
                elif not R:R.append(n-1)
                else:
                    assert R[-1]>=0
                    R[-1]+=n
            assert not pending
            if a%2==0:
                t+=3;p+=3
                if g==2 or not L:L.append((3,1 if L else 2))
                else:
                    h,y=L.pop()
                    L.append((h+3,y))
                break
            h=0
            if g==1 and L:
                h,y=L.pop()
                if y==2 and L:L.append((0,1))
            t+=h+5;p-=h+3
            R.append(1)
            R.extend([0]*h)
        self.t,self.p=t,p
        self.turns+=1

def raw_compare(line,limit):
    """Literal comparison using the *original*, separately relabelled table."""
    f=Path(__file__).resolve().parents[1]/'sources/515.txt'
    table=model(f.read_text().splitlines()[line-1])
    label={136:'ABCDEF',472:'DEABCF',481:'CDEABF'}[line]
    a=Turn(line)
    q,p,t,ones='A',0,0,set()
    while True:
        while t<a.t:
            assert q!='Z'
            w,d,q=table[q,'1' if p in ones else '0']
            if w=='1':ones.add(p)
            else:ones.discard(p)
            p+=1 if d=='R' else -1
            t+=1
        assert label[ord(q)-65]=='D' and p==a.p and ones==a.ones(), (line,a.turns,t,p,a.p)
        if t>=limit:break
        a.step()
    print(f'{line} PASS raw comparison at {a.turns+1} complete configurations through step {t}')

if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--raw',type=int,default=1000000)
    cli.add_argument('--turns',type=int,default=1000)
    cli.add_argument('--line',type=int,choices=list(STARTS))
    args=cli.parse_args()
    verify_starts()
    for i in [args.line] if args.line else STARTS:
        if args.raw:raw_compare(i,args.raw)
        a=Turn(i)
        for _ in range(args.turns):a.step()
        print(f'{i}  turns={a.turns}  steps={a.t}  head={a.p}  marks={len(a.ones())}')
