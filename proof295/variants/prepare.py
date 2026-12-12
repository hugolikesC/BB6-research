"""Check table reflection, exact alternate startup and initial reader states."""
from pathlib import Path
from search import SEEDS,B

# A word in this dictionary gives the old (line 295) names of A,...,F.
NAMES={125:'CDEABF',135:'DEABCF',295:'ABCDEF'}
CLOCK={125:182882,135:60454,295:53561}
MAIN='1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---'
LABELS='ABCDEF'

def encoded(n,Q,x):
    P,J,U,V='01101','0111','00001','0001'
    t=[V+'011',U+V+J+'011']
    for i in range(2,n+1):t.append(U*B(i)+V+J+t[i-2])
    return ''.join(P*v+J for v in reversed(Q))+P*x+U+t[n]

def check(row):
    lines=(Path(__file__).resolve().parents[2]/'sources'/'515.txt').read_text().splitlines()
    assert lines[294]==MAIN
    name=NAMES[row]
    assert sorted(name)==list(LABELS)
    back={q:c for c,q in zip(LABELS,name)}
    actual=lines[row-1]
    mirrored=row!=295
    sd={'R':'L','L':'R'} if mirrored else {'R':'R','L':'L'}
    table={}
    for i,q in enumerate(name):
        for r in range(2):
            old=MAIN.split('_')[LABELS.index(q)][r*3:r*3+3]
            expected='---' if old=='---' else old[0]+sd[old[1]]+back[old[2]]
            action=actual.split('_')[i][r*3:r*3+3]
            assert action==expected
            table[LABELS[i],r]=action
    tape=set()
    pos,state=0,'A'
    for _ in range(CLOCK[row]):
        w,d,state=table[state,int(pos in tape)]
        assert state!='-'
        if w=='1':tape.add(pos)
        else:tape.discard(pos)
        pos+=1 if d=='R' else -1
    n,x,Q,j,t=SEEDS[row]
    assert len(Q)>=4 and all(v>=1 for v in Q) and n>=1 and x>=1 and (n!=1 or x>=3)
    word=encoded(n,Q,x)
    sign=1 if mirrored else -1
    assert state==back['C'] and pos not in tape
    assert tape=={pos+sign*(i+1) for i,v in enumerate(word) if v=='1'}
    actions=[]
    while x>1 and x!=B(n)+1:
        if x>B(n)+1:
            actions.append('up')
            x-=B(n)+1
            n+=1
        else:
            assert n>=2 and 2<=x<=B(n)
            actions.append('pair')
            x+=2
    assert (t==0 and x==B(n)+1 and j==n) or (x==1 and n==j-t+1)
    assert 0<=t<=2 and t+2<=j
    assert not t or B(j)%2==1
    assert t!=2 or B(j-1)%2==0
    print('seed',row,'clock',CLOCK[row],'state',state,'position',pos,'word length',len(word),
          'reader',j,t,'via',actions)
if __name__=='__main__':
    if not __debug__:raise ValueError('checks need assertions')
    for row in NAMES:check(row)
