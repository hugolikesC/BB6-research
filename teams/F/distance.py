from itertools import permutations
from collections import Counter
from inspect_starts import M, rules
def relabel(t,perm,mirror):
    src=rules(t)
    res=[]
    for i,q in enumerate(perm):
        r=''
        for x in '01':
            y,d,s=src[q+x]
            if s=='Z': r+='---';continue
            if mirror:d='R' if d=='L' else 'L'
            r+=y+d+chr(65+perm.index(s))
        res.append(r)
    return '_'.join(res)
def enc(t):
    return tuple(rules(t).values())
if __name__=='__main__':
    v=[(perm,d,enc(relabel(M,perm,d))) for perm in permutations('ABCDEF') for d in (0,1)]
    for m in ('ABCDEF','A','ABDEF'):
        def least(c):
            return min((sum(x!=y for x,y in zip(t,c)),p,d) for p,d,t in v if p[0] in m)
        tr=[(least(enc(t)),k,t) for k,t in enumerate(open('../../sources/515.txt').read().split(),1)]
        print(m,Counter(t[0][0] for t in tr))
        for r,k,t in sorted(tr)[:6]: print(r,k,t)
