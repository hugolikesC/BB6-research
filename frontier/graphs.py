"""Forget only the initial state. Do not transfer halting across distinct starts."""
from pathlib import Path
from collections import defaultdict,Counter
import csv,itertools
top=Path(__file__).resolve().parent
abc='ABCDEF'
def canon(m,start,mirror):
    rows=m.split('_')
    order=[start];data=[]
    for q in order:
        d=rows[abc.index(q)]
        moves=[]
        for part in (d[:3],d[3:]):
            if part=='---':moves.append(part);continue
            w,h,s=part
            if s not in order: order.append(s)
            if mirror:h={'L':'R','R':'L'}[h]
            moves.append(w+h+abc[order.index(s)])
        data.append(''.join(moves))
    if len(order)==6:
        return '_'.join(data),''.join(order),mirror

def key(m):
    ans=min(filter(bool,(canon(m,s,f) for s in abc for f in (False,True))))
    return ans

def rename(m,word,mirror):
    d=m.split('_')
    order={s:q for s,q in zip(abc,word)}
    out=['']*6
    for q,row in zip(abc,d):
        for part in (row[:3],row[3:]):
            if part=='---':new=part
            else:
                w,h,r=part
                new=w+({'L':'R','R':'L'}[h] if mirror else h)+order[r]
            out[abc.index(order[q])]+=new
    return '_'.join(out)

def collect():
    H=(top/'../sources/515.txt').read_text().splitlines()
    g=defaultdict(list)
    for i,m in enumerate(H,1):
        k,perm,flip=key(m)
        assert rename(k,perm,flip)==m
        g[k].append((i,perm,flip))
    res=[]
    for k,v in sorted(g.items(),key=lambda x:(-len(x[1]),x[1][0][0])):
        seeds=list(v)
        for i,p,f in v:
            # Map the states of member i into the chosen representative.
            _,p0,f0=v[0]
            word=''.join(p0[p.index(a)] for a in abc)
            assert rename(H[i-1],word,f!=f0)==H[v[0][0]-1]
            res.append((i,v[0][0],len(v),word,word[0],int(f!=f0),k))
    return res,g

if __name__=='__main__':
    rows,g=collect()
    with (top/'graphs.csv').open('w',newline='') as fp:
        w=csv.writer(fp,lineterminator='\n')
        w.writerow('line representative class_size map_into_representative transformed_start reflected canonical_graph'.split())
        w.writerows(sorted(rows))
    print(len(g),'graphs',Counter(map(len,g.values())))
    print([[i for i,_,_ in v] for v in g.values() if len(v)>1])
