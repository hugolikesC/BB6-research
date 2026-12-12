"""Build all grouped inputs and translate outputs back to the original table."""
from pathlib import Path
from collections import defaultdict
import argparse,csv,subprocess,sys,time
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'frontier'))
from graphs import collect
if not __debug__:raise RuntimeError('Assertions must be enabled')
exe=base/'.tools/tiles'
flat=base/'.tools/flat'
rows=(base/'sources/515.txt').read_text().splitlines()
ab='ABCDEF'
header='line steps state position minimum maximum ones visited_mask sample calls literal_ticks cache_hits cached_steps cycle_steps cross_hits cross_steps words exits'.split()
def measured(inputs,cap=120000,work=3000000,full=False,depth=None):
    args=[exe if depth is None else flat,str(cap),str(work),'full' if full else 'sample']
    if depth is not None:args.append(str(depth))
    raw=''.join(' '.join(map(str,inp))+'\n' for inp in inputs)
    now=time.monotonic()
    ans=subprocess.run(args,input=raw,capture_output=True,text=True)
    if ans.returncode:raise ValueError(ans.stderr)
    out=[line.split('\t')for line in ans.stdout.splitlines()]
    assert len(out)==len(inputs)
    return out,time.monotonic()-now
def translate(rec,perm,flip):
    # The common table uses 1RZ. This reflects to 1LZ on a reflected input.
    i,t,q,p,lo,hi,n,m,s,*etc=rec
    p,lo,hi,m=map(int,(p,lo,hi,m))
    q='Z' if q=='Z' else ab[perm.index(q)]
    mask=sum(((m>>(2*ab.index(a)))&3)<<(2*j) for j,a in enumerate(perm))
    if flip:p,lo,hi,s=-p,-hi,-lo,s[::-1]
    return [i,t,q,str(p),str(lo),str(hi),n,str(mask),s,*etc]
def main(limit,cap,work,only,outfile,isolated,depth):
    index,_=collect()
    groups=defaultdict(list)
    for i,rep,size,word,q,f,k in index:
        if not only or i in only:groups[rep].append((i,word,q,f))
    runs=[];info={}
    for rep,group in sorted(groups.items()):
        for i,perm,q,f in sorted(group):
            if isolated:rep=i;perm=ab;q='A';f=0
            runs.append((i,rows[rep-1],q.lower() if f else q,limit))
            info[i]=perm,f
    answers,secs=measured(runs,cap,work,depth=depth)
    checked=0;compared=0;totals=[0]*7;excluded=[];table=[]
    if limit==10000000:
        ref=list(csv.reader((base/'frontier/tested.tsv').open(),delimiter='\t'))
    for x,y in zip(answers,runs):
        i=int(x[0])
        assert i==y[0]
        if x[1]=='LIMIT':
            excluded.append(i);table.append([i,'LIMIT']+['']*(len(header)-2))
            continue
        a=translate(x,*info[i])
        assert len(a)==len(header)
        assert int(a[1])==sum(map(int,[a[10],a[12],a[13]]))
        if limit==10000000:
            r=ref[i-1]
            assert r[0]==rows[i-1]
            truth=r[1:7]+r[10:12]
            assert a[1:9]==truth,(i,a[1:9],truth)
            compared+=1
        for k in range(7):totals[k]+=int(a[9+k])
        checked+=1;table.append(a)
    print('Groups',len(groups),'requests',len(runs),'completed',checked,'matched against raw ledger',compared,'seconds',round(secs,4))
    print('Counters',dict(zip(header[9:16],totals)))
    print('Resource cutoff',len(excluded),excluded[:20])
    if outfile:
        with Path(outfile).open('w') as f:
            w=csv.writer(f,lineterminator='\n')
            w.writerow(header);w.writerows(sorted(table,key=lambda a:int(a[0])))
if __name__=='__main__':
    x=argparse.ArgumentParser()
    x.add_argument('--steps',type=int,default=10000000)
    x.add_argument('--cap',type=int)
    x.add_argument('--work',type=int)
    x.add_argument('--flat',type=int,choices=range(4),help='use 8 * 2^H bit literal tiles at depth H')
    x.add_argument('--only',type=int,nargs='+')
    x.add_argument('--output')
    x.add_argument('--isolated',action='store_true')
    args=x.parse_args()
    main(args.steps,args.cap or (120000 if args.flat is None else 1000000),
         args.work or (3000000 if args.flat is None else 30000000),
         args.only,args.output,args.isolated,args.flat)
