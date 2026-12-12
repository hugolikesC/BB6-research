"""Conservative raw transition lower bounds from finite return checkpoints.

Default reads the public checkpoints.tsv. --collect converts the four search
outputs to that format. --replay reruns the actual C++ searches, one at a time.
See PREFIX.md for the proof and RESULT.md for start and stride conventions.
"""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import check_output
from timed import tick, START

root=Path(__file__).resolve().parent
header='program tag line returns a_or_m b k'.split()
# program, line number, stride, starting checkpoint (in log order)
specs={
    'fold': ('fold',447,10**11,(0,1,0,0)),
    'search32': ('search',32,10**10,(0,0,2,0)),
    'overlap32': ('skew',32,10**10,(0,0,2,0)),
    'skew': ('skew',32,5*10**10,(70*10**9,41448708804,98551159798,1)),
}

def lower(line,n,m,b,k):
    if line==447:
        size,inc,initial=m+b,4,1
        block=(initial+inc*n).bit_length()+2
    else:
        size,inc,initial=m+b+2*k,5,2
        block=3*(initial+inc*n).bit_length()+8
    length=min(n,size//(3*inc))
    minimum=size-inc*length
    if minimum<100: return (0,0,0,0)
    costly=(3*minimum//10)**2//2 if line==447 else 6*(minimum//8)**2
    return ((length//block)*costly,length,block,minimum)

def output_rows(body):
    rows=[]
    if not body.endswith('\n'):
        raise ValueError('Incomplete search output')
    for row in body.splitlines():
        tag,line,n,a,b,k,_seconds=row.split()
        rows.append((tag,*map(int,(line,n,a,b,k))))
    return rows

def read(collect):
    if collect:
        return {key:output_rows((root/(key+'.log')).read_text()) for key in specs}
    lines=(root/'checkpoints.tsv').read_text().splitlines()
    assert lines[0].split()==header
    batches={key:[] for key in specs}
    for row in lines[1:]:
        key,tag,*nums=row.split('\t')
        assert len(nums)==5
        batches[key].append((tag,*map(int,nums)))
    return batches

def validate(batches):
    # These are consistency tests only. --replay also checks all intervals.
    for key,(_,line,stride,start) in specs.items():
        n,a,b,k=start
        if n==0: assert (a,b,k)==START[line][0]
        rows=batches[key]
        assert rows
        for i,(tag,l,end,m,v,j) in enumerate(rows):
            assert l==line and min(m,v,j)>=0
            assert tag in ('AT','GATE') and n<=end<=n+stride
            if i+1<len(rows):
                assert tag=='AT' and end==n+stride
            if line==447:
                assert m%2 and j==0 and (not v or m%4==3)
                assert m+v<=a+b+4*(end-n)
            else:
                assert j<=1 and (m if j else v)%2==0
                assert m+v+2*j<=a+b+2*k+5*(end-n)
            assert (tick[line](m,v,j)[0] is None)==(tag=='GATE'), (line,end,tag)
            n,a,b,k=end,m,v,j
    assert batches['overlap32']==batches['search32']
    assert batches['overlap32'][-1]==('AT',32,*specs['skew'][3])

def replay(batches):
    for key,(prog,line,stride,start) in specs.items():
        rows=batches[key]
        tag,_,n,*_=rows[-1]
        args=[str(root/'.build'/prog)]
        if prog=='search': args.append(str(line))
        # Checking a gate requires asking for at least one more return.
        goal=n+int(tag=='GATE')
        args+=list(map(str,(goal,min(goal,stride))))
        if start[0]: args+=list(map(str,start))
        print('Replaying',key,'through',goal,flush=True)
        actual=output_rows(check_output(args,text=True))
        assert actual==rows,(actual[-1],rows[-1])
        print('Matched',len(rows),'checkpoints.',flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization so assertions are active.')
    p=ArgumentParser(description=__doc__)
    options=p.add_mutually_exclusive_group()
    options.add_argument('--collect',action='store_true',help='Read the four .log outputs and emit TSV.')
    options.add_argument('--replay',action='store_true',help='Run every saved prefix from the start. Slow.')
    args=p.parse_args()
    batches=read(args.collect)
    validate(batches)
    if args.collect:
        print(*header,sep='\t')
        for key,rows in batches.items():
            for row in rows: print(key,*row,sep='\t')
    else:
        for key in ('fold','skew'):
            tag,*values=batches[key][-1]
            print(tag,*values,'bound, suffix length, block width, minimum size',*lower(*values))
        if args.replay: replay(batches)
