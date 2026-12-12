"""Replay independent histories for the narrow-tape certificates.

The summary for a segment describes the symbols required on every cell
it reads and the values it writes there. Its coordinates are *relative
to the start*, with the most significant bit at the left. Arbitrary tape
outside the read interval is untouched. Concatenation checks the overlap.
"""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import sys, subprocess, csv, re, json

if not __debug__: raise SystemExit('Python assertions must be enabled')
here=Path(__file__).resolve().parent
root=here.parents[1]
T=1<<60
tables=(root/'sources/515.txt').read_text().splitlines()
assert len(tables)==len(set(tables))==515
assert sha256((root/'sources/515.txt').read_bytes()).hexdigest()=='7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca'
def rows(p):
    with p.open() as f:return list(csv.DictReader(f,delimiter='\t'))

def derive(ident,proof):
    table=tables[ident-1]
    literals=re.findall(r'[01][LR][A-FZ]',table.replace('---','1RZ'))
    assert len(literals)==12
    parts=[None]
    for j,(bit,way,q) in enumerate(literals):
        # initial, final, time, head, [left,end), input, output, active slots
        parts.append(('ABCDEF'[j//2],q,1,1 if way=='R' else -1,0,1,j%2,int(bit),1<<j))
    lines=proof.decode('ascii').splitlines()
    assert lines[0]==f'path1 {ident} {table} A {T} 0'
    for line in lines[1:-1]:
        i,j=map(int,line.split())
        assert 0<i<len(parts) and 0<j<len(parts)
        a,b,u,d,l,h,x,y,m=parts[i]
        t,c,v,e,g,r,w,z,n=parts[j]
        assert b==t and u+v<=T
        g+=d; r+=d
        assert l<=r and g<=h
        start=min(g,l)
        end=max(h,r)
        assert end-start<=8192
        # The exact places tested by both segments are their intersection.
        overlap=min(h,r)-max(l,g)
        if overlap:
            mask=(1<<overlap)-1
            assert ((y>>(h-min(h,r)))&mask)==((w>>(r-min(h,r)))&mask)
        # Prefixes/suffixes newly tested by the second supply missing input.
        # Prefixes/suffixes last written by the first remain in the output.
        def paint(old, old_end, patch, begin, finish):
            clear=((1<<(finish-begin))-1)<<(end-finish)
            return ((old<<(end-old_end))&~clear)|(patch<<(end-finish))
        before=paint(w,r,x,l,h)
        after=paint(y,h,z,g,r)
        parts.append((a,c,u+v,d+e,start,end,before,after,m|n))
    last=lines[-1].split()
    assert last[0]=='end' and len(last)==9
    node=int(last[1])
    assert 0<node<len(parts)
    a,c,u,d,l,h,x,y,m=parts[node]
    assert a=='A' and x==0 and u==T and c in 'ABCDEF'
    low=min(l,d)
    high=max(h-1,d)
    cells=('0'*(l-low))+format(y,'0'+str(h-l)+'b')+('0'*(high+1-h))
    ones=cells.count('1')
    assert len(cells)==high-low+1
    assert list(map(int,last[2:]))==[u,'ABCDEF'.index(c),d,low,high,ones,m]
    return (u,c,d,low,high,ones,m,format(int(cells[::-1],2),'x'),len(lines)-2)

def paths():
    local=here/'paths'
    if local.is_dir():
        return lambda i: (local/(str(i)+'.path')).read_bytes()
    zname=root/'certificates/BB6-112-prefixes.zip'
    assert sha256(zname.read_bytes()).hexdigest()==zname.with_suffix('.zip.sha256').read_text().split()[0]
    z=ZipFile(zname)
    return lambda i: z.read('BB6-112-prefixes/review/prefixes/paths/'+str(i)+'.path')

def compare_carries(fixed):
    # The new check starts with blank tape, without using any of the path
    # transcripts or the search program. Compare every absolute marked cell.
    test=root/'teams/S/infer'
    sys.path.insert(0,str(test))
    from guard import FIRST, SECOND, read
    from replay import verify
    assert [tables[i-1] for i in (67,237)]==[FIRST,SECOND]
    cert=read()
    for path,clock in ((test/'returns.jsonl',T),(here/'carry96.jsonl',1<<96)):
        checked=set()
        for line in path.read_text().splitlines():
            record=json.loads(line)
            i,cutoff,program,claim=record
            assert i in (67,237) and i not in checked and cutoff==clock
            checked.add(i)
            answer,raw,batches,hits=verify(record,cert)
            assert answer[1]==clock and answer[2] in 'ABCDEF'
            if clock==T:
                row=next(r for r in fixed if int(r['line'])==i)
                assert tuple(map(str,answer[:5]))==tuple(row[k] for k in ('line','steps','state','head','ones'))
                mask=int(row['tape_hex'],16)
                lo,hi=int(row['minimum']),int(row['maximum'])
                assert mask.bit_length()<=hi-lo+1
                actual={lo+j for j in range(mask.bit_length()) if (mask>>j)&1}
                other={claim[5]+j for j,b in enumerate(claim[7]) if b=='1'}
                assert actual==other
            print('Paired carry',*answer,'literal',raw,'batches',batches,'returns',hits,flush=True)
        assert checked=={67,237}
    print('Carry and path checks agreed on both full tapes at 2^60.',flush=True)


def main():
    get=paths()
    fixed=rows(here/'paths.tsv')
    visited=set()
    joins=0
    for r in fixed:
        i=int(r['line'])
        assert i not in visited and 1<=i<=515 and tables[i-1]==r['table']
        data=get(i)
        assert len(data)==int(r['proof_bytes']) and sha256(data).hexdigest()==r['proof_sha256']
        expected=tuple(r[k] for k in 'steps state head minimum maximum ones visited_mask tape_hex joins'.split())
        answer=derive(i,data)
        assert tuple(map(str,answer))==expected,(i,answer)
        joins+=answer[-1]
        visited.add(i)
    assert len(visited)==24 and joins==372441
    print('Verified',len(visited),'literal-rule programs and',joins,'ordered joins.',flush=True)
    compare_carries(fixed)
    subgroup=rows(root/'review/strips/checked.tsv')
    assert len(subgroup)==88
    for r in subgroup:
        i=int(r['line'])
        assert i not in visited and int(r['steps'])==T and r['state'] in 'ABCDEF'
        visited.add(i)
    subprocess.run([sys.executable,'-B',str(root/'review/strips/check.py')],check=True)
    assert len(visited)==112
    print('PASS. Distinct tables',len(visited),'at',T,'transitions each.')
    print('Sum of the individual clocks',T*len(visited))

if __name__=='__main__':main()

