"""Build or check a sufficient partition of 20 even pairs. No floating point."""
from pathlib import Path
import re
source=(Path(__file__).resolve().parents[2]/'review/orbit295/Geo295.lean').read_text()
P,M,D=(int(re.search(r'def '+name+r' : Int := (\d+)',source).group(1)) for name in ['P','M','D3'])
tax=(1,1,2,0,0,0)
def walk(r,y,k=20):
    width=M
    for b in [2,1]*k:
        cuts=[D+M,D-M] if b==2 else [M]
        k=1
        for t in cuts:
            if y<t:
                k+=1
                width=min(width,t-y)
        d=tax[(r+k)%6]
        r=(r+k+d)%6
        y+=(k+d)*M-b*P
        assert y>=0
    return (r,y,d),width

def sections(r):
    f=0
    out=[]
    while f<M:
        states=[walk((r+i)%6,f+i*M) for i in range(5)]
        ret=states[0][0]
        assert all(s==ret for s,w in states)
        w=min([M-f]+[u for _,u in states])
        assert 0<=ret[1] and ret[1]+w<=5*M and w>0
        out.append((f,w,*ret))
        f+=w
    return out
if __name__=='__main__':
    for i in range(6):
        rows=sections(i)
        print(i,len(rows),min(x[1] for x in rows)*10000//M)
