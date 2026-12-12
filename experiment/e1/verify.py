"""Separate verifier. No imports from the discovery implementation.

Tape words are stacks in reverse token order. Each integral token k>0
means (01)^k. A string token is a literal bit. Empty pops read zero.
"""
import hashlib, json, subprocess, sys
from collections import Counter
from pathlib import Path

root=Path(__file__).resolve().parents[2]
codes=(root/'sources/515.txt').read_text().splitlines()
starts=[(53,'ABCDEF',12,-2,2),(316,'CDEFAB',6,-2,1),(512,'EABCDF',0,0,0)]
base='1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC'
assert codes[52]==base

def pop(s):
    if not s:return '0'
    c=s.pop()
    if type(c)==str:return c
    if c>1:s.append(c-1)
    s.append('1')
    return '0'

def prefix(s,w):
    for c in reversed(w):
        if c=='0':
            if not s:continue
            if s[-1]=='1':
                s.pop();c=1
        if isinstance(c,int):
            if not c:continue
            if s and type(s[-1])==int:c+=s.pop()
        s.append(c)

def advance(s):
    # Scan individual words. Compress chains of (01) in bulk.
    work=[];time=0
    while True:
        if s and type(s[-1])==int:
            k=s.pop();time+=2*k;work.append(k);continue
        r=0
        while r<5 and pop(s)=='0':r+=1
        if r==0:flag=0;break
        if r==4:return time+5,'H'
        if r==5:
            flag=1;time+=9;prefix(s,'100');break
        cost=(0,2,3,6)[r];time+=cost
        work.append((None,1,'001','0001')[r])
    tag=('W' if '0001' in work else '')+str(flag)
    while work:
        w=work.pop()
        if w=='001':
            time+=3;prefix(s,'101')
        elif w=='0001':
            if flag==2:
                assert pop(s)+pop(s)=='10'
                prefix(s,'10110100');flag=0;time+=18
            elif flag==1:
                prefix(s,'10101');flag=0;time+=7
            else:
                prefix(s,'10');flag=2;time+=4
        else:
            if flag==2:
                assert pop(s)+pop(s)=='10'
                prefix(s,'10100');flag=1;time+=15;w-=1
            if w:
                prefix(s,[w] if flag else ['1',w-1,'0']);time+=4*w
    assert flag<2
    prefix(s,'01001' if flag else '010')
    return time+4+4*flag,tag+str(flag)

def sum_halves(k,up):
    # Sum of floor(i/2) or ceil(i/2) for i in [0,k).
    return ((k if up else k-1)**2)//4

def batch(s):
    # Largest suffix index whose operation cannot be certified generic.
    if not s:return 0,0
    bits=''.join(x for x in s if type(x)==str)
    if not bits:return 0,0
    b=int(bits,2);m=len(bits)
    gaps=[0]*(m+1);i=m
    for token in s:
        if type(token)==str:i-=1
        else:gaps[i]=token
    assert gaps[0]>0
    stop=0 if gaps[m] else 1<<(m-1)
    for j in range(1,m):
        if not gaps[j]:
            stop=max(stop,(b>>(j-1))<<(j-1))
            break
        q=b>>j
        latest_odd=q-1+q%2
        stop=max(stop,(latest_odd-2*((gaps[j]-1)//2))<<j)
    n=b-stop
    if not n:return 0,0
    assert 0<n<=b
    # At entry k, the head gap has grown by one per previous sweep,
    # plus two for every previous even counter.
    visits=gaps[0]*n + n*(n-1)//2 + 2*sum_halves(n,b%2==0)
    gaps[0]+=n+2*(b//2-stop//2)
    for j in range(1,m):
        q=b>>j;end=stop>>j; k=q-end
        if k==0:break
        # This gap is visited at successive descending quotients. It is
        # debited exactly on odd quotients, after being visited.
        visits+=k*gaps[j]-2*sum_halves(k,q%2)
        gaps[j]-=2*(k-(q//2-end//2))
        assert gaps[j]>0
    s.clear()
    for j in range(m,-1,-1):
        if gaps[j]:s.append(gaps[j])
        if j:s.append(str((stop>>(j-1))&1))
    return n,6*visits+4*n

def replay(info,N):
    line,perm,time,pos,a=info
    code=codes[line-1]
    for i,key in enumerate(perm):
        for bit in (0,1):
            j=7*i+3*bit
            k=7*'ABCDEF'.index(key)+3*bit
            wr=code[j:j+2]
            state=code[j+2]
            assert wr+('-' if state=='-' else perm[ord(state)-65])==base[k:k+3]
    s=[a] if a else []
    count=0;tags=Counter()
    for _ in range(N):
        n,c=batch(s)
        count+=n;time+=c;pos-=2*n
        c,tag=advance(s)
        assert tag!='H'
        pos-=3 if tag.endswith('1') else 2
        count+=1;time+=c;tags[tag]+=1
    return dict(sweeps=count,time=time,head=pos,
      width_from_head=sum(2*x if type(x)==int else 1 for x in s),
      ones=sum(int(x) for x in s), exceptions=dict(tags),
      encoding_digest=hashlib.sha256(json.dumps(s[::-1],separators=(',',':')).encode()).hexdigest())

def compare(binary):
    for info in starts:
        r=replay(info,180)
        code=codes[info[0]-1]
        out=subprocess.check_output([binary,str(r['time'])],input=code+'\n',text=True)
        p=out.split()
        assert int(p[1])==r['time'] and info[1][ord(p[2])-65]=='E'
        assert int(p[3])==r['head'] and int(p[6])==r['ones']
        print(info[0],'raw comparison:',r['time'],r['head'],r['ones'])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    if len(sys.argv)>1:compare(sys.argv[1])
    cert=json.loads(Path(__file__).with_name('run.json').read_text())
    assert set(cert['results'])=={codes[s[0]-1] for s in starts}
    for info in starts:
        r=replay(info,cert['events'])
        assert r==cert['results'][codes[info[0]-1]],r
        print(info[0],'reproduced',r['time'])
