from proof import *
from itertools import permutations

def change(s,p):
    d=read(s)
    def act(q,b):
        x,l,y=d[q,b]
        return f'{x}{l}'+('Z' if y=='Z' else chr(65+p.index(y)))
    return '_'.join(act(q,0)+act(q,1) for q in p)

def rooted_names(s):
    return min(change(s,p) for p in permutations('ABCDEF'))

def realize(s,left,right,beta,v,spare,positions):
    assert 1<=len(v)<=11 and set(v)<={'0','1'} and '0' in v
    m=read(s)
    def exits(p,q,word,want,end,target,tm):
        a=list(map(int,word))
        for _ in range(tm):
            assert 0<=p<len(a) and q!='Z'
            a[p],d,q=m[q,a[p]]
            p+=1 if d=='R' else -1
        assert (p,q,a)==(end,want,list(map(int,target)))
    k=len(v);u='1'*k
    exits(0,left,'10',left,-1,'01',positions[0])
    exits(1,right,beta+u,right,k+1,v+beta,positions[1])
    exits(k-1,left,v+'0',right,k+1,u+beta,positions[2])
    for n in range(3):
        exits(1,right,beta+u+'00'+u*n+'0'*(k+spare),left,-1,
              '0'+u+'00'+u*(n+1)+'0'*spare,positions[3+n])

def run_inverse(file='synth5.out',proofs=('inv_now.blk','near.cert'),spare=6):
    known=load_proofs(proofs)
    unique=set()
    P='DFCAEB'
    for i,row in enumerate(open(file),1):
        s,left,right,beta,v,mult,holes,*st=row.split()
        assert (int(mult),int(holes),s.count('???'))==(24,1,1)
        s=s.replace('???','1RZ')
        realize(s,left,right,beta,v,spare,list(map(int,st)))
        canonical=rooted_names(s)
        assert canonical not in unique
        unique.add(canonical)
        if change(s,P)==M:
            assert solve(M,'C',known)[0]=='block'
            out=['champion roots '+P]
        else:
            out=[]
            for q in 'ABCDEF':
                kind,t,n=solve(s,q,known)
                out.append(f'{t}/{n}' if kind=='halt' else kind)
        print(i,s,left,right,beta,v,*out)
    return unique

if __name__=='__main__':
    assert len(run_inverse())==9
