"""Produce arithmetic witness inputs. No correctness of this generator is assumed by the proof."""
from collections import deque,Counter
from pathlib import Path
import sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(60000)
home=Path(__file__).resolve().parent
root=home.parent
def data(feed=None):
    q,n,x,a,b=91,2,6,1,3
    Q=deque([4,12,26,49])
    wcount=0
    rev=[]
    branches=Counter()
    while len(rev)<20480:
        wcount+=1
        c=a+b+2
        z=b+c+2
        if x>=b+2:
            vs=[q+x-1]
            n,x,a,b=n+1,x-b-1,b,c
            branches['up']+=1
        elif x==b+1:
            v=Q.popleft()
            vs=[q+z]
            q-=v
            x=v+b+3
            branches['take']+=1
        elif x>=2:
            u=3*q+b+x-3
            vs=[u,q+u+x+a+2]
            x+=2
            branches['pair']+=1
        else:
            v=Q[0]
            Q[0]+=1
            if v<b:
                u=3*(q-v)+b+v-2
                vs=[u,q+1+u+a+2]
                x=2
                branches['small']+=1
            elif b+2<=v<=z-2:
                vs=[q,3*(q-v+q)+c+v-b-3]
                x=2
                branches['mid']+=1
            else:
                assert z+1<=v<=2*z-2
                h=q-v+q+v-b-1
                g=7*(q-v+q+h)+b+3*v-6
                vs=[q,h,g,q+1+q+h+g+a+4]
                x=4
                branches['large']+=1
            q+=1
        Q.extend(vs)
        rev.extend(vs)
        q+=sum(vs)
    assert sum(Q)==q and len(rev)==20480
    anchor=(wcount,n,a,b,x,q)
    batches=[]
    p=q%2
    k=0
    margin=2**13000
    pairsMin=10**8
    old=list(Q)
    used=0
    if feed:feed(0,(n,a,b,x,p,[]),[],old,0,False)
    while n<=18614:
        info=len(batches)
        k+=1
        g=(a+b+1)%2
        c=a+b+2
        z=b+c+2
        assert 16*z<=margin
        if x>=b+2:
            assert x<=margin
            batches.append((1,(p+x+1)%2))
            p=(x+1)%2
            n,x,a,b=n+1,x-b-1,b,c
        elif 2<=x<=b:
            j=(b-x)//2
            pairsMin=min(pairsMin,j)
            batches.extend([(2,(p+b+x+1)%2),(1,g),(-j,g)])
            p=(x+a)%2
            x+=2+2*j
        else:
            v=Q[0]
            if x==b+1:
                assert v<=margin
                batches.append((1,(p+z)%2))
                x=v+b+3
                p=(z+v)%2
                Q.popleft()
                used+=1
            elif x==1:
                Q[0]+=1
                x=2
                if v<b:batches.extend([(2,(p+b)%2),(1,g)])
                elif b+2<=v<=z-2:batches.extend([(1,p),(2,(a+1)%2)])
                else:
                    assert z+1<=v<=2*z-2
                    batches.extend([(1,p),(1,(b+1)%2),(3,1),(1,g)])
                    x=4
                    if n==18614:
                        if feed:feed(k,(n,a,b,x,a%2,[Q[0]]),batches[info:],old,used+1,True)
                        break
                p=a%2
            else:raise AssertionError
        if feed:feed(k,(n,a,b,x,p,[]),batches[info:],old,used,(len(batches)==info+1 and x>b+1 and old[used]==Q[0]))
    assert n==18614 and batches[-2]==(3,1) and sum(b==3 for b,u in batches)==24
    return anchor,k,batches,branches,pairsMin
if __name__=='__main__':
    a,k,b,br,m=data()
    print(a[:-1],a[-1].bit_length(),a[-1]%2,k,len(b),br,m,len(b)%32)
