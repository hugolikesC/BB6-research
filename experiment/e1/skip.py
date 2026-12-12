from sweep import *
from collections import Counter

def skip(t):
 b=[];g=[0]
 for v in t:
  if type(v)==int:g[-1]=v
  else:b.append(int(v));g.append(0)
 m=len(b)
 if g[0]==0:return 0,t
 B=sum(d<<i for i,d in enumerate(b))
 n=B
 if m and g[-1]==0:n-=1<<(m-1)
 for i in range(1,m):
  x=1<<i
  if not g[i]:n=min(n,B%(x//2));break
  n=min(n, (B-x)%(2*x) + 2*x*((g[i]-1)//2))
 if not n:return 0,t
 Bn=B-n
 g[0]+=n+2*((B>>1)-(Bn>>1))
 y=[g[0]]
 for i in range(m):
  if i:g[i]-=2*(((B+(1<<i))>>(i+1))-((Bn+(1<<i))>>(i+1)))
  y.append(str((Bn>>i)&1))
  if g[i+1]:
   pass
  if i and g[i]:y.insert(-1,g[i])
 if m and g[-1]:y.append(g[-1])
 return n,tuple(y)

def run(a,limit=1000,check=False,show=False):
 t=encode(X*a); c=Counter();steps=0
 for i in range(limit):
  n,y=skip(t)
  if check:
   for j in range(n):
    t,_,_=sweep(t)
   assert t==y, (i,n,t,y)
  steps+=n
  t=y
  u,n,z=sweep(t)
  if show and z!='00':print(steps,z,','.join(str(x) for x in t))
  c[z]+=1
  if not u:print('HALT',a,steps,t);break
  t=u;steps+=1
  if i and i%2000==0 and not show:print(i,steps.bit_length(),len(t),c,flush=True)
 return t,steps,c
if __name__=='__main__':
 for a in (0,1,2):
  t,n,c=run(a,145,True)
  print(a,n,c)
  t,n,c=run(a,5000)
  print(a,n,c)
