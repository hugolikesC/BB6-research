from check import *
def vector(t):
 b,g,d=stats(t)
 B=sum(x<<i for i,x in enumerate(b))
 q=[g[0]+2*B-(B%2)]+[g[i]-(B>>i)-b[i] for i in range(1,len(g)-1)]
 if g[-2]==0 and len(q)>1:q.pop()
 return B,q
if __name__=='__main__':
 s=(2,)
 for i in range(610):
  n,t=skip(s);s,_,z=sweep(t)
  if 510<=i<=535:
   B,q=vector(t)
   print(i,z,B,q[:6], 'D=',[x-2*y for x,y in zip(q[1:5],q[2:6])])
