from skip import *
def stats(t):
 b=[];g=[t[0] if t else 0]
 for v in t[1:]:
  if type(v)==str:b.append(int(v));g.append(0)
  else:g[-1]=v
 g+=[0]
 b+=[0]
 h=[x-y for x,y in zip(g[1:],b)]
 return b,g,[h[i]-2*h[i+1]-b[i] for i in range(len(h)-1)]
if __name__=='__main__':
 for a in [2,1,0]:
  t=(a,) if a else ();c=Counter();dd=Counter();e=Counter();worst=[]
  for i in range(2000):
   n,t=skip(t);t,_,z=sweep(t)
   b,g,d=stats(t)
   if i>150:
    for j,v in enumerate(d):
     if v==0:c[(z,j==0,j==len(d)-1,g[j+1]==0)]+=1
     if abs(v)<12:dd[v]+=1
     if j+1<len(d):e[(g[j+1]%2,g[j+2]%2,v%4)]+=1
   if i>1200 and z!='00' and len(worst)<9:worst.append((i,z,[(k%64,b1)for k,b1 in zip(g,b)][:7],[v%64 for v in d[:6]]))
  print(a,c,dd,e)
  if a==2:
   for t in worst:print(t)
