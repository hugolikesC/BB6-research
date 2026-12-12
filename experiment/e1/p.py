def aa(a,*L,reps=100):
 # L= list of (digit, gap)
 for i in range(reps):
  j=0
  while j<len(L) and L[j][0]==0:j+=1
  if j==len(L):
   print('over',i,a,[k for b,k in L]);L=[(0,a+1)]+[(1,k) for b,k in L]+[(1,0)];a=1;continue
  L=[(int(idx<j) if idx<=j else b,k-2*int(idx==j-1))for idx,(b,k) in enumerate(L)]
  a+=1+2*int(j>0)
  while L and L[-1]==(0,0): L.pop()
  if j>0 and L[j-1][1]<=0 and (len(L)>j or L[j-1][1]<0):
   if L[j-1][1]==-1 and len(L)==j:
    L=L[:-1]
   elif L[j-1][1]==0 and len(L)==j+1 and L[-1][1]==0:
    L=L[:-1]
   else:
    print(i,a,L);return
aa(2,reps=100000)
