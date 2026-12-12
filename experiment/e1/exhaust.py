from sweep import *
from rewrite import raw
import itertools
def verify(kmax):
 for k in range(kmax+1):
  for w in itertools.product("01",repeat=k):
   x=X+''.join(w)
   s,t,l=sweep(encode(x))
   a,n=raw(x.rstrip('0'))
   if t!=n or (s is None)!=(a is None) or (s is not None and s!=encode(a)):
    print('error',x,s,t,l,a,n);raise SystemExit(1)
 print('passed',2**(kmax+1)-1)
if __name__=='__main__':verify(16)
