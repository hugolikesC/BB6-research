from collections import deque
X='01'
def render(s):
 return ''.join(X*v if isinstance(v,int) else v for v in s)
def prepend(s,t):
 if type(t)==int:
  if not t:return
  if s and type(s[0])==int:t+=s.popleft()
 elif t=='0':
  if not s:return
  if s[0]=='1':
   s.popleft();prepend(s,1);return
 s.appendleft(t)
def add(s,*ts):
 for t in reversed(ts):prepend(s,t)
def encode(t):
 s=deque()
 add(s,*t)
 return tuple(s)
def sweep(t):
 s=deque(t);v=[];cost=0
 while True:
  if not s or s[0]=='1':
   if not s:j=1;cost+=9;add(s,'1','0','0')
   else:j=0;s.popleft()
   break
  if type(s[0])==int:
   b=s.popleft();v.append(b);cost+=2*b
  else:
   a=0
   while s and s[0]=='0' and a<5:
    s.popleft();a+=1
   if a>=5:j=1;cost+=9;add(s,'1','0','0');break
   if a==4:
    r=s.popleft();assert type(r)==int;add(s,"1",r-1);j=1;cost+=9;add(s,"1","0","0");break
   if not s or type(s[0])!=int:raise ValueError(t,s,a)
   if a==3:return None,cost+5,'H'
   b=s.popleft();v.append('U' if a==1 else 'W')
   cost+=3 if a==1 else 6
   if b>1:v.append(b-1);cost+=2*(b-1)
 k=j
 for c in reversed(v):
  if c=='U':
   add(s,'1','0','1');cost+=3
  elif c=='W':
   if j==0:
    j=2;add(s,'1','0');cost+=4
   elif j==1:
    j=0;add(s,'1','0','1',1);cost+=7
   else:
    assert s.popleft()=='1';a=s.popleft() if s else '0'
    if type(a)==int:add(s,'1',a-1)
    else:assert a=='0'
    j=0;add(s,*'10110100');cost+=18
  elif j==0:
   add(s,'1',c-1,'0');cost+=4*c
  elif j==1:
   add(s,c);cost+=4*c
  else:
   assert s.popleft()=='1';a=s.popleft() if s else '0'
   if type(a)==int:add(s,'1',a-1)
   else:assert a=='0'
   j=1;add(s,c-1,*'10100');cost+=15+4*(c-1)
 assert j!=2
 add(s,1,'0',j);cost+=4+4*j
 return tuple(s),cost,('W' if 'W' in v else '')+str(k)+str(j)
if __name__=='__main__':
 from rewrite import raw
 for a in [1,2,0]:
  s=encode(X*a)
  for i in range(400):
   y,n,tag=sweep(s)
   w,at=raw(render(s))
   if (None if w is None else render(y))!=w or n!=at or y!=encode(w):
    print('BAD',a,i,s,y,n,tag,encode(w),at);break
   if tag.startswith('W'): print(a,i,s,'->',y,n,tag)
   s=y
