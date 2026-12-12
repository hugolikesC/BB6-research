import re
X="01"
def parse(t):
 k=[];a=0;d=[]
 i=0
 while i<len(t):
  if t[i:i+2]==X:a+=1;i+=2
  else:k.append(a);a=0;d.append(t[i]);i+=1
 k.append(a)
 return k,''.join(d)
def raw(t,debug=False):
 orig=t
 f={'A':['1RB','0RE'],'B':['0RC','1RE'],'C':['1RD','1LE'],'D':['0LE','---'],'E':['1RA','1LF'],'F':['1RF','0LC']}
 a=list("0000000"+t+"00000000");q='E';p=7;n=0
 while True:
  if debug:print(''.join(a[:p]),q,''.join(a[p:]))
  w,d,q=f[q][int(a[p])]
  if q=='-':return None,n+1
  a[p]=w;p+=1 if d=='R' else -1;n+=1
  if p<7 and q=='E' and a[p]=='0' and not '1' in a[:p]:
   return ''.join(a[p:]).rstrip('0'),n
if __name__=='__main__':
 for x in ['','1','0','0001','00011','00001','000001','001','0011','00101','00111','0001011','00010011','000100011','000100001','0001000001']:
  for y in ['','001','00101']:
   t=X*4+y+x
   w,n=raw(t)
   print(y+' '+x,parse(w) if w else 'HALT',w,n)
