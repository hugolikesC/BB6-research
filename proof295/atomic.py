"""Emit Lean cut points from literal table runs. Every segment is rechecked by rfl."""
import re
MACHINE='1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA1RZ'
TABLE={ (q,str(i)):row[3*i:3*i+3] for q,row in zip('ABCDEF',MACHINE.split('_')) for i in (0,1)}
def step(c,ctxL=False,ctxR=False):
    q,b,left,right=c
    w,d,q=TABLE[q,b]
    if d=='L':
        assert left or not ctxL
        return q,(left or '0')[0],left[1:],w+right
    return q,(right or ('?' if ctxR else '0'))[0],w+left,right[1:]
def parse(t):
    mo,l,r=re.match(r'^\.(s\w+), (.*?), (\(?\.r.*|\[.*r.*|bR)$',t).groups()
    y=''.join('0'*int(a)+'1'*(int(b)+1)+'0' for a,b in re.findall(r'\((\d+), *(\d+)\)',l))
    x='0'+''.join({'2':'110','3':'1110'}.get(a,'0'*int(b or '0')+'10') for a,b in re.findall(r'\.r(\d)(?: (\d+))?',r))
    if mo=='sARB':return 'C','0',x,'0'+y
    q,p={'sEL1':('B','1'),'sARA':('C','01')}[mo]
    return q,(y or ('?' if 'bL' in l else '0'))[0],p+x,y[1:]
def cfg(c,left,right):
    q,b,x,y=c
    def stack(z,tail):
        if not z:return tail
        return '(pack '+str(len(z))+' '+str(int(z[::-1],2))+' '+tail+')'
    b={'0':'false','1':'true','?':'(Lword bL 0)'}[b]
    return '⟨.'+q+','+b+','+stack(x,left)+','+stack(y,'(drop1 (Lword bL))' if b.startswith('(') else right)+'⟩'
def atom(t):
    stepcount=int(re.search(r'tm (\d+)',t)[1])
    ctxL='bR' in t
    ctxR='bL' in t
    left='(Rrest bR)' if ctxL else 'black'
    right='(Lword bL)' if ctxR else 'black'
    src,dst=re.findall(r'\(baseEncode \((\.s.*?)\)\)',re.sub(r'\s+',' ',t))
    a=parse(src)
    b=parse(dst)
    c=a
    out=''
    for i in range(stepcount):
        c=step(c,ctxL,ctxR)
        if (i+1)%22==0 and i+1<stepcount:
            out+='  refine reachesIn_trans_eq (n:=22) (m:='+str(stepcount-i-1)+') (c₂:='+cfg(c,left,right)+') rfl ?_ rfl\n'
    if b!=c:
        def norm(x):
            return (*x[:2],x[2] if ctxL else x[2].rstrip('0'),x[3] if ctxR else x[3].rstrip('0'))
        assert norm(b)==norm(c),(a,b,c)
        print('pad',t.split()[1],b,c)
        old=cfg(c,left,right)
        want=cfg(b,left,right)
        out+='  have heq : ('+old+' : Conf) = '+want+' := by\n    simp [pack, push_blank]\n  rw [← show '+old+' = baseEncode ('+dst+') from heq]\n'
    return t.strip()+' := by\n'+out+'  rfl\n\n'
