"""Independent finite-word check of the two exact digit lemmas from Decimal.lean.
Words run physically left to right. "L" reads the last position of the left word.
An omitted cell cannot be read unless the boundary is specified to be blank.
"""
DEC='1RB0RD_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_0RE1RA'
OCT='1RB0RD_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1LE1RA'
DEVICES={
 DEC:('1111110 0011110 1100000 0000000 1110000 0010000 1100111 0000111 1110111 0010111'.split(),
      (3,15,3,9,3,23,3,9,3,30),3,'1100101'),
 OCT:('1100 0000 1110 0010 1101 0001 1111 0011'.split(),(3,9,3,11,3,9,3,12),1,'1101')
}

def local(s,source,t,target,blank=''):
    T=s.replace('_','')
    a,q,d,b=source
    for _ in range(t):
        assert q!='Z'
        if d=='L':
            assert a or 'L' in blank
            x=(a or '0')[-1]
            a=a[:-1]
        else:
            assert b or 'R' in blank
            x=(b or '0')[0]
            b=b[1:]
        j=6*(ord(q)-ord('A'))+3*int(x)
        w,d,q=T[j:j+3]
        if d=='L':b=w+b
        else:a=a+w
    if 'L' in blank:a=a.lstrip('0')
    if 'R' in blank:b=b.rstrip('0')
    assert (a,q,d,b)==target,(source,t,(a,q,d,b),target)

def validate(s):
    words,cost,fill,tmp=DEVICES[s]
    assert words[fill]=='0'*len(tmp) and words[fill+1].rstrip('0')=='111'
    assert len(set(words))==len(cost)==len(words) and all(len(x)==len(tmp) for x in words)
    local(s,('','A','R',''),72,('','D','L','00'+'1100'*2+'00'+'111'),'LR')
    local(s,('','D','L','00'),3,('111','C','R',''),'L')
    local(s,('','C','R','1100'),4,('0111','C','R',''))
    local(s,('0111','D','L',''),8,('','D','L','0011'))
    local(s,('111','D','L',''),8,('','D','L','0011'),'L')
    local(s,('','C','R','00'),1,('','D','L','10'))
    local(s,('','C','R','1110'),4,('0101','A','R',''))
    local(s,('0101','D','L',''),4,('','D','L','0000'))
    for x,y,t in zip(words,words[1:],cost):
        local(s,('1','A','R',x),t,('1','D','L',y))
    assert tmp.endswith('1')
    local(s,('1','A','R',words[-1]),len(tmp),('1'+tmp,'A','R',''))
    local(s,('1'+tmp,'D','L',''),cost[-1]-len(tmp),('1','D','L',words[0]))
    return True

def sample(s,n=160):
    from inspect_starts import simulate
    words,cost,fill,tmp=DEVICES[s]
    w=[fill+1]
    target=72
    j=2
    for t,q,p,a in simulate(s,stop=10000000):
        if t!=target:continue
        r='000'+'1100'*j+'00'+''.join(words[i] for i in w)
        assert p==2-4*j and q=='D' and a=={k for k,c in enumerate(r,p) if c=='1'}
        k=0
        while k<len(w) and w[k]==len(words)-1:
            w[k]=0;k+=1
        if k==len(w):w.append(fill)
        target+=24*j+31+cost[-1]*k+cost[w[k]]
        w[k]+=1
        if j==n:return t
        j+=1
    raise AssertionError('sample too long')

if __name__=='__main__':
    for s in DEVICES:
        assert validate(s)
        print(s,'verified ticks 2 through 160, last exact time',sample(s))
