"""Six-bit unary and binary counter. The halting status is known from
BusyCoq UBRRBAHaltv1.tm19. See COUNTER33.md for the weighted derivation."""
from proof import read,prefix
from inspect_starts import simulate
S='1RB0LE_1RC1RZ_1LD0RF_0RA1LE_0LD1LF_0LA0RE'
words=dict(zip('OTJAKBGHPUVZ',(
    '000000','000100','000011','110011','011110','111100',
    '100111','100100','111111','011111','111110','111011')))
tail='110010'+'010010'*2+'011110'+'010010'*2+'011100'
def bits(t):return ''.join(words[x] for x in t)
def initial():
    q,h,a=prefix(read(S),'A',34175)
    x=bits('TG'+'B'*32+'Z')+tail
    assert (q,h)==('D',-235)
    assert a=={i for i,c in enumerate(x,h+1) if c=='1'}

jobs=[
    ('OT','D<','JA','C>',21),
    ('AB','C>','AA','C>',12),
    ('AH','C>','GB','F<',21),
    ('AG','C>','GP','F<',21),
    ('AG','F<','GG','F<',14),
    ('JG','F<','KK','F>',33),
    ('KG','F>','KK','F>',12),
    ('KB','F>','TG','D<',33),
    ('KT','D<','TB','D<',14),
    ('KP','F>','UV','F>',18),
    ('VG','F>','VK','F>',12),
    ('VB','F>','HG','F<',33),
    ('VT','D<','HB','F<',14),
    ('UH','F<','TH','D<',10),
    ('KZ','F>','UG','Z>',11)]
def local():
    table=read(S)
    for x,start,y,end,n in jobs:
        q=start[0];h=5+(start[1]=='>')
        tape=list(map(int,bits(x)))
        for _ in range(n):
            assert 0<=h<12 and q!='Z'
            tape[h],d,q=table[q,tape[h]]
            h+=1 if d=='R' else -1
        assert q==end[0] and tape==list(map(int,bits(y)))
        if q!='Z':assert h==(12 if end[1]=='>' else -1)
        else:assert d=='R'

def increment(n,y):
    h=(y^(y+1)).bit_length()-1
    return 52*n+122+26*h+2*(y&1)

def result():
    initial();local()
    n=(1<<33)-2
    # Across y=1,...,n the total number of trailing ones is n+1-33.
    t=34175+52*(n*(n-1)//2)+122*n+26*(n+1-33)+n
    last=75+38*n+18+12*32+11
    b=(n+1)*bits('K').count('1')+(bits('UV'+'K'*31+'UG')+tail).count('1')
    return t+last,b

def binary(w,y):
    assert w>0 and 0<=y<1<<w
    return ('G' if y&1 else 'H')+''.join('G' if (y>>i)&1 else 'B' for i in range(1,w))

def compare():
    count=0
    for w in range(1,8):
        for y in range((1<<w)-1):
            for n in (0,1,2,9):
                x=bits('T'+'B'*n+binary(w,y)+'Z')+tail
                v=bits('T'+'B'*(n+1)+binary(w,y+1)+'Z')+tail
                dt=increment(n,y)
                for t,q,h,a in simulate(S,'D','','0'+x,dt):
                    if t==dt:break
                assert (t,q,h)==(dt,'D',-6)
                assert a=={i for i,c in enumerate(v,h+1) if c=='1'}
                count+=1
    for n in (0,1,2,9,128):
        x=bits('T'+'B'*n+'G'*33+'Z')+tail
        dt=75+38*n+18+12*32+11
        for t,q,h,a in simulate(S,'D','','0'+x,dt):
            if t==dt:break
        assert t==dt and q=='Z'
        v=bits('K'*(n+1)+'UV'+'K'*31+'UG')+tail
        assert a=={i for i,c in enumerate(v,-5) if c=='1'}
        count+=1
    return count

if __name__=='__main__':
    print(S,*result(),flush=True)
    print('sample paths',compare())
