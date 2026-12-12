import re
from itertools import islice
M='1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE'

def rules(s):
    return {chr(65+i//2)+str(i%2):k.replace('---','1RZ') for i,k in enumerate(re.findall('...',s.replace('_','')))}
def simulate(s=M, init='A', left='', right='', stop=200000):
    states=rules(s)
    tape=set(i for i,c in enumerate(left+right,-len(left)) if c=='1')
    q=init
    p=0
    for t in range(stop+1):
        yield t,q,p,tape
        if q=='Z' or t==stop: break
        w,d,q=states[q+str(int(p in tape))]
        if w=='0': tape.discard(p)
        else: tape.add(p)
        p+=1 if d=='R' else -1
def print_hits(q0):
    for t,q,p,a in simulate(init=q0):
        if q=='Z': print(t,'HALT');break
        if q=='E' and p+1 not in a and p+2 in a and p+3 in a and p+4 in a and p+5 not in a and p+6 not in a:
            r=''.join(str(int(i in a)) for i in range(p+7,max(a)+1))
            if '0' in r or len(r)%3: continue
            l=''.join(str(int(i in a)) for i in range(min(a),p+1))
            b=len(r)//3-1
            if b>12 and '10010' not in l: continue
            if b>12 and not l.endswith('1111111111111111111'):continue
            if p not in a or b==0 or t<70:
                print(q0,t,p,l,b)
if __name__=='__main__':
    for q0 in 'ACD': print_hits(q0)
