"""Verify paired transcripts in the original orientation with a set of marks.

No dependency on the generator or fast simulator. The checked primitive
word modules in guard.py are the only common input besides the two tables.
"""
import json
import sys
from guard import FIRST, SECOND, IMAGE, need, read


def verify(record, cert):
    line = record[0]
    need(line in (67,237), 'unrecognized start')
    gate = 'A' if line==67 else chr(65+IMAGE.index('A'))
    sign = 1 if line==67 else -1
    rules = [(gate,sign,z,cert['right']) for z in cert['left']]
    return verify_rules(record,FIRST if line==67 else SECOND,rules)


def verify_rules(record,table,rules):
    line,cutoff,program,claimed = record
    need(cutoff>=0 and program, 'invalid proof header')
    state = 'A'
    pos = clock = raw = carries = 0
    ones = set()

    def fetch(i,n):
        return ''.join('1' if pos+sign*k in ones else '0' for k in range(i,i+n))

    def write(i,word):
        for j,b in enumerate(word):
            p = pos+sign*(i+j)
            if b=='1':
                ones.add(p)
            else:
                ones.discard(p)

    for index,command in enumerate(program):
        need(len(command)==(1 if index==len(program)-1 else 3), 'bad command')
        gap = command[0]
        need(0<=gap<=1000000-raw and clock+gap<=cutoff, 'unbounded literal command')
        for _ in range(gap):
            need(state!='Z', 'past halt')
            key = 7*(ord(state)-65)+3*int(pos in ones)
            action = table[key:key+3].replace('---','1RZ')
            if action[0]=='1':
                ones.add(pos)
            else:
                ones.discard(pos)
            pos += 1 if action[1]=='R' else -1
            state = action[2]
        raw += gap
        clock += gap
        if len(command)==1:
            break
        _,module,n = command
        need(0<=module<len(rules) and 1<=n<=cutoff-clock, 'bad batch')
        gate,sign,left,right = rules[module]
        need(state==gate, 'not at gate')
        carries += n
        z,o,g,_,_,low,t0,t1,t2,t3,t4 = left
        need(fetch(-len(g),len(g))==g, 'missing guard')
        cursor = -len(g)
        visits = n
        clock += visits*(t0+t2+t4)
        while visits:
            cursor -= len(o)
            digit = fetch(cursor,len(o))
            if digit in (z,o):
                visits,newbit = divmod(visits+int(digit==o),2)
                write(cursor,o if newbit else z)
            else:
                need(visits==1 and digit[low:]==z[low:], 'bad left digit')
                write(cursor+low,o[low:])
                visits = 0
            clock += visits*(t1+t3)

        z,o,stop,fwd,back = right[0]
        visits = n
        cursor = 0
        while visits:
            digit = fetch(cursor,len(z))
            if digit in (z,o):
                hits,newbit = divmod(visits+int(digit==o),2)
                clock += hits*(fwd+back)+(visits-hits)*stop
                visits = hits
                write(cursor,o if newbit else z)
                cursor += len(o)
                continue
            for word,f,b in right[1:]:
                if '1' in word and fetch(cursor,len(word))==word:
                    clock += visits*(f+b)
                    cursor += len(word)
                    break
            else:
                raise ValueError('bad right digit or spacer')
        need(clock<=cutoff, 'overshot cutoff')
    need(clock==cutoff or state=='Z', 'early cutoff')
    lo,hi = min(ones,default=0),max(ones,default=-1)
    tape = ''.join(str(int(i in ones)) for i in range(lo,hi+1)) or '.'
    need(claimed==[line,clock,state,pos,len(ones),lo,hi,tape], 'endpoint mismatch')
    return [line,clock,state,pos,len(ones),lo,hi], raw,len(program)-1,carries


if __name__=='__main__':
    modules = read()
    count = 0
    for text in sys.stdin:
        answer,raw,batches,total = verify(json.loads(text),modules)
        print(*answer, 'literal',raw,'batches',batches,'returns',total)
        count += 1
    need(count, 'empty trace')
