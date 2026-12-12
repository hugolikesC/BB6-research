"""Re-synthesis, adversarial certificate tests and short raw tape comparisons."""
from copy import deepcopy
import json
from pathlib import Path
from random import Random

import guard
import paired
import replay
import synth

HERE = Path(__file__).resolve().parent
CERT = guard.read()
need = guard.need


def literal(section,left,right,steps):
    # Physical coordinates in FIRST. The local model is padded with arbitrary
    # exterior bits and the experiment records attempts to read them.
    marks = {j for j,b in enumerate(left+right,-len(left)) if b=='1'}
    p = 0
    q = 'A'
    for _ in range(steps):
        need(section[0]<=p<=section[1], 'read outside selected guards')
        slot = 7*(ord(q)-65) + 3*int(p in marks)
        action = guard.FIRST[slot:slot+3]
        need(action!='---', 'unexpected halt')
        (marks.add if action[0]=='1' else marks.discard)(p)
        p += 1 if action[1]=='R' else -1
        q = action[2]
    need((p,q)==(0,'A'), 'did not return')
    return ''.join(str(int(i in marks)) for i in range(-len(left),len(right)))


def exercise_modules():
    rng = Random(670237)
    z2, o2, stop, go, back = CERT['right'][0]
    covers = [([],''), (CERT['right'][1:],'all')]
    covers += [([row],row[0]) for row in CERT['right'][1:]]
    tests = 0
    for z,o,g,_,_,low,t0,t1,t2,t3,t4 in CERT['left']:
        for a in (0,1,2,5,11):
            for b in (0,1,3,8):
                for rows,_ in covers:
                    fees = sum(f+r for _,f,r in rows)
                    gap = ''.join(word for word,_,_ in rows)
                    split = rng.randrange(b+1)
                    incoming = o2*split+gap+o2*(b-split)+z2
                    outgoing = z2*split+gap+z2*(b-split)+o2
                    dt = t0+t2+t4+(t1+t3)*a+stop+(go+back)*b+fees
                    lhs = z[low:]+o*a+g
                    rhs = o[low:]+z*a+g
                    before = format(rng.randrange(256),'08b')
                    after = format(rng.randrange(256),'08b')
                    value = literal((-len(lhs),len(incoming)-1),before+lhs,incoming+after,dt)
                    need(value==before+rhs+outgoing+after, 'bad finite module')
                    tests += 1
    return tests


def check_prefixes():
    count = 0
    for line in (67,237):
        table = guard.FIRST if line==67 else guard.SECOND
        times = set(range(65)) | {127,128,129,500,1500,3000,25000,25001}
        times.update(range(95,232))
        times.update(range(471,490))
        q = 'A'
        p = 0
        marks = set()
        for t in range(max(times)+1):
            if t in times:
                out,stats = paired.run(line,t)
                lo,hi = min(marks,default=0),max(marks,default=-1)
                word = ''.join(str(int(i in marks)) for i in range(lo,hi+1)) or '.'
                need(out==[line,t,q,p,len(marks),lo,hi,word], 'small differential')
                need(stats['literal']+stats['skipped']==t, 'bad accounting')
                count += 1
            i = 7*(ord(q)-65)+3*int(p in marks)
            act = table[i:i+3]
            need(act!='---', 'early halt')
            (marks.add if act[0]=='1' else marks.discard)(p)
            q = act[2]
            p += 1 if act[1]=='R' else -1
    return count


def reject(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return 1
    raise ValueError('invalid evidence accepted')


def check_files():
    need(synth.left_words()==CERT['left'] and synth.right_words()==CERT['right'],
         'non-reproducible witnesses')
    texts = (HERE/'returns.jsonl').read_text().splitlines()
    need(len(texts)==2, 'two large cases required')
    for line,text in zip((67,237),texts):
        target = 1<<60
        log = []
        summary,_ = paired.run(line,target,log)
        record = json.loads(text)
        need(record==[line,target,log,summary], 'trace generation mismatch')
        replay.verify(record,CERT)
    rejected = 0
    for key,i,j in (('left',0,5), ('left',1,8), ('left',2,9),
                    ('right',0,2), ('right',1,2), ('right',4,1)):
        doc = deepcopy(CERT)
        doc[key][i][j] += 1
        rejected += reject(guard.check,doc)
    base = json.loads(texts[0])
    for field in range(3):
        mutant = deepcopy(base)
        mutant[2][0][field] += 1
        rejected += reject(replay.verify,mutant,CERT)
    for field in (1,3,4,5):
        mutant = deepcopy(base)
        mutant[3][field] += 1
        rejected += reject(replay.verify,mutant,CERT)
    mutant = deepcopy(base)
    mutant[3][-1] = mutant[3][-1][::-1]
    rejected += reject(replay.verify,mutant,CERT)
    return rejected


if __name__=='__main__':
    print('Padded synthetic returns',exercise_modules(),flush=True)
    print('Full blank starts',check_prefixes(),flush=True)
    print('Large traces regenerated and verified. Corruptions rejected',check_files())
