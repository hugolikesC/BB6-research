"""Direct simulation tests, including initialization of the word-run machine."""
from pathlib import Path
import sys,subprocess
if not __debug__: raise RuntimeError('Assertions required')
base=Path(__file__).resolve().parent
exe=sys.argv[1] if len(sys.argv)>1 else str(base.parent/'.tools/run')
def run(t,ids):
    data=subprocess.check_output([exe,str(t)],input=('\n'.join(ids)+'\n').encode()).decode().splitlines()
    assert len(data)==len(ids)
    return [r.split('\t') for r in data]
ids=(base/'small.txt').read_text().splitlines()
expected=[(1,1),(6,4),(21,5),(14,6),(107,13),(47176870,4098)]
assert len(expected)==len(ids)
for code,row,(t,o) in zip(ids,run(47176871,ids),expected):
    assert row[0:3]==[code,str(t),'Z'] and int(row[6])==o
    print(code,t,o,'PASS')
for w in '01':
    for move in 'RL':
        e=run(1,[w+move+'Z---'])[0]
        assert e[1:4]==['1','Z','1' if move=='R' else '-1'] and e[6]==w
M=(base.parent/'sources/515.txt').read_text().splitlines()[294]
assert M=='1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---'
def state(t,left):
    r=run(t,[M])[0]
    head=int(r[3])-int(r[4])
    assert r[2]=='C'
    # Full tape is reconstructed below. Compare the simulator's sample.
    assert int(r[6])==left.count('1')
    full=left[::-1].rjust(head,'0').ljust(int(r[5])-int(r[4])+1,'0')
    sample=full if len(full)<=192 else full[:48]+'..'+full[max(0,head-48):head+48]+'..'+full[-48:]
    assert sample==r[11],(sample,r)
    print('295',t,r[3],r[6],'PASS')
state(52,'01101011')
P,J,U,V='01101','0111','00001','0001'
state(53561,''.join(P*u+J for u in [26,12,4,4])+P*4+U+U+V+J+'011')
