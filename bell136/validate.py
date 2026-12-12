"""Differential checks for the grouped and repeated sweep paths."""
from pathlib import Path
from tokens import Turn, STARTS, raw_compare
import subprocess,sys,random
if not __debug__:raise SystemExit('Assertions required')
exe=Path(__file__).resolve().parents[1]/'.tools/fast136'
def cross(line,turns,mode):
    a=Turn(line)
    proc=subprocess.Popen([str(exe),str(line),str(turns),mode],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    cases=0
    for row in proc.stdout:
        j,t,p,l,r=row.rstrip('\n').split(' ')
        while a.turns<int(j):a.step()
        assert a.turns==int(j) and a.t==int(t) and int(p)==a.p and (l,r)==a.words(),(line,j,t,p,a.t,a.p)
        cases+=1
    assert proc.wait()==0 and a.turns==turns and cases>0
    print(line,mode,'PASS',cases,'entire tapes, turns',a.turns,'steps',a.t,'head',a.p)
def summary(line,turns):
    both=[]
    for mode in ('batched','unbatched'):
        a=subprocess.run([str(exe),str(line),str(turns),mode],capture_output=True,check=True,text=True)
        both.append(a.stdout.split(' batched=')[0])
    assert both[0]==both[1]
    print(both[0],'PASS plain and triple batch summaries')
if __name__=='__main__':
    for line in STARTS:
        cross(line,1000,'trace')
        cross(line,2000,'sample')
        summary(line,100000)
