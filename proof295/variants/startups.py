"""Generate exact Lean prefix witnesses for C and D starts."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from start import step,show

def generate(q,row,n,size=512):
    c=(q,'0','','')
    points=[(0,c)]
    for i in range(1,n+1):
        c=step(c)
        if i%size==0 or i==n:points.append((i,c))
    assert c[0:2]==('C','0') and '1' not in c[3]
    out='''import Packed295
import variants.Mirror
/-! Untrusted cut points checked by reduction of the exact finite machine. -/
namespace Bell295.Variants
open Packed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

'''
    for i,((t0,x),(t1,y)) in enumerate(zip(points,points[1:])):
        out+=f'private theorem chunk{row}_{i} : ReachesIn tm {t1-t0} (decode {show(x)}) (decode {show(y)}) :=\n  witnessed (by decide +kernel)\n\n'
    out+=f'theorem startup{row} : ReachesIn tm {n} (startIn .{q}) (decode {show(points[-1][1])}) := by\n'
    out+=f'  have eb : startIn .{q} = decode ⟨.{q},false,0,0⟩ := by simp [startIn,decode,empty]\n  rw [eb]\n'
    for i,(t,c) in enumerate(points[1:-1]):
        out+=f'  refine reachesIn_trans_eq (chunk{row}_{i}) (m:={n-t}) ?_ rfl\n'
    out+=f'  exact chunk{row}_{len(points)-2}\n\n#print axioms startup{row}\nend Bell295.Variants\n'
    return out
if __name__=='__main__':
    for q,row,time in [('C',125,52581),('D',135,60454)]:
        Path(__file__).with_name(f'Starts{row}.lean').write_text(generate(q,row,time))
