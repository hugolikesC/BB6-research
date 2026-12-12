"""Recompute untrusted checkpoints for startup, checked by Lean rfl."""
from atomic import step
from pathlib import Path

def show(c):
    q,b,l,r=c
    return f'⟨.{q},{["false","true"][int(b)]},{int(l[::-1] or "0",2)},{int(r[::-1] or "0",2)}⟩'
def checkpoints(n=53561,size=512):
    c=('A','0','','')
    yield 0,c
    for i in range(n):
        c=step(c)
        if i+1==52:
            assert c[0:2]==('C','0') and c[2].rstrip('0')=='01101011' and not c[3].rstrip('0')
        if i+1==n or (i+1)%size==0:
            yield i+1,c
    if n==53561:
        P,J,U,V='01101','0111','00001','0001'
        target=''.join(P*k+J for k in [26,12,4,4])+P*4+U+U+V+J+'011'
        assert c[0:2]==('C','0') and c[2].rstrip('0')==target and not c[3].rstrip('0')
def generate(n=53561,size=512):
    out="""import Packed295
/-! Checkpoints for the short prefix. Every raw interval is reduced
inside the kernel. See start.py to regenerate the cut points. -/
namespace Bell295
open Packed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

"""
    points=list(checkpoints(n,size))
    for i,((t0,x),(t1,y)) in enumerate(zip(points,points[1:])):
        out+=f'private theorem startup_{i} : ReachesIn tm {t1-t0} (decode {show(x)}) (decode {show(y)}) :=\n  witnessed rfl\n\n'
    out+=f'theorem startup : ReachesIn tm {n} blank (decode {show(points[-1][1])}) := by\n'
    out+='  have eb : blank = decode ⟨.A,false,0,0⟩ := by simp [blank,decode,empty]\n  rw [eb]\n'
    for i,(t,c) in enumerate(points[1:-1]):
        out+=f'  refine reachesIn_trans_eq (startup_{i}) (m:={n-t}) ?_ rfl\n'
    out+=f'  exact startup_{len(points)-2}\n\nend Bell295\n'
    return out
if __name__=='__main__':
    Path('Startup295.lean').write_text(generate())
