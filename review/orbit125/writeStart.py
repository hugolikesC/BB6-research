"""Generate short binomial bounds for the eleven 26,880-bit calibration targets.
All emitted estimates, including the auxiliary logarithm of two, are checked by the Lean kernel.
"""
from pathlib import Path
from math import isqrt
import sys,re,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'family'))
import replay
sys.set_int_max_str_digits(50000)
src=Path("Geo295.lean").read_text()
def val(name):
    return int(re.search(f'def {name} : (?:Int|Nat) := ([0-9]+)',src)[1])
P,M,A,D3,D7,L,q=map(val,"P M A D3 D7 L q".split())
assert P==1<<26880
N=20000
F=[0,1]
while len(F)<N+10:
    F.append(F[-1]+F[-2])
X=[F[N]]+[F[N+j]-F[N] for j in range(1,6)]
Y=[F[N+1]]+[F[N+1+j]-F[N+1] for j in range(1,6)]
D0=1<<26980
R=D0+isqrt(5*D0**2)
d=2*D0
assert R**2<=d*d+R*d and d*d+(R+1)*d<=(R+1)**2
assert all(x*R<=y*d<=x*(R+1) for x,y in zip(X,Y))
scale=replay.Scale.__new__(replay.Scale)
scale.U=1<<27700
scale.S=P
scale.log2range=scale.ln(2,1)
last=scale.log(X[5])-N*M
shift=[-A,-A-M,-A+M,-A+M+P,2*M,last]
def offset(a,b):
    h=a.bit_length()-b.bit_length()
    if a<b<<h:h-=1
    v,w=scale.ln(a,b<<h)
    v+=h*scale.log2range[0]; w+=h*scale.log2range[1]
    j,z=v>>500,w>>500
    assert j==z
    return j-(1<<80),j+(1<<80)
values=[('two',2,1,'2','1',P,P),('r',R,d,'r','d',M,M+1),('s',R+1,d,'s','d',M,M+1),('q',q,1,'q','1',L,L+1),('three',3,1,'3','1',D3,D3+1),('seven',7,1,'7','1',D7,D7+1)]
for j,x in enumerate(X):
    z=N*M+shift[j]
    values.append((f'start{j}',x,1,f'(S {j})','1',z-100000,z+100000))
out=[]
def put(t):out.append(t)
put("""import Geo295
import Fast295
import Pow295

/-! Calibration of the initial Fibonacci data and all comparison constants. -/
namespace Check295.Arith
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 1600000

def prec : Nat := 2^26880
theorem prec_eq : (prec:Int) = P := by decide +kernel

def D (b : Nat) : Int :=
  if b=1 then 0 else if b=2 then D3 else D7
""")
put(f'def last : Int := {last}\n')
put("""def shift : Nat → Int
 | 0 => -A
 | 1 => -A-M
 | 2 => -A+M
 | 3 => -A+M+P
 | 4 => 2*M
 | _ => last

def baseLo (j : Nat) := (20000*M+shift j-100000).toNat
def baseHi (j : Nat) := (20000*M+shift j+100000).toNat
""")
put(f'def r : Nat := {R}')
put('def s : Nat := r+1')
put('def d : Nat := 2^26981')
put('def basis : Nat := 2^27392\n')
blocks=[]
for name,aa,bb,a,b,lo,hi in values:
    print('Computing',name,flush=True)
    il,ih=offset(aa,bb)
    if name=='two':
        tlo,thi=il,ih
    else:
        assert thi*lo<=il*P and ih*P<=tlo*hi
    put(f'def {name}L : Nat := {il}\ndef {name}H : Nat := {ih}\n')
    put(f"""theorem {name}_enclosure : Encloses basis 192 {a} {b} {name}L {name}H := by
  exact enclose basis basis 192 192 {a} {b} {name}L {name}H
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
""")
    if name=='two':
        continue
    if name.startswith('start'):
        j=int(name[-1])
        l,u=f'(baseLo {j})',f'(baseHi {j})'
        tag=name
    else:
        l={'r':'M','s':'M','q':'L','three':'D3','seven':'D7'}[name]+'.toNat'
        u=f'({l}+1)'
        tag=name+'_fit'
    put(f"""theorem {tag} : Fits {a} {b} prec {l} {u} := by
  exact enclose_fits (by decide +kernel) two_enclosure {name}_enclosure
    (by decide +kernel) (by decide +kernel)
""")
put("""theorem start {j : Nat} (hj : j ≤ 5) :
    Fits (series 20000 j 0) 1 prec (baseLo j) (baseHi j) ∧
    series 20000 j 0*r ≤ series 20000 j 1*d ∧
    series 20000 j 1*d ≤ series 20000 j 0*s ∧
    (0:Int) ≤ 20000*M+shift j-100000 := by
  rw [series_0, series_1]
  have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl""")
for j in range(6): put(f'  · exact ⟨start{j}, by decide +kernel⟩')
put('\nend Check295.Arith')
Path('Start295.lean').write_text('\n'.join(out)+'\n')
