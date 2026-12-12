from independent295 import *
from pathlib import Path
out=[]
def put(x=''): out.append(x)
L5=log2floor(F[5005]-F[5000])-5000*M
put("""import Geo295
import Fast295

/-!
Calibration at level 5000. `shift j` gives an integer translation for a
Fibonacci difference, with j=0 denoting a single Fibonacci value.
All calculations use directed integer inequalities checked by the kernel.
-/
namespace Check295.Arith
set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

def prec : Nat := 2^2240
theorem prec_eq : (prec:Int) = P := by decide +kernel

def D (b : Nat) : Int :=
  if b=1 then 0 else if b=2 then D3 else D7
""")
put(f'def last : Int := {L5}\n')
put("""def shift : Nat → Int
 | 0 => -A
 | 1 => -A-M
 | 2 => -A+M
 | 3 => -A+M+P
 | 4 => 2*M
 | _ => last

def baseLo (j : Nat) := (5000*M+shift j-10000).toNat
def baseHi (j : Nat) := (5000*M+shift j+10000).toNat
""")
put(f'def r : Nat := {DEL+SQ}')
put('def s : Nat := r+1')
put('def d : Nat := 2^2341\n')
def cert(name,x,y,e,lo,hi):
    put(f"""theorem {name} : Fits {x} {y} prec {lo} {hi} := by
  exact certify 2240 (2^2496) {x} {y} {e} {e+1} {lo} {hi}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
""")
cert('r_fit','r','d',0,'M.toNat','(M.toNat+1)')
cert('s_fit','s','d',0,'M.toNat','(M.toNat+1)')
cert('q_fit','q','1',4603,'L.toNat','(L.toNat+1)')
cert('three_fit','3','1',1,'D3.toNat','(D3.toNat+1)')
cert('seven_fit','7','1',2,'D7.toNat','(D7.toNat+1)')
for j in range(6):
    x=F[5000+j]-(F[5000] if j else 0)
    e=x.bit_length()-1
    assert abs(log2floor(x)-5000*M-[-A,-A-M,-A+M,-A+M+P,2*M,L5][j])<10000
    cert(f'start{j}',f'(S {j})','1',e,f'(baseLo {j})',f'(baseHi {j})')
put("""theorem start {j : Nat} (hj : j ≤ 5) :
    Fits (series 5000 j 0) 1 prec (baseLo j) (baseHi j) ∧
    series 5000 j 0*r ≤ series 5000 j 1*d ∧
    series 5000 j 1*d ≤ series 5000 j 0*s ∧
    (0:Int) ≤ 5000*M+shift j-10000 := by
  rw [series_0, series_1]
  have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl""")
for j in range(6):
    put(f'  · exact ⟨start{j}, by decide +kernel⟩')
put('\nend Check295.Arith')
Path('Start295.lean').write_text('\n'.join(out)+'\n')
