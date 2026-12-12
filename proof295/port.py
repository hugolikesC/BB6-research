from inspect_sources import *
from atomic import atom
parts,low,target=select()
base, p2,p3=parts
def prelude(dep):
    return '''/-
Copyright (c) 2026 Google LLC. All rights reserved.
Licensed under Apache 2.0. See LICENSE and NOTICE.
Modified for a direct Std-only proof of the literal machine, retaining
only the lemmas needed for the selected branches. The raw base reductions
are checked from scratch against our direct table.
-/
import '''+dep+'''

namespace Bell295
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

'''
def process(s):
    return s.replace('ℕ','Nat').replace('le_rfl','(Nat.le_refl _)').replace('base_sARA_succ 1 0','base_sARA_20')
def finish(s,p):
    Path(p+'.lean').write_text(process(s)+'end Bell295\n')
S=prelude('Raw295')+'''
private def pack : Nat → Nat → Bits → Bits
 | 0,_,xs => xs
 | k+1,v,xs => push (v%2 == 1) (pack k (v/2) xs)

'''
for t in (base['base_sARA_nil'].split(':=')[0],base['base_sEL1_nil'].split(':=')[0],
    '''theorem base_sARA_20 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 6 (baseEncode (.sARA, (2, 0) :: bL, bR))
      (baseEncode (.sARB, (0, 0) :: (0, 0) :: bL, bR))''',
    '''theorem turnZ (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 13 (baseEncode (.sARB, (2, 0) :: bL, .r1 2 :: bR))
      (baseEncode (.sARB, (0, 1) :: bL, .r2 :: .r1 0 :: bR))'''):
    S+=atom(t)
for n,t in low.items():
    if n not in target:continue
    S+=atom(t.split(':=')[0])
finish(S,'Atoms295')
def gather(d,dep,name,start='',stop='',extra=(),skip=()):
    keys=list(d)
    candidates=keys[keys.index(start) if start else 0:keys.index(stop) if stop else len(keys)]
    parts=prelude(dep)
    for n in list(extra)+candidates:
        if n in target and n not in low and n not in skip:
            txt=d[n]
            txt=txt.replace('conv_lhs =>','conv => lhs;').replace('set ', 'let ')
            txt=re.sub(r'^( +)ring\b',r'\1simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm _ 50]\n\1omega',txt,flags=re.M)
            parts+=txt
    finish(parts,name)
gather(base,'Atoms295','Hub295','sARB_sweep_P','fibB',('addLast','bounceOut'))
gather(base,'Hub295\nimport reader.Queue295','Streams295','fibB_ge_three')
gather(p2,'Streams295','Bounce295')
gather(p3,'Bounce295','Last295')
p=Path('Streams295.lean')
p.write_text(p.read_text().replace('  simp only [push1L] at h1\n','').replace(', add_zero]',', Nat.add_zero]').replace('List.dropLast_singleton','List.dropLast').replace('List.sum_append','raw_sum_append').replace('theorem fibB_ge_three', '''theorem raw_sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons h t ih => simp [ih,Nat.add_assoc]

theorem fibB_ge_three'''))
