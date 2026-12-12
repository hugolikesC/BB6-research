"""Generate the additional branch lemmas under the existing Apache notice.
Run from the proof295 directory with CRYPTIDS_PARTS set as in RAW.md.
"""
from pathlib import Path
import re,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from inspect_sources import select,declarations
from atomic import atom

parts,low,_=select()
prior={n for p in ['Raw','Atoms','Hub','Streams','Bounce','Last','Front','Rows','reader/Queue']
       for n,t in declarations(Path(p+'295.lean')) if not t.startswith('private')}
d={}
for p in parts:
    for n,t in p.items():d.setdefault(n,t)
targets={'bounce_S_x1_eq_cons','bounce_M1Z_cons','bounce_M1_x1_lt',
'bounce_M1_x1_gt','bounce_M3_mid','bounce_M3_halt_gt','bounce_M1_eq_cons',
'bounce_M2Z_cons','bounce_M2_halt_x1','bounce_M2_eq'}
extra=set(targets)
while True:
    before=len(extra)
    for n in list(extra):
        if n in low:continue
        deps=set(re.findall(r'[A-Za-z_0-9.]+',d[n]))&set(d)
        if n=='sARA_00_flush':
            deps={k for k in deps if not k.startswith(('base_sDL','base_sARA','push0L'))}
        extra.update(deps-prior)
    if before==len(extra):break

out='''/-
Copyright (c) 2026 Google LLC. All rights reserved.
Licensed under Apache 2.0. See LICENSE and NOTICE in the parent directory.
Adapted from the pinned Parts 0, 2, 3 for a Std-only direct proof of
additional exceptional branches. Atomic turns in this file are checked
from scratch against the literal table.
-/
import Rows295
namespace Bell295.Variants.More
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

private def pack : Nat → Nat → Bits → Bits
 | 0,_,xs => xs
 | k+1,v,xs => push (v%2 == 1) (pack k (v/2) xs)

private theorem first_n (R : BaseR) :
    ReachesIn tm 5 (baseEncode (.sARA, [(0,0)], R))
      (baseEncode (.sEL1, [], .r1 2 :: R)) := by rfl

private theorem first_u (L : BaseL) (R : BaseR) :
    ReachesIn tm 5 (baseEncode (.sARA, (0,0)::(2,0)::L, R))
      (baseEncode (.sEL1, (1,0)::L, .r1 2 :: R)) := by rfl

private theorem first_v (L : BaseL) (R : BaseR) :
    ReachesIn tm 6 (baseEncode (.sARA, (0,0)::(0,0)::(1,0)::L, R))
      (baseEncode (.sEL1, (1,0)::L, .r1 3 :: R)) := by rfl

'''
for n,t in d.items():
    if n not in extra:continue
    if n in low:t=atom(t.split(':=')[0])
    if n=='sARA_00_flush':
        t=t[:t.index('    · have h1')]+'''    · exact BR.of_reachesIn (first_n R)
    · rw [revL_append, encStream_append]
      simp only [revL, encStream, repCons]
      have h1 := BR.of_reachesIn (first_u (repQ x (revL xs [])) R)
      have h3 := sEL1_10_flush_revL xs x [] (.r1 2 :: R)
      have h4 := BR.of_reachesIn (sEL1_10_nil_r12_exit (encStream xs
        (repCons (.r1 3) x (.r1 2 :: R))))
      exact (h1.trans (h3.trans h4)).mono (by omega)
  · have h3 := BR.of_reachesIn (first_v (repQ c' (revL ms [])) R)
    have h4 := sEL1_10_flush_revL ms c' [] (.r1 3 :: R)
    have h5 := BR.of_reachesIn (sEL1_10_nil_r12_exit (encStream ms
      (repCons (.r1 3) c' (.r1 3 :: R))))
    have htot := h3.trans (h4.trans h5)
    rw [repCons_cons_end] at htot
    exact htot.mono (by omega)

'''
    t=t.replace('ℕ','Nat').replace('le_rfl','(Nat.le_refl _)').replace('base_sARA_succ 1 0','base_sARA_20')
    t=t.replace('conv_lhs =>','conv => lhs;').replace('set ','let ').replace(', add_zero]',', Nat.add_zero]')
    t=t.replace('List.dropLast_singleton','List.dropLast').replace('List.sum_append','raw_sum_append')
    out+=t
out+='\n'.join('#print axioms '+n for n in sorted(targets))+'\nend Bell295.Variants.More\n'
p=Path('variants/Extras135.lean')
p.write_text(out)
print('generated',out.count('\n'),'lines')
