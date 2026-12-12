/-
Copyright (c) 2026 Google LLC. All rights reserved.
Licensed under Apache 2.0. See LICENSE and NOTICE.
Modified for a direct Std-only proof of the literal machine, retaining
only the lemmas needed for the selected branches. The raw base reductions
are checked from scratch against our direct table.
-/
import Raw295

namespace Bell295
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false


private def pack : Nat → Nat → Bits → Bits
 | 0,_,xs => xs
 | k+1,v,xs => push (v%2 == 1) (pack k (v/2) xs)

theorem base_sARA_nil (bR : BaseR) :
    ReachesIn tm 6 (baseEncode (.sARA, [], bR)) (baseEncode (.sARB, [(0, 0)], bR)) := by
  have heq : (⟨.C,false,(pack 1 0 (Rrest bR)),(pack 2 2 black)⟩ : Conf) = ⟨.C,false,(pack 1 0 (Rrest bR)),(pack 3 2 black)⟩ := by
    simp [pack, push_blank]
  rw [← show ⟨.C,false,(pack 1 0 (Rrest bR)),(pack 2 2 black)⟩ = baseEncode (.sARB, [(0, 0)], bR) from heq]
  rfl

theorem base_sEL1_nil (bR : BaseR) :
    ReachesIn tm 1 (baseEncode (.sEL1, [], bR)) (baseEncode (.sARA, [], bR)) := by
  rfl

theorem base_sARA_20 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 6 (baseEncode (.sARA, (2, 0) :: bL, bR))
      (baseEncode (.sARB, (0, 0) :: (0, 0) :: bL, bR)) := by
  rfl

theorem turnZ (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 13 (baseEncode (.sARB, (2, 0) :: bL, .r1 2 :: bR))
      (baseEncode (.sARB, (0, 1) :: bL, .r2 :: .r1 0 :: bR)) := by
  rfl

theorem sARB_one_P (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 13
      (baseEncode (.sARB, bL, .r2 :: .r1 0 :: bR))
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, bR)) := by
  rfl

theorem sEL1_r1_4_one_Q (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 37
      (baseEncode (.sEL1, (0, 0) :: (1, 0) :: bL, .r1 4 :: bR))
      (baseEncode (.sEL1, bL, .r1 4 :: .r2 :: .r1 0 :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=15) (c₂:=⟨.B,false,(pack 4 4 (Rrest bR)),(pack 8 104 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem era_top_turn_34 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 34
      (baseEncode (.sARB, (2, 0) :: bL, .r1 3 :: bR))
      (baseEncode (.sEL1, bL, .r1 4 :: .r3 :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=12) (c₂:=⟨.E,false,(pack 2 1 (Rrest bR)),(pack 9 211 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem sEL1_r1_4_20_Q (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 73
      (baseEncode (.sEL1, (2, 0) :: (0, 0) :: (1, 0) :: bL, .r1 4 :: bR))
      (baseEncode (.sEL1, bL, .r1 4 :: .r3 :: .r2 :: .r1 0 :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=51) (c₂:=⟨.B,false,(pack 4 4 (Rrest bR)),(pack 12 1192 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=29) (c₂:=⟨.A,false,(pack 12 1446 (Rrest bR)),(pack 4 4 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=7) (c₂:=⟨.C,true,(pack 12 1466 (Rrest bR)),(pack 4 6 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem sEL1_10_one_Q (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 7
      (baseEncode (.sEL1, (1, 0) :: (0, 0) :: (1, 0) :: bL, bR))
      (baseEncode (.sEL1, (1, 0) :: bL, .r1 3 :: bR)) := by
  rfl

theorem sEL1_10_one_20 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 6
      (baseEncode (.sEL1, (1, 0) :: (2, 0) :: bL, bR))
      (baseEncode (.sEL1, (1, 0) :: bL, .r1 2 :: bR)) := by
  rfl

theorem sEL1_10_10_one_Q (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 15
      (baseEncode (.sEL1, (1, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: bL, bR))
      (baseEncode (.sEL1, (1, 0) :: (1, 0) :: bL, .r2 :: .r1 0 :: bR)) := by
  rfl

theorem era_hub_entry_16 (bR : BaseR) :
    ReachesIn tm 16
      (baseEncode (.sEL1, [], .r1 2 :: bR))
      (baseEncode (.sARB, [], .r2 :: .r1 0 :: bR)) := by
  rfl

theorem era_hub_exit_35 (bR : BaseR) :
    ReachesIn tm 35
      (baseEncode (.sEL1, [], .r1 4 :: bR))
      (baseEncode (.sEL1, [], .r1 2 :: .r2 :: .r1 0 :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=13) (c₂:=⟨.B,false,(pack 4 4 (Rrest bR)),(pack 5 8 black)⟩) rfl ?_ rfl
  rfl

theorem era_subhub_reflect_47 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 47
      (baseEncode (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: bL, .r1 4 :: bR))
      (baseEncode (.sARB, (0, 1) :: bL, .r2 :: .r1 0 :: .r2 :: .r1 0 :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=25) (c₂:=⟨.D,true,(pack 4 5 (Rrest bR)),(pack 11 585 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=3) (c₂:=⟨.B,true,(pack 12 1453 (Rrest bR)),(pack 3 3 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem sARB_01_r13_entry (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 28
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, (.r1 3) :: bR))
      (baseEncode (.sEL1, (1, 0) :: bL, (.r1 2) :: .r3 :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=6) (c₂:=⟨.B,false,(pack 6 29 (Rrest bR)),(pack 6 17 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem sARB_01_r13_exit (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 8
      (baseEncode (.sEL1, (1, 0) :: (0, 1) :: bL, bR))
      (baseEncode (.sEL1, bL, (.r1 4) :: bR)) := by
  rfl

theorem sEL1_01_20_r1_4 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 47
      (baseEncode (.sEL1, (0, 1) :: (2, 0) :: bL, (.r1 4) :: bR))
      (baseEncode (.sARB, (0, 0) :: bL, .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=25) (c₂:=⟨.D,true,(pack 4 5 (Rrest bR)),(pack 10 265 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=3) (c₂:=⟨.B,true,(pack 12 1453 (Rrest bR)),(pack 2 1 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem sEL1_20_nil_r1_4 (bR : BaseR) :
    ReachesIn tm 71
      (baseEncode (.sEL1, [(2, 0)], (.r1 4) :: bR))
      (baseEncode (.sEL1, [], (.r1 2) :: .r3 :: .r2 :: (.r1 0) :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=49) (c₂:=⟨.B,false,(pack 4 4 (Rrest bR)),(pack 7 40 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=27) (c₂:=⟨.D,false,(pack 10 360 (Rrest bR)),(pack 3 5 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=5) (c₂:=⟨.C,true,(pack 12 1466 (Rrest bR)),(pack 1 0 black)⟩) rfl ?_ rfl
  rfl

theorem sARB_r3_r12_wrap_core (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 21
      (baseEncode (.sARB, bL, .r3 :: (.r1 2) :: bR))
      (baseEncode (.sARB, (0, 1) :: bL, .r2 :: (.r1 0) :: bR)) := by
  rfl

theorem eatStream_base_1 (bR : BaseR) :
    ReachesIn tm 134
      (baseEncode (.sARA, [], (.r1 2) :: (.r1 3) :: (.r1 2) :: bR))
      (baseEncode (.sARB, [(0, 1), (0, 0), (1, 0), (2, 0)], .r2 :: (.r1 0) :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=112) (c₂:=⟨.C,false,(pack 12 1090 (Rrest bR)),(pack 4 4 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=90) (c₂:=⟨.C,false,(pack 8 68 (Rrest bR)),(pack 8 68 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=68) (c₂:=⟨.B,true,(pack 18 72977 (Rrest bR)),(pack 1 1 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=46) (c₂:=⟨.B,true,(pack 14 4561 (Rrest bR)),(pack 5 9 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=24) (c₂:=⟨.B,true,(pack 10 285 (Rrest bR)),(pack 9 137 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=2) (c₂:=⟨.B,true,(pack 6 22 (Rrest bR)),(pack 13 2198 black)⟩) rfl ?_ rfl
  rfl

theorem eatStream_base_2_entry (bR : BaseR) :
    ReachesIn tm 263
      (baseEncode (.sARA, [], (.r1 2) :: (.r1 3) :: (.r1 3) :: bR))
      (baseEncode (.sEL1, [], (.r1 2) :: .r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
        :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=241) (c₂:=⟨.C,false,(pack 13 2114 (Rrest bR)),(pack 4 4 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=219) (c₂:=⟨.C,false,(pack 9 132 (Rrest bR)),(pack 8 68 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=197) (c₂:=⟨.B,true,(pack 19 138513 (Rrest bR)),(pack 1 1 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=175) (c₂:=⟨.B,true,(pack 15 8657 (Rrest bR)),(pack 5 9 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=153) (c₂:=⟨.B,true,(pack 11 541 (Rrest bR)),(pack 9 137 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=131) (c₂:=⟨.B,true,(pack 7 38 (Rrest bR)),(pack 13 2198 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=109) (c₂:=⟨.A,false,(pack 11 928 (Rrest bR)),(pack 9 137 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=87) (c₂:=⟨.B,true,(pack 9 232 (Rrest bR)),(pack 11 564 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=65) (c₂:=⟨.B,false,(pack 15 15056 (Rrest bR)),(pack 5 12 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=43) (c₂:=⟨.A,false,(pack 15 15062 (Rrest bR)),(pack 5 10 black)⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=21) (c₂:=⟨.B,true,(pack 21 964006 (Rrest bR)),(pack 1 0 black)⟩) rfl ?_ rfl
  rfl

theorem sARB_r12_r3_r12_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 43
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, (.r1 2) :: .r3 :: (.r1 2) :: bR))
      (baseEncode (.sARB, (0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: bL, .r2 :: (.r1 0) :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=21) (c₂:=⟨.C,false,(pack 9 142 (Rrest bR)),(pack 10 274 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem sARB_r12_r3_r13_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 174
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: bL,
        (.r1 2) :: .r3 :: (.r1 3) :: bR))
      (baseEncode (.sEL1, bL, (.r1 4) :: .r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
        :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=152) (c₂:=⟨.C,false,(pack 10 270 (Rrest bR)),(pack 15 9490 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=130) (c₂:=⟨.D,false,(pack 6 19 (Rrest bR)),(pack 19 151853 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=108) (c₂:=⟨.B,false,(pack 10 464 (Rrest bR)),(pack 15 9488 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=86) (c₂:=⟨.D,false,(pack 8 116 (Rrest bR)),(pack 17 37993 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=64) (c₂:=⟨.E,false,(pack 14 7528 (Rrest bR)),(pack 11 603 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=42) (c₂:=⟨.F,false,(pack 18 120501 (Rrest bR)),(pack 7 37 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=20) (c₂:=⟨.D,false,(pack 20 482003 (Rrest bR)),(pack 5 13 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem x1_entry (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 197
      (baseEncode (.sARB, (0, 1) :: (0, 0) :: (1, 0) :: bL, .r2 :: (.r1 0) :: (.r1 2) :: .r3
        :: (.r1 3) :: bR))
      (baseEncode (.sARB, (0, 1) :: bL, .r2 :: (.r1 0) :: .r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0)
        :: .r3 :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=175) (c₂:=⟨.C,false,(pack 15 8662 (Rrest bR)),(pack 13 2408 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=153) (c₂:=⟨.D,false,(pack 5 8 (Rrest bR)),(pack 23 2466385 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=131) (c₂:=⟨.D,true,(pack 3 3 (Rrest bR)),(pack 25 9865577 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=109) (c₂:=⟨.D,false,(pack 13 3725 (Rrest bR)),(pack 15 9635 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=87) (c₂:=⟨.A,true,(pack 13 3764 (Rrest bR)),(pack 15 9635 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=65) (c₂:=⟨.E,true,(pack 15 15057 (Rrest bR)),(pack 13 2411 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=43) (c₂:=⟨.D,false,(pack 19 241000 (Rrest bR)),(pack 9 149 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=21) (c₂:=⟨.C,true,(pack 21 964026 (Rrest bR)),(pack 7 36 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem sEL1_00_r1_4 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 10
      (baseEncode (.sEL1, (0, 0) :: bL, (.r1 4) :: bR))
      (baseEncode (.sARA, bL, .r2 :: (.r1 2) :: bR)) := by
  rfl

theorem sARA_one_Q (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 15
      (baseEncode (.sARA, (0, 0) :: (1, 0) :: bL, bR))
      (baseEncode (.sARA, bL, .r2 :: (.r1 0) :: bR)) := by
  rfl

theorem sARA_20_exit (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 17
      (baseEncode (.sEL1, (1, 0) :: (0, 0) :: (0, 0) :: bL, bR))
      (baseEncode (.sARA, bL, .r2 :: (.r1 1) :: bR)) := by
  rfl

theorem sARA_nil_exit (bR : BaseR) :
    ReachesIn tm 42
      (baseEncode (.sEL1, [(1, 0), (0, 0)], bR))
      (baseEncode (.sEL1, [], (.r1 2) :: .r3 :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=20) (c₂:=⟨.B,false,(pack 6 19 (Rrest bR)),(pack 2 0 black)⟩) rfl ?_ rfl
  rfl

theorem sARB_r3_r12_r13_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 107
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, .r3 :: (.r1 2) :: (.r1 3) :: bR))
      (baseEncode (.sEL1, bL, (.r1 4) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=85) (c₂:=⟨.D,false,(pack 10 267 (Rrest bR)),(pack 10 301 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=63) (c₂:=⟨.D,false,(pack 6 19 (Rrest bR)),(pack 14 4817 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=41) (c₂:=⟨.A,true,(pack 12 1860 (Rrest bR)),(pack 8 75 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=19) (c₂:=⟨.E,true,(pack 14 7441 (Rrest bR)),(pack 6 27 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem m2_m3_halt_turn_core (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 713
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, (.r1 2) :: .r3 :: (.r1 2) :: .r3 :: (.r1 3)
        :: (.r1 3) :: (.r1 3) :: bR))
      (baseEncode (.sEL1, (0, 0) :: bL, (.r1 4) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2
        :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=691) (c₂:=⟨.C,false,(pack 28 69275278 (Rrest bR)),(pack 10 274 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=669) (c₂:=⟨.D,false,(pack 24 4329707 (Rrest bR)),(pack 14 4397 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=647) (c₂:=⟨.E,false,(pack 14 4228 (Rrest bR)),(pack 24 4502691 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=625) (c₂:=⟨.A,true,(pack 14 4231 (Rrest bR)),(pack 24 4502708 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=603) (c₂:=⟨.E,true,(pack 22 1083206 (Rrest bR)),(pack 16 17591 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=581) (c₂:=⟨.A,true,(pack 24 4332904 (Rrest bR)),(pack 14 4397 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=559) (c₂:=⟨.C,false,(pack 24 4332904 (Rrest bR)),(pack 14 4388 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=537) (c₂:=⟨.C,false,(pack 32 1109224282 (Rrest bR)),(pack 6 17 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=515) (c₂:=⟨.B,true,(pack 24 4332907 (Rrest bR)),(pack 14 4517 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=493) (c₂:=⟨.B,false,(pack 14 4231 (Rrest bR)),(pack 24 4625572 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=471) (c₂:=⟨.C,false,(pack 12 1062 (Rrest bR)),(pack 26 18502294 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=449) (c₂:=⟨.B,true,(pack 16 17312 (Rrest bR)),(pack 22 1156392 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=427) (c₂:=⟨.C,false,(pack 14 4328 (Rrest bR)),(pack 24 4625588 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=405) (c₂:=⟨.A,false,(pack 22 1108806 (Rrest bR)),(pack 16 18068 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=383) (c₂:=⟨.C,true,(pack 22 1108826 (Rrest bR)),(pack 16 18070 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=361) (c₂:=⟨.B,false,(pack 26 17741219 (Rrest bR)),(pack 12 1132 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=339) (c₂:=⟨.B,true,(pack 32 1135438657 (Rrest bR)),(pack 6 17 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=317) (c₂:=⟨.D,true,(pack 28 70964917 (Rrest bR)),(pack 10 265 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=295) (c₂:=⟨.B,true,(pack 36 18167018925 (Rrest bR)),(pack 2 1 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=273) (c₂:=⟨.B,false,(pack 26 17741229 (Rrest bR)),(pack 12 1320 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=251) (c₂:=⟨.E,true,(pack 18 69301 (Rrest bR)),(pack 20 338251 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=229) (c₂:=⟨.B,true,(pack 10 270 (Rrest bR)),(pack 28 86592082 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=207) (c₂:=⟨.B,false,(pack 6 19 (Rrest bR)),(pack 32 1385473324 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=185) (c₂:=⟨.B,true,(pack 12 1857 (Rrest bR)),(pack 26 21648020 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=163) (c₂:=⟨.B,false,(pack 8 116 (Rrest bR)),(pack 30 346368360 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=141) (c₂:=⟨.A,true,(pack 16 30115 (Rrest bR)),(pack 22 1353000 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=119) (c₂:=⟨.B,false,(pack 16 30125 (Rrest bR)),(pack 22 1353005 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=97) (c₂:=⟨.B,true,(pack 22 1928006 (Rrest bR)),(pack 16 21142 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=75) (c₂:=⟨.A,false,(pack 26 30848416 (Rrest bR)),(pack 12 1321 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=53) (c₂:=⟨.B,true,(pack 24 7712104 (Rrest bR)),(pack 14 5300 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=31) (c₂:=⟨.D,true,(pack 30 493574865 (Rrest bR)),(pack 8 81 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=9) (c₂:=⟨.A,false,(pack 30 493574870 (Rrest bR)),(pack 8 90 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem sARB_r2_nil_entry (bL : BaseL) :
    ReachesIn tm 20
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, [.r2]))
      (baseEncode (.sEL1, (1, 0) :: bL, [(.r1 3), .r2])) := by
  have heq : (⟨.B,false,(pack 9 417 black),(pack 2 1 (Lword bL))⟩ : Conf) = ⟨.B,false,(pack 10 417 black),(pack 2 1 (Lword bL))⟩ := by
    simp [pack, push_blank]
  rw [← show ⟨.B,false,(pack 9 417 black),(pack 2 1 (Lword bL))⟩ = baseEncode (.sEL1, (1, 0) :: bL, [(.r1 3), .r2]) from heq]
  rfl

theorem sARB_01_r3_r2_bounce (bL : BaseL) :
    ReachesIn tm 55
      (baseEncode (.sARB, (0, 1) :: bL, [.r2, (.r1 0), .r3, .r2]))
      (baseEncode (.sEL1, bL, [(.r1 4), (.r1 3), (.r1 2), .r2])) := by
  refine reachesIn_trans_eq (n:=22) (m:=33) (c₂:=⟨.D,false,(pack 3 3 black),(pack 14 6737 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=11) (c₂:=⟨.A,true,(pack 10 836 black),(pack 8 105 (Lword bL))⟩) rfl ?_ rfl
  have heq : (⟨.B,(Lword bL 0),(pack 19 428097 black),(drop1 (Lword bL))⟩ : Conf) = ⟨.B,(Lword bL 0),(pack 20 428097 black),(drop1 (Lword bL))⟩ := by
    simp [pack, push_blank]
  rw [← show ⟨.B,(Lword bL 0),(pack 19 428097 black),(drop1 (Lword bL))⟩ = baseEncode (.sEL1, bL, [(.r1 4), (.r1 3), (.r1 2), .r2]) from heq]
  rfl

theorem sARB_r2_r12_flush_entry (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 13
      (baseEncode (.sARB, bL, .r2 :: (.r1 2) :: bR))
      (baseEncode (.sEL1, (1, 0) :: bL, .r2 :: (.r1 0) :: bR)) := by
  rfl

theorem sARB_r2_r11_flush_entry (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 13
      (baseEncode (.sARB, bL, .r2 :: (.r1 1) :: bR))
      (baseEncode (.sEL1, (1, 0) :: bL, .r3 :: bR)) := by
  rfl

theorem sEL1_10_nil_r12_exit (bR : BaseR) :
    ReachesIn tm 6
      (baseEncode (.sEL1, [(1, 0)], bR))
      (baseEncode (.sEL1, [], (.r1 2) :: bR)) := by
  rfl

theorem sEL1_10_00_Q_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 44
      (baseEncode (.sEL1, (1, 0) :: (0, 0) :: (0, 0) :: (1, 0) :: bL, bR))
      (baseEncode (.sEL1, bL, (.r1 4) :: .r3 :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=22) (c₂:=⟨.B,false,(pack 6 19 (Rrest bR)),(pack 5 12 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem base_sARB_r3_clean (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 8 (baseEncode (.sARB, bL, .r3 :: bR)) (baseEncode (.sARB, (2, 0) :: bL, bR)) := by
  rfl

end Bell295
