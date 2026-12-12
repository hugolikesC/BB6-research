/-
Copyright (c) 2026 Google LLC. All rights reserved.
Licensed under Apache 2.0. See LICENSE and NOTICE.
Modified for a direct Std-only proof of the literal machine, retaining
only the lemmas needed for the selected branches. The raw base reductions
are checked from scratch against our direct table.
-/
import Bounce295

namespace Bell295
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

private theorem era_hub_entry_16_p (n : Nat) (R : BaseR) :
    BR 16 (.sEL1, [], .r1 2 :: repP n R) (.sARB, [], repP (n + 1) R) :=
  BR.of_reachesIn (era_hub_entry_16 (repP n R))

private theorem era_subhub_reflect_47_p (L : BaseL) (n : Nat) (R : BaseR) :
    BR 47 (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: L, .r1 4 :: repP n R)
      (.sARB, (0, 1) :: L, repP (n + 2) R) :=
  BR.of_reachesIn (era_subhub_reflect_47 L (repP n R))

private theorem sEL1_01_20_r1_4_p (L : BaseL) (n : Nat) (R : BaseR) :
    BR 47 (.sEL1, (0, 1) :: (2, 0) :: L, .r1 4 :: repP n R)
      (.sARB, (0, 0) :: L, repP (n + 2) R) :=
  BR.of_reachesIn (sEL1_01_20_r1_4 L (repP n R))

private theorem repCons_pos (s : SegR) {n : Nat} (hn : 1 ≤ n) (R : BaseR) :
    repCons s n R = s :: repCons s (n - 1) R := by
  cases n with
  | zero => omega
  | succ m => rfl

private theorem repQ_pos {n : Nat} (hn : 1 ≤ n) (L : BaseL) :
    repQ n L = (0, 0) :: (1, 0) :: repQ (n - 1) L := by
  cases n with
  | zero => omega
  | succ m => rfl

private theorem repP_one_repP (n : Nat) (R : BaseR) :
    repP 1 (repP n R) = repP (n + 1) R := rfl

private theorem encBlocks_snoc (A : List Nat) (x : Nat) (R : BaseR) :
    encBlocks A (repP x (.r3 :: R)) = encBlocks (A ++ [x]) R := by
  rw [encBlocks_append]; rfl

private theorem revL_split_head (H : Nat) (A : List Nat) :
    ∃ msL cL, revL A ((2, 0) :: repQ H []) = (2, 0) :: repQ cL (revL msL []) ∧
      msL ++ [cL] = H :: A := by
  rcases list_eq_nil_or_snoc A with rfl | ⟨A', aLast, rfl⟩
  · exact ⟨[], H, rfl, rfl⟩
  · refine ⟨H :: A', aLast, ?_, by simp⟩
    rw [revL_append]
    rfl

private theorem fibB_k4_ge (k' : Nat) : 11 ≤ fibB (k' + 4) := by
  have h2 := fibB_ge_three (k' + 2) (by omega)
  have h1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have h3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  have h4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  omega

def tailM2_m1 (k' : Nat) : BaseR :=
  repCons (.r1 3) (fibB (k' + 4) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))

def tailTk_m3 (k' : Nat) : BaseR :=
  repCons (.r1 3) (fibB (k' + 2) - 3) (.r1 2 :: .r3 :: baseT k')

theorem bounce_M2_halt_gt (k' : Nat) (A : List Nat) (hA : AllPos A) (x : Nat)
    (hx : fibB (k' + 4) + 1 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM2_m1 k'))
      (.sARA, (0, 1) :: repQ (x - fibB (k' + 4) - 1) (revL A ((2, 0) :: repQ (A.sum + x - 2) [])),
        repP (2 * fibB (k' + 4)) (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))) := by
  have h4 := fibB_k4_ge k'
  let L_under := revL A ((2, 0) :: repQ (A.sum + x - 2) [])
  have hH : A.sum + (x - 1) - 1 = A.sum + x - 2 := by omega
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM2_m1 k')).cast_dst (by
    have hq : x - 1 = (fibB (k' + 4) - 1) + (x - fibB (k' + 4)) := by omega
    have hr : fibB (k' + 4) - 1 = (fibB (k' + 4) - 1) + 0 := by omega
    (conv => lhs; rw [hH, hq]; dsimp only [tailM2_m1]; rw [hr]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 4) - 1) 1 (by omega) [] trivial
    (x - fibB (k' + 4)) 0 L_under (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repCons] at h2
  have h3 := (subhub_r12_step1_nil (1 + 2 * (fibB (k' + 4) - 1))
    ((0, 1) :: repQ (x - fibB (k' + 4)) L_under) (.r1 2 :: .r3 :: baseT (k' + 2))).cast_dst (by
      have hq : x - fibB (k' + 4) = (x - fibB (k' + 4) - 1) + 1 := by omega
      have ha : 1 + 2 * (fibB (k' + 4) - 1) = 2 * fibB (k' + 4) - 1 := by omega
      (conv => lhs; rw [hq, ha]); try rfl)
  have h4' := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 4) - 1) L_under)
    (2 * fibB (k' + 4) - 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2))).cast_dst (by
      have ha : 2 * fibB (k' + 4) - 1 + 2 = 2 * fibB (k' + 4) + 1 := by omega
      change _ = (Mode.sARB, (0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under,
        encBlocks [] (repP (2 * fibB (k' + 4) + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3
          :: .r1 3 :: tailTk_m3 k')))
      (conv => lhs; rw [baseT_split_three k', ha]); try rfl)
  have h5 := m2_m3_halt_turn [] (2 * fibB (k' + 4)) ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under)
    (tailTk_m3 k')
  simp only [revL] at h5
  have h6 := BR.of_reachesIn (sEL1_00_r1_4 (repQ (2 * fibB (k' + 4))
    ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under))
    (repP 5 (.r3 :: tailTk_m3 k')))
  have h7 := sARA_sweep_Q (2 * fibB (k' + 4)) ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under)
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  exact (h1.trans (h2.trans (h3.trans (h4'.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem bounce_M2_mid (k' : Nat) (A : List Nat) (hA : AllPos A) (x : Nat)
    (hx1 : 2 ≤ x) (hx2 : x ≤ fibB (k' + 4) - 1) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM2_m1 k'))
      (.sARB, [], repP (7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * x - 9)
        (.r3 :: encBlocks (A ++ [fibB (k' + 4) + x]) (repP (fibB (k' + 1) + 5)
          (.r1 3 :: baseT (k' + 1))))) := by
  have h4 := fibB_k4_ge k'
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A.sum + (x - 1) - 1) A
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM2_m1 k')).cast_dst (by
    have hq : x - 1 = (x - 1) + 0 := by omega
    have hr : fibB (k' + 4) - 1 = (x - 1) + (fibB (k' + 4) - x) := by omega
    (conv => lhs; rw [hrev, hq]; dsimp only [tailM2_m1]; rw [hr]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (x - 1) 1 (by omega) [] trivial 0
    (fibB (k' + 4) - x)
    ((2, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repQ] at h2
  have h2' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      repP (2 * x - 1) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - x - 1)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
    h2.cast_dst (by
      have ha : 1 + 2 * (x - 1) = 2 * x - 1 := by omega
      have hr : fibB (k' + 4) - x = (fibB (k' + 4) - x - 1) + 1 := by omega
      (conv => lhs; rw [ha, hr]); try rfl)
  have h3 := (sARB_01_20_step_to_00 (2 * x - 1) (by omega) [] trivial (repQ cL (revL msL []))
    (repCons (.r1 3) (fibB (k' + 4) - x - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))).cast_dst (by
      simp only [bounceOut, encBlocks]
      have ha : 2 * x - 1 + 2 * 1 = 2 * x + 1 := by omega
      rw [ha])
  by_cases hlt : x < fibB (k' + 4) - 1
  · have h3' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (2 * x + 1) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - x - 2)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
      h3.cast_dst (by
        have hr : fibB (k' + 4) - x - 1 = (fibB (k' + 4) - x - 2) + 1 := by omega
        (conv => lhs; rw [hr]); try rfl)
    have h4' := (sARB_00_drain_r13 (2 * x + 1) (by omega) [] trivial msL cL
      (repCons (.r1 3) (fibB (k' + 4) - x - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2)))).cast_dst (by
        (conv => lhs; simp only [coreOut, encBlocks, hcat]); try rfl)
    have h5 := (hub_drain_list (A.sum + (x - 1) - 1) A hA
      (repP (2 * x + 2) (.r3 :: repCons (.r1 3) (fibB (k' + 4) - x - 2)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
          (conv => lhs; rw [encBlocks_snoc]); try rfl)
    have h6 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4) + x - 6)
        (.r3 :: encBlocks (A ++ [(fibB (k' + 4) + x - 1) + 1]) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 4) - x - 2)
        (2 * (A.sum + (x - 1) - 1) + A.sum)
        (A ++ [2 * x + 2]) (validMids_append_one (2 * x + 2) hA)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 4) - x - 2) =
              3 * A.sum + fibB (k' + 4) + x - 6 := by omega
          have hl : 2 * x + 2 + (fibB (k' + 4) - x - 2) = fibB (k' + 4) + x - 1 + 1 := by omega
          rw [hp, hl])
    have h7 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + x - 6) (fibB (k' + 4) + x - 1) A hA
      (.r1 2 :: .r3 :: baseT (k' + 2))
    have h8 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + x - 6 + 1) (fibB (k' + 4) + x) A hA
      (by omega)).cast_dst (by
      have hp : 2 * (3 * A.sum + fibB (k' + 4) + x - 6 + 1) + A.sum + (fibB (k' + 4) + x)
        + fibB (k' + 2) + 1 =
          7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * x - 9 := by omega
      rw [hp])
    have h7' : BR 40 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4) + x - 6 + 1)
        (.r3 :: encBlocks A (repP (fibB (k' + 4) + x + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))) :=
      h7.cast_dst (by
      have hl : fibB (k' + 4) + x - 1 + 2 = fibB (k' + 4) + x + 1 := by omega
      (conv => lhs; rw [hl]); try rfl)
    exact (h1.trans (h2'.trans (h3'.trans (h4'.trans (h5.trans (h6.trans (h7'.trans h8))))))).mono
      (by omega)
  · have hxeq : x = fibB (k' + 4) - 1 := by omega
    subst hxeq
    have h3' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (2 * fibB (k' + 4) - 1) (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))) :=
      h3.cast_dst (by
        have ha : 2 * (fibB (k' + 4) - 1) + 1 = 2 * fibB (k' + 4) - 1 := by omega
        have hr : fibB (k' + 4) - (fibB (k' + 4) - 1) - 1 = 0 := by omega
        (conv => lhs; rw [ha, hr]); try rfl)
    have h4' := subhub_r12_step1_nil (2 * fibB (k' + 4) - 1) ((0, 0) :: repQ cL (revL msL []))
      (.r1 2 :: .r3 :: baseT (k' + 2))
    have h5 := (sEL1_00_drain_to_hub msL cL (repP (2 * fibB (k' + 4) - 1)
      (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      (conv => lhs; rw [hcat, repP_one_repP]); try rfl)
    have h6 := hub_drain_list (A.sum + (fibB (k' + 4) - 1 - 1) - 1) A hA
      (repP ((2 * fibB (k' + 4) - 1) + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
    have h7 := (m2_m3_hub_finish k' (2 * (A.sum + (fibB (k' + 4) - 1 - 1) - 1) + A.sum)
      (2 * fibB (k' + 4) - 1) A hA (by omega)).cast_dst (by
        have hp : 2 * (2 * (A.sum + (fibB (k' + 4) - 1 - 1) - 1) + A.sum) + A.sum +
            (2 * fibB (k' + 4) - 1) + fibB (k' + 2) + 1 =
            7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * (fibB (k' + 4) - 1) - 9 := by omega
        have hl : 2 * fibB (k' + 4) - 1 = fibB (k' + 4) + (fibB (k' + 4) - 1) := by omega
        rw [hp, hl])
    exact (h1.trans (h2'.trans (h3'.trans (h4'.trans (h5.trans (h6.trans h7)))))).mono (by omega)

end Bell295
