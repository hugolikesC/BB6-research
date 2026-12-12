/-
Copyright (c) 2026 Google LLC. All rights reserved.
Licensed under Apache 2.0. See LICENSE and NOTICE.
Modified for a direct Std-only proof of the literal machine, retaining
only the lemmas needed for the selected branches. The raw base reductions
are checked from scratch against our direct table.
-/
import Streams295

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

private theorem sARB_01_bounce_chain_r13 (ms : List Nat) (m : Nat) (L : BaseL) (R : BaseR) :
    BR 36 (.sARB, (0, 1) :: L, encBlocks ms (repP (m + 1) (.r1 3 :: R)))
      (.sEL1, L, .r1 4 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))) := by
  have h1 := sARB_sweep_encBlocks ms ((0, 1) :: L) (repP (m + 1) (.r1 3 :: R))
  have h2 := BR.of_reachesIn (sARB_sweep_P (m + 1) (revL ms ((0, 1) :: L)) (.r1 3 :: R))
  have h3 := BR.of_reachesIn (sARB_01_r13_entry (repQ m (revL ms ((0, 1) :: L))) R)
  have h4 := sEL1_10_flush_revL ms m ((0, 1) :: L) (.r1 2 :: .r3 :: R)
  have h5 := BR.of_reachesIn (sARB_01_r13_exit L (encStream ms (repCons (.r1 3) m
    (.r1 2 :: .r3 :: R))))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

private theorem sEL1_01_to_Z_finish_cons (H aLast p1 : Nat) (A_pre : List Nat) (hA_pre : AllPos A_pre)
    (R : BaseR) :
    BR 40 (.sEL1, (0, 1) :: (2, 0) :: repQ (aLast + 1) (revL A_pre ((2, 0) :: repQ H [])),
        .r1 4 :: repP p1 (.r1 3 :: R))
      (.sARB, [], repP (H + p1 + 2) (.r3 :: encBlocks (A_pre ++ [aLast + p1 + 2])
        (.r1 2 :: .r3 :: R))) := by
  have h1 := sEL1_01_20_to_Z_turn_nil aLast p1 (revL A_pre ((2, 0) :: repQ H [])) R
  have h2 := (sEL1_r1_4_sweep_chain_H A_pre hA_pre H aLast (.r3 :: repCons (.r1 3) (p1 + 1)
    (.r1 2 :: .r3 :: R))).cast_dst (by (conv => lhs; rw [encBlocks_snoc]); try rfl)
  have h3 : BR 0 _ (.sEL1, [], .r1 2 :: repP (H + (p1 + 1)) (.r3 :: encBlocks
    (A_pre ++ [aLast + 1 + (p1 + 1)]) (.r1 2 :: .r3 :: R))) :=
    ((BR.of_reachesIn (hub_multi_bounce (p1 + 1) H (A_pre ++ [aLast + 1])
      (validMids_append_one (aLast + 1) hA_pre) (.r1 2 :: .r3 :: R))).mono (Nat.zero_le _)).cast_dst
        (by
        rw [bounceOut_append_single])
  have h4 := (era_hub_entry_16_p (H + (p1 + 1)) (.r3 :: encBlocks (A_pre ++ [aLast + 1 + (p1 + 1)])
    (.r1 2 :: .r3 :: R))).cast_dst (by
    have hp : H + (p1 + 1) + 1 = H + p1 + 2 := by omega
    have hl : aLast + 1 + (p1 + 1) = aLast + p1 + 2 := by omega
    rw [hp, hl])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

def tailM1 (k' : Nat) : BaseR :=
  repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
    (.r1 2 :: .r3 :: baseT (k' + 1)))

def tailM1_m1 (k' : Nat) : BaseR :=
  repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
    (.r1 2 :: .r3 :: baseT (k' + 1)))

def tailM2 (k' : Nat) : BaseR :=
  repCons (.r1 3) (fibB (k' + 4)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))

theorem bounce_S1 (A : List Nat) (hA : AllPos A) (x : Nat) (hx : 3 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: baseT 1))
      (.sARB, [], repP (A.sum + x - 1) (.r3 :: encBlocks A (repP (x - 2) (.r1 3 :: baseT 2)))) := by
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: baseT 1)).cast_dst (by
    have hq : repQ (x - 1) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) [])) =
        repQ (fibB 1 + 1 + (x - 3)) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) [])) :=
      congrArg (fun n => repQ n _) (by simp [fibB]; omega)
    (conv => lhs; rw [hq]); try rfl)
  have h2 := climbTk_pass 1 0 (x - 3) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) []))
  simp only [Nat.zero_add] at h2
  have h3 := (sARB_01_bounce_r13 (fibB 2 + 1) (repQ (x - 3) (revL A
    ((2, 0) :: repQ (A.sum + (x - 1) - 1) []))) (baseTm1 1)).cast_dst (by
    rw [baseT_succ_cons 1])
  have h4 := (sEL1_r1_4_sweep_chain_to_arb_H A hA (A.sum + (x - 1) - 1) (x - 3)
    (.r1 3 :: baseT 2)).cast_dst (by
    have hp : A.sum + (x - 1) - 1 + 1 = A.sum + x - 1 := by omega
    have hc : x - 3 + 1 = x - 2 := by omega
    rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem bounce_Z1_cons (a0 : Nat) (A_rest : List Nat) (hA : AllPos A_rest) (a : Nat) (ha : 2 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []), repP 1 (.r3 :: baseT 1))
      (.sARB, [], repP (a0 + 1) (.r3 :: encBlocks A_rest (repP (a - 1) (.r1 3 :: baseT 2)))) := by
  have hq : repQ a (revL (a0 :: A_rest) []) = repQ (fibB 1 + 1 + (a - 2))
    (revL (a0 :: A_rest) []) :=
    congrArg (fun n => repQ n _) (by simp [fibB]; omega)
  rw [hq]
  have h1 := climbTk_pass 1 0 (a - 2) (revL A_rest ((2, 0) :: repQ a0 []))
  simp only [Nat.zero_add] at h1
  have h2 := (sARB_01_bounce_r13 (fibB 2 + 1) (repQ (a - 2) (revL A_rest ((2, 0) :: repQ a0 [])))
    (baseTm1 1)).cast_dst (by
    rw [baseT_succ_cons 1])
  have h3 := (sEL1_r1_4_sweep_chain_to_arb_H A_rest hA a0 (a - 2) (.r1 3 :: baseT 2)).cast_dst (by
    have hc : a - 2 + 1 = a - 1 := by omega
    rw [hc])
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem bounce_S_gt (k' : Nat) (A : List Nat) (hA : AllPos A) (x : Nat) (hx : fibB (k' + 2) + 2 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (A.sum + x - 1) (.r3 :: encBlocks A (repP (x - fibB (k' + 2) - 1)
        (.r1 3 :: baseT (k' + 3))))) := by
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: baseT (k' + 2))).cast_dst (by
    have hq : repQ (x - 1) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) [])) =
        repQ (fibB (k' + 2) + 1 + (x - fibB (k' + 2) - 2)) (revL A
          ((2, 0) :: repQ (A.sum + (x - 1) - 1) [])) :=
      congrArg (fun n => repQ n _) (by omega)
    (conv => lhs; rw [hq]); try rfl)
  have h2 := climbTk_pass (k' + 2) 0 (x - fibB (k' + 2) - 2) (revL A
    ((2, 0) :: repQ (A.sum + (x - 1) - 1) []))
  simp only [Nat.zero_add] at h2
  have h3 := (sARB_01_bounce_r13 (fibB (k' + 3) + 1)
    (repQ (x - fibB (k' + 2) - 2) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) [])))
      (baseTm1 (k' + 2))).cast_dst (by
      rw [baseT_succ_cons (k' + 2)])
  have h4 := (sEL1_r1_4_sweep_chain_to_arb_H A hA (A.sum + (x - 1) - 1) (x - fibB (k' + 2) - 2)
    (.r1 3 :: baseT (k' + 3))).cast_dst (by
      have hp : A.sum + (x - 1) - 1 + 1 = A.sum + x - 1 := by omega
      have hc : x - fibB (k' + 2) - 2 + 1 = x - fibB (k' + 2) - 1 := by omega
      rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

private theorem bounce_S_eq_mid (k' : Nat) (A : List Nat) (hA : AllPos A) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [fibB (k' + 2)]) (.r3 :: baseT (k' + 2)))
      (.sEL1, (0, 1) :: revL A ((2, 0) :: repQ (A.sum + fibB (k' + 2) - 1) []),
        .r1 4 :: repP (fibB (k' + 3)) (.r1 3 :: baseT (k' + 1))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  have h1 := eatStream_nonempty A hA (fibB (k' + 2)) (by omega) (.r3 :: baseT (k' + 2))
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2)) 1 (by omega) [] trivial 0 0
    (revL A ((2, 0) :: repQ (A.sum + fibB (k' + 2) - 1) [])) (.r1 2 :: .r3 :: baseT k'))).mono
      (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repCons, Nat.add_zero] at h2
  have h3 := (sARB_r3_r12_wrap (1 + 2 * fibB (k' + 2))
    ((0, 1) :: revL A ((2, 0) :: repQ (A.sum + fibB (k' + 2) - 1) [])) (.r3 :: baseT k')).cast_dst
      (by
      have hq : 1 + 2 * fibB (k' + 2) = fibB k' + 1 + fibB (k' + 3) := by omega
      rw [hq])
  have h4 := climbTk_pass k' 0 (fibB (k' + 3)) ((0, 1) :: revL A ((2, 0)
    :: repQ (A.sum + fibB (k' + 2) - 1) []))
  simp only [Nat.zero_add] at h4
  have h5 := (sARB_01_bounce_r13 (fibB (k' + 1) + 1)
    (repQ (fibB (k' + 3)) ((0, 1) :: revL A ((2, 0) :: repQ (A.sum + fibB (k' + 2) - 1) [])))
      (baseTm1 k')).cast_dst (by
      rw [baseT_succ_cons k'])
  have h6 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 3))
    ((0, 1) :: revL A ((2, 0) :: repQ (A.sum + fibB (k' + 2) - 1) [])) (.r1 3 :: baseT (k' + 1)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))).mono (by omega)

theorem bounce_S_eq_cons (k' : Nat) (A_pre : List Nat) (hA_pre : AllPos A_pre) (aLast : Nat)
    (haLast : 1 ≤ aLast) :
    BR 40 (.sARA, [], .r1 2 :: encStream ((A_pre ++ [aLast]) ++ [fibB (k' + 2)])
      (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP ((A_pre ++ [aLast]).sum + fibB (k' + 4) - 1)
        (.r3 :: encBlocks (A_pre ++ [aLast + fibB (k' + 3) + 1]) (.r1 2 :: .r3
          :: baseT (k' + 1)))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  rcases aLast with _ | aL'
  · omega
  · have h1 := bounce_S_eq_mid k' (A_pre ++ [aL' + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
    rw [revL_append] at h1
    simp only [revL] at h1
    have h2 := (sEL1_01_to_Z_finish_cons ((A_pre ++ [aL' + 1]).sum + fibB (k' + 2) - 1) aL'
      (fibB (k' + 3)) A_pre hA_pre (baseT (k' + 1))).cast_dst (by
        have hp : (A_pre ++ [aL' + 1]).sum + fibB (k' + 2) - 1 + fibB (k' + 3) + 2 =
            (A_pre ++ [aL' + 1]).sum + fibB (k' + 4) - 1 := by omega
        have hl : aL' + fibB (k' + 3) + 2 = aL' + 1 + fibB (k' + 3) + 1 := by omega
        rw [hp, hl])
    exact (h1.trans h2).mono (by omega)

theorem bounce_S_mid (k' : Nat) (A : List Nat) (hA : AllPos A) (x : Nat) (hx1 : 2 ≤ x)
    (hx2 : x ≤ fibB (k' + 2)) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (3 * A.sum + fibB (k' + 2) + x - 3)
        (.r3 :: encBlocks A (repP (x + fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A.sum + (x - 1) - 1) A
  have h1 := eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: baseT (k' + 2))
  have h1' : BR 100 _ (.sARB, (0, 1) :: repQ ((x - 1) + 0) ((2, 0) :: repQ cL (revL msL [])),
      repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) ((x - 1) + (fibB (k' + 2) - x + 1))
        (.r1 2 :: .r3 :: baseT k')))) :=
    h1.cast_dst (by
      have hq : x - 1 = (x - 1) + 0 := by omega
      have hr : fibB (k' + 2) = (x - 1) + (fibB (k' + 2) - x + 1) := by omega
      (conv => lhs; rw [hrev, hq]; dsimp only [baseT]; rw [hr]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (x - 1) 1 (by omega) [] trivial 0
    (fibB (k' + 2) - x + 1)
    ((2, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r3 :: baseT k'))).mono (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repQ] at h2
  have h3 : BR 40 (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      repP (1 + 2 * (x - 1)) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - x)
        (.r1 2 :: .r3 :: baseT k'))))
      (.sARB, (0, 0) :: repQ cL (revL msL []),
      repP (2 * x + 1) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - x) (.r1 2 :: .r3 :: baseT k'))) :=
    (sARB_01_20_step_to_00 (1 + 2 * (x - 1)) (by omega) [] trivial (repQ cL (revL msL []))
      (repCons (.r1 3) (fibB (k' + 2) - x) (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
        simp only [bounceOut, encBlocks]
        have ha : 1 + 2 * (x - 1) + 2 * 1 = 2 * x + 1 := by omega
        rw [ha])
  have h2' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      repP (1 + 2 * (x - 1)) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - x)
        (.r1 2 :: .r3 :: baseT k')))) :=
    h2.cast_dst (by
      have hr : fibB (k' + 2) - x + 1 = (fibB (k' + 2) - x) + 1 := by omega
      (conv => lhs; rw [hr]); try rfl)
  by_cases hlt : x < fibB (k' + 2)
  · have h3' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (2 * x + 1) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - x - 1)
          (.r1 2 :: .r3 :: baseT k')))) :=
      h3.cast_dst (by
        have hr : fibB (k' + 2) - x = (fibB (k' + 2) - x - 1) + 1 := by omega
        (conv => lhs; rw [hr]); try rfl)
    have h4 := (sARB_00_drain_r13 (2 * x + 1) (by omega) [] trivial msL cL
      (repCons (.r1 3) (fibB (k' + 2) - x - 1) (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
        (conv => lhs; simp only [coreOut, encBlocks, hcat]); try rfl)
    have h5 := hub_drain_list (A.sum + (x - 1) - 1) A hA
      (repP (2 * x + 2) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - x - 1) (.r1 2 :: .r3 :: baseT k')))
    have h6 := (finish_hub_climb k' (fibB (k' + 2) - x - 1) (2 * (A.sum + (x - 1) - 1) + A.sum)
      (2 * x + 2) A hA (by omega)).cast_dst (by
        have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 2) - x - 1) + 2 =
            3 * A.sum + fibB (k' + 2) + x - 3 := by omega
        have hc : 2 * x + 2 + (fibB (k' + 2) - x - 1) - fibB k' = x + fibB (k' + 1) + 3 := by omega
        rw [hp, hc])
    exact (h1'.trans (h2'.trans (h3'.trans (h4.trans (h5.trans h6))))).mono (by omega)
  · have hxeq : x = fibB (k' + 2) := by omega
    subst hxeq
    simp only [Nat.sub_self, repCons] at h1' h2' h3
    have h4 := (sARB_r3_r12_wrap (2 * fibB (k' + 2) + 1) ((0, 0) :: repQ cL (revL msL []))
      (.r3 :: baseT k')).cast_dst (by
      have hq : 2 * fibB (k' + 2) + 1 = fibB k' + 1 + fibB (k' + 3) := by omega
      rw [hq])
    have h5 := climbTk_pass k' 0 (fibB (k' + 3)) ((0, 0) :: repQ cL (revL msL []))
    simp only [Nat.zero_add] at h5
    have h6 := (sARB_01_bounce_r13 (fibB (k' + 1) + 1)
      (repQ (fibB (k' + 3)) ((0, 0) :: repQ cL (revL msL []))) (baseTm1 k')).cast_dst (by
        rw [baseT_succ_cons k'])
    have h7 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 3)) ((0, 0) :: repQ cL (revL msL []))
      (.r1 3 :: baseT (k' + 1)))
    have h8 := (sEL1_00_drain_to_hub msL cL (repP (fibB (k' + 3))
      (.r1 3 :: baseT (k' + 1)))).cast_dst (by
      (conv => lhs; rw [hcat]); try rfl)
    have h9 := hub_drain_list (A.sum + (fibB (k' + 2) - 1) - 1) A hA
      (repP (fibB (k' + 3) + 1) (.r1 3 :: baseT (k' + 1)))
    have h10 := (era_hub_entry_16_p (2 * (A.sum + (fibB (k' + 2) - 1) - 1) + A.sum)
      (.r3 :: encBlocks A (repP (fibB (k' + 3) + 1) (.r1 3 :: baseT (k' + 1))))).cast_dst (by
        have hp : 2 * (A.sum + (fibB (k' + 2) - 1) - 1) + A.sum + 1 =
            3 * A.sum + fibB (k' + 2) + fibB (k' + 2) - 3 := by omega
        have hc : fibB (k' + 3) + 1 = fibB (k' + 2) + fibB (k' + 1) + 3 := by omega
        rw [hp, hc])
    exact (h1'.trans (h2'.trans (h3.trans (h4.trans (h5.trans (h6.trans
      (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)

private theorem bounce_S_x1_climb_mid (k' : Nat) (A_pre : List Nat) (hA_pre : AllPos A_pre) (a : Nat)
    (ha : fibB (k' + 2) ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: baseT (k' + 2)))
      (.sEL1, (0, 1) :: repQ (a - fibB (k' + 2)) (revL A_pre ((2, 0)
        :: repQ (A_pre.sum + a - 1) [])),
        .r1 4 :: repP (fibB (k' + 2) - 1) (.r3 :: repP (fibB (k' + 1) + 3)
          (.r1 3 :: baseT (k' + 1)))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  have hr : baseT (k' + 2) = .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
    (.r1 2 :: .r3 :: baseT k') := by
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a (by omega)
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
      (conv => lhs; rw [repQ_pos (by omega)]); try rfl)
  have h2 := (BR.of_reachesIn (x1_entry (repQ (a - 1) (revL A_pre
    ((2, 0) :: repQ (A_pre.sum + a - 1) [])))
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r3 :: baseT k')))).cast_dst (by
      have hq : a - 1 = (fibB (k' + 2) - 1) + (a - fibB (k' + 2)) := by omega
      have hr2 : fibB (k' + 2) - 1 = (fibB (k' + 2) - 1) + 0 := by omega
      (conv => lhs; rw [hq]; rw [hr2]); try rfl)
  have h3 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 1) 1 (by omega) [2] trivial
    (a - fibB (k' + 2)) 0 (revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) []))
    (.r1 2 :: .r3 :: baseT k'))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h3
  have h3' : BR 0 _ (.sARB, (0, 1) :: repQ (a - fibB (k' + 2)) (revL A_pre
    ((2, 0) :: repQ (A_pre.sum + a - 1) [])),
      repP (fibB (k' + 2)) (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k'))) :=
    h3.cast_dst (by
      have h1a : 1 + (fibB (k' + 2) - 1) = fibB (k' + 2) := by omega
      have h2a : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
      rw [h1a, h2a])
  let L0 := (0, 1) :: repQ (a - fibB (k' + 2)) (revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) []))
  have h4 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 2)) L0
    (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k')))
  have h5 := BR.of_reachesIn (base_sARB_r3_clean (repQ (fibB (k' + 2)) L0)
    (repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k')))
  have h6 := (sARB_r3_r12_wrap (fibB (k' + 2) + 1) ((2, 0) :: repQ (fibB (k' + 2)) L0)
    (.r3 :: baseT k')).cast_dst (by
    have hq : fibB (k' + 2) + 1 = fibB k' + 1 + (fibB (k' + 1) + 2) := by omega
    rw [hq])
  have h7 := climbTk_pass k' 0 (fibB (k' + 1) + 2) ((2, 0) :: repQ (fibB (k' + 2)) L0)
  simp only [Nat.zero_add] at h7
  have h8 := (sARB_01_bounce_r13 (fibB (k' + 1) + 1)
    (repQ (fibB (k' + 1) + 2) ((2, 0) :: repQ (fibB (k' + 2)) L0)) (baseTm1 k')).cast_dst (by
      have hq : fibB (k' + 2) = (fibB (k' + 2) - 1) + 1 := by omega
      (conv => lhs; rw [baseT_succ_cons k', hq]); try rfl)
  have h9 := sEL1_r1_4_sweep_revL_step [] trivial (fibB (k' + 2) - 1) (fibB (k' + 1) + 2) L0
    (.r1 3 :: baseT (k' + 1))
  have h10 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 2) - 1) L0
    (.r3 :: repP (fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1))))
  exact (h1.trans (h2.trans (h3'.trans (h4.trans (h5.trans (h6.trans
    (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)

theorem bounce_S_x1_gt (k' : Nat) (A_pre : List Nat) (hA_pre : AllPos A_pre) (a : Nat)
    (ha : fibB (k' + 2) + 1 ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: baseT (k' + 2)))
      (.sARB, [], repP (A_pre.sum + a) (.r3 :: encBlocks A_pre (repP (a - fibB (k' + 2))
        (tailM1 k')))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have h1 := (bounce_S_x1_climb_mid k' A_pre hA_pre a (by omega)).cast_dst (by
    have hq : a - fibB (k' + 2) = (a - fibB (k' + 2) - 1) + 1 := by omega
    (conv => lhs; rw [hq]); try rfl)
  let L1 := repQ (a - fibB (k' + 2) - 1) (revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) []))
  have h2 := (era_subhub_reflect_47_p L1 (fibB (k' + 2) - 1) (.r3
    :: repP (fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1)))).cast_dst (by
      have hp : fibB (k' + 2) - 1 + 2 = fibB (k' + 2) + 1 := by omega
      change _ = (Mode.sARB, (0, 1) :: L1, encBlocks [fibB (k' + 2) + 1]
        (repP ((fibB (k' + 1) + 2) + 1) (.r1 3 :: baseT (k' + 1))))
      simp only [encBlocks, ← hp]; try rfl)
  have h3 := (sARB_01_bounce_chain_r13 [fibB (k' + 2) + 1] (fibB (k' + 1) + 2) L1
    (baseT (k' + 1))).cast_dst (by
    rfl)
  have h4 := (sEL1_r1_4_sweep_chain_to_arb_H A_pre hA_pre (A_pre.sum + a - 1)
    (a - fibB (k' + 2) - 1) (tailM1 k')).cast_dst (by
      have hp : A_pre.sum + a - 1 + 1 = A_pre.sum + a := by omega
      have hc : a - fibB (k' + 2) - 1 + 1 = a - fibB (k' + 2) := by omega
      rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem bounce_S_x1_lt (k' : Nat) (A_pre : List Nat) (hA_pre : AllPos A_pre) (a : Nat)
    (ha1 : 1 ≤ a) (ha2 : a ≤ fibB (k' + 2) - 1) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: baseT (k' + 2)))
      (.sARB, [], repP (3 * A_pre.sum + fibB (k' + 2) + a - 2)
        (.r3 :: encBlocks (A_pre ++ [a + 1]) (repP (fibB (k' + 1) + 3)
          (.r1 3 :: baseT (k' + 1))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A_pre.sum + a - 1) A_pre
  have hr : baseT (k' + 2) = .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
    (.r1 2 :: .r3 :: baseT k') := by
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a ha1
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
      have hq : a = (a - 1) + 1 := by omega
      (conv => lhs; rw [hrev, hq]); try rfl)
  have h2 := (BR.of_reachesIn (x1_entry (repQ (a - 1) ((2, 0) :: repQ cL (revL msL [])))
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r3 :: baseT k')))).cast_dst (by
      have hq : a - 1 = (a - 1) + 0 := by omega
      have hr2 : fibB (k' + 2) - 1 = (a - 1) + (fibB (k' + 2) - a) := by omega
      (conv => lhs; rw [hq]; rw [hr2]); try rfl)
  have h3 := (BR.of_reachesIn (subhub_multi_bounce (a - 1) 1 (by omega) [2] trivial 0
    (fibB (k' + 2) - a)
    ((2, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r3 :: baseT k'))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repQ] at h3
  have h3' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      repP a (.r3 :: encBlocks [a + 1] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - a - 1)
        (.r1 2 :: .r3 :: baseT k')))) :=
    h3.cast_dst (by
      have h1a : 1 + (a - 1) = a := by omega
      have h2a : 2 + (a - 1) = a + 1 := by omega
      have hr2 : fibB (k' + 2) - a = (fibB (k' + 2) - a - 1) + 1 := by omega
      (conv => lhs; rw [h1a, h2a, hr2]); try rfl)
  have h4 := (sARB_01_20_step_to_00 a ha1 [a + 1] ⟨by omega, trivial⟩ (repQ cL (revL msL []))
    (repCons (.r1 3) (fibB (k' + 2) - a - 1) (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
      simp only [bounceOut, addLast, encBlocks]
      have h2a : a + 1 + 1 = a + 2 := by omega
      rw [h2a])
  by_cases hlt : a < fibB (k' + 2) - 1
  · have h4' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (a + 1) (.r3 :: encBlocks [a + 2] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - a - 2)
          (.r1 2 :: .r3 :: baseT k')))) :=
      h4.cast_dst (by
        have hr2 : fibB (k' + 2) - a - 1 = (fibB (k' + 2) - a - 2) + 1 := by omega
        (conv => lhs; rw [hr2]); try rfl)
    have h5 := (sARB_00_drain_r13 (a + 1) (by omega) [a + 2] ⟨by omega, trivial⟩ msL cL
      (repCons (.r1 3) (fibB (k' + 2) - a - 2) (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
        simp only [coreOut, addLast, encBlocks, hcat]
        have h1a : a + 1 - 1 + 1 = a + 1 := by omega
        have h2a : a + 2 + 1 = a + 3 := by omega
        rw [h1a, h2a])
    have h6 := (hub_drain_list (A_pre.sum + a - 1) A_pre hA_pre
      (repP (a + 1) (.r3 :: repP (a + 3) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - a - 2)
        (.r1 2 :: .r3 :: baseT k'))))).cast_dst (by (conv => lhs; rw [encBlocks_snoc]); try rfl)
    have h7 := (finish_hub_climb k' (fibB (k' + 2) - a - 2) (2 * (A_pre.sum + a - 1) + A_pre.sum)
      (a + 3) (A_pre ++ [a + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩) (by omega)).cast_dst (by
        have hp : 2 * (A_pre.sum + a - 1) + A_pre.sum + (fibB (k' + 2) - a - 2) + 2 =
            3 * A_pre.sum + fibB (k' + 2) + a - 2 := by omega
        have hc : a + 3 + (fibB (k' + 2) - a - 2) - fibB k' = fibB (k' + 1) + 3 := by omega
        rw [hp, hc])
    exact (h1.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans h7)))))).mono (by omega)
  · have haeq : a = fibB (k' + 2) - 1 := by omega
    subst haeq
    have h4' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (fibB (k' + 2)) (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k'))) :=
      h4.cast_dst (by
        have h1a : fibB (k' + 2) - 1 + 1 = fibB (k' + 2) := by omega
        have h2a : fibB (k' + 2) - 1 + 2 = fibB (k' + 2) + 1 := by omega
        have h3a : fibB (k' + 2) - (fibB (k' + 2) - 1) - 1 = 0 := by omega
        (conv => lhs; rw [h1a, h2a, h3a]); try rfl)
    let L0 := (0, 0) :: repQ cL (revL msL [])
    have h5 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 2)) L0
      (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k')))
    have h6 := BR.of_reachesIn (base_sARB_r3_clean (repQ (fibB (k' + 2)) L0)
      (repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k')))
    have h7 := (sARB_r3_r12_wrap (fibB (k' + 2) + 1) ((2, 0) :: repQ (fibB (k' + 2)) L0)
      (.r3 :: baseT k')).cast_dst (by
      have hq : fibB (k' + 2) + 1 = fibB k' + 1 + (fibB (k' + 1) + 2) := by omega
      rw [hq])
    have h8 := climbTk_pass k' 0 (fibB (k' + 1) + 2) ((2, 0) :: repQ (fibB (k' + 2)) L0)
    simp only [Nat.zero_add] at h8
    have h9 := (sARB_01_bounce_r13 (fibB (k' + 1) + 1)
      (repQ (fibB (k' + 1) + 2) ((2, 0) :: repQ (fibB (k' + 2)) L0)) (baseTm1 k')).cast_dst (by
        have hq : fibB (k' + 2) = (fibB (k' + 2) - 1) + 1 := by omega
        (conv => lhs; rw [baseT_succ_cons k', hq]); try rfl)
    have h10 := sEL1_r1_4_sweep_revL_step [] trivial (fibB (k' + 2) - 1) (fibB (k' + 1) + 2) L0
      (.r1 3 :: baseT (k' + 1))
    have h11 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 2) - 1) L0
      (.r3 :: repP (fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1))))
    have h12 := (sEL1_00_drain_to_hub msL cL
      (repP (fibB (k' + 2) - 1) (.r3 :: repP (fibB (k' + 1) + 3) (.r1 3
        :: baseT (k' + 1))))).cast_dst (by
        have h1a : fibB (k' + 2) - 1 + 1 = fibB (k' + 2) := by omega
        change _ = (Mode.sEL1, [], .r1 2 :: encDrainTail ((A_pre.sum + (fibB (k' + 2) - 1) - 1)
          :: A_pre)
          (repP (fibB (k' + 2)) (.r3 :: repP (fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1)))))
        (conv => lhs; rw [hcat, repP_one_repP, h1a]); try rfl)
    have h13 := (hub_drain_list (A_pre.sum + (fibB (k' + 2) - 1) - 1) A_pre hA_pre
      (repP (fibB (k' + 2)) (.r3 :: repP (fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1))))).cast_dst
        (by (conv => lhs; rw [encBlocks_snoc]); try rfl)
    have h14 := (era_hub_entry_16_p (2 * (A_pre.sum + (fibB (k' + 2) - 1) - 1) + A_pre.sum)
      (.r3 :: encBlocks (A_pre ++ [fibB (k' + 2)]) (repP (fibB (k' + 1) + 3)
        (.r1 3 :: baseT (k' + 1))))).cast_dst (by
        have hp : 2 * (A_pre.sum + (fibB (k' + 2) - 1) - 1) + A_pre.sum + 1 =
            3 * A_pre.sum + fibB (k' + 2) + (fibB (k' + 2) - 1) - 2 := by omega
        have hl : [fibB (k' + 2)] = [fibB (k' + 2) - 1 + 1] := congrArg (fun n => [n]) (by omega)
        (conv => lhs; rw [hp, hl]); try rfl)
    exact (h1.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans (h7.trans (h8.trans
      (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans h14))))))))))))).mono (by omega)

theorem bounce_Z_gt_cons (k' a0 : Nat) (A_rest : List Nat) (hA : AllPos A_rest) (a : Nat)
    (ha : fibB (k' + 2) + 1 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []), repP 1 (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (a0 + 1) (.r3 :: encBlocks A_rest (repP (a - fibB (k' + 2))
        (.r1 3 :: baseT (k' + 3))))) := by
  have hq : repQ a (revL (a0 :: A_rest) []) =
      repQ (fibB (k' + 2) + 1 + (a - fibB (k' + 2) - 1)) (revL (a0 :: A_rest) []) :=
    congrArg (fun n => repQ n _) (by omega)
  rw [hq]
  have h1 := climbTk_pass (k' + 2) 0 (a - fibB (k' + 2) - 1) (revL A_rest ((2, 0) :: repQ a0 []))
  simp only [Nat.zero_add] at h1
  have h2 := (sARB_01_bounce_r13 (fibB (k' + 3) + 1)
    (repQ (a - fibB (k' + 2) - 1) (revL A_rest ((2, 0) :: repQ a0 []))) (baseTm1 (k' + 2))).cast_dst
      (by
      rw [baseT_succ_cons (k' + 2)])
  have h3 := (sEL1_r1_4_sweep_chain_to_arb_H A_rest hA a0 (a - fibB (k' + 2) - 1)
    (.r1 3 :: baseT (k' + 3))).cast_dst (by
    have hc : a - fibB (k' + 2) - 1 + 1 = a - fibB (k' + 2) := by omega
    rw [hc])
  exact (h1.trans (h2.trans h3)).mono (by omega)

private theorem bounce_M1_climb_mid (k' : Nat) (A : List Nat) (hA : AllPos A) (x : Nat)
    (hx : fibB (k' + 3) + 1 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM1_m1 k'))
      (.sEL1, (0, 1) :: repQ (x - fibB (k' + 3) - 1) (revL A ((2, 0)
        :: repQ (A.sum + (x - 1) - 1) [])),
        .r1 4 :: repP (fibB (k' + 2) + fibB (k' + 3)) (.r3 :: repP 2
          (.r1 3 :: baseT (k' + 2)))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hb1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  let H := A.sum + (x - 1) - 1
  let L_under := revL A ((2, 0) :: repQ H [])
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM1_m1 k')).cast_dst (by
    have hq : repQ (x - 1) L_under = repQ (fibB (k' + 2) + (x - 1 - fibB (k' + 2))) L_under :=
      congrArg (fun n => repQ n L_under) (by omega)
    (conv => lhs; rw [hq]; dsimp only [tailM1_m1]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2)) 1 (by omega) [] trivial
    (x - 1 - fibB (k' + 2)) 0 L_under
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
      (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repCons] at h2
  have h3 := subhub_r12_step1_nil (1 + 2 * fibB (k' + 2))
    ((0, 1) :: repQ (x - 1 - fibB (k' + 2)) L_under)
    (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
  have h3' : BR 40 _ (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: repQ (x - fibB (k' + 2) - 2) L_under,
      .r1 4 :: repP (2 * fibB (k' + 2) + 1) (.r1 2 :: .r3 :: .r1 3
        :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))) :=
    h3.cast_dst (by
      have hq : x - 1 - fibB (k' + 2) = (x - fibB (k' + 2) - 2) + 1 := by omega
      have ha : 1 + 2 * fibB (k' + 2) = 2 * fibB (k' + 2) + 1 := by omega
      (conv => lhs; rw [hq, ha]); try rfl)
  have h4 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 2) - 2) L_under) (2 * fibB (k' + 2) + 1)
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3
      :: baseT (k' + 1)))).cast_dst (by
      rfl)
  have h5 := (subhub_r12_step2_nil (2 * fibB (k' + 2) + 1)
    ((0, 1) :: repQ (x - fibB (k' + 2) - 2) L_under)
    (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
      have hq : x - fibB (k' + 2) - 2 = (x - fibB (k' + 2) - 3) + 1 := by omega
      (conv => lhs; rw [hq]); try rfl)
  have h6 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 2) - 3) L_under) (2 * fibB (k' + 2) + 1)
    (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3
      :: baseT (k' + 1))))).cast_dst (by
      have hq : x - fibB (k' + 2) - 3 = fibB (k' + 1) + (x - fibB (k' + 3) - 1) := by omega
      have hr : fibB (k' + 1) = fibB (k' + 1) + 0 := by omega
      change _ = (Mode.sARB, (0, 1) :: repQ (fibB (k' + 1) + (x - fibB (k' + 3) - 1)) L_under,
        repP (2 * fibB (k' + 2) + 3) (.r3 :: encBlocks [2] (repCons (.r1 3) (fibB (k' + 1) + 0)
          (.r1 2 :: .r3 :: baseT (k' + 1)))))
      conv => lhs; rw [hq]
      simp only [encBlocks, ← hr]; try rfl)
  have h7 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 1)) (2 * fibB (k' + 2) + 3) (by
    omega) [2] trivial
    (x - fibB (k' + 3) - 1) 0 L_under (.r1 2 :: .r3 :: baseT (k' + 1)))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h7
  let L1 := (0, 1) :: repQ (x - fibB (k' + 3) - 1) L_under
  have h7' : BR 0 _ (.sARB, L1, repP (fibB (k' + 2) + fibB (k' + 3) + 1)
      (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))) :=
    h7.cast_dst (by
      have h1a : 2 * fibB (k' + 2) + 3 + fibB (k' + 1) = fibB (k' + 2) + fibB (k' + 3) + 1 := by
        omega
      have h2a : 2 + fibB (k' + 1) = fibB (k' + 1) + 2 := by omega
      rw [h1a, h2a])
  have h8 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 2) + fibB (k' + 3) + 1) L1
    (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))
  have h9 := BR.of_reachesIn (base_sARB_r3_clean (repQ (fibB (k' + 2) + fibB (k' + 3) + 1) L1)
    (repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))
  have h10 := (sARB_r3_r12_wrap (fibB (k' + 1) + 2) ((2, 0) :: repQ
    (fibB (k' + 2) + fibB (k' + 3) + 1) L1)
    (.r3 :: baseT (k' + 1))).cast_dst (by
      have hq : fibB (k' + 1) + 2 = fibB (k' + 1) + 1 + 1 := by omega
      rw [hq])
  have h11 := climbTk_pass (k' + 1) 0 1 ((2, 0) :: repQ (fibB (k' + 2) + fibB (k' + 3) + 1) L1)
  simp only [Nat.zero_add] at h11
  have h12 := (sARB_01_bounce_r13 (fibB (k' + 2) + 1)
    (repQ 1 ((2, 0) :: repQ (fibB (k' + 2) + fibB (k' + 3) + 1) L1)) (baseTm1 (k' + 1))).cast_dst
      (by
      rw [baseT_succ_cons (k' + 1)])
  have h13 := sEL1_r1_4_sweep_revL_step [] trivial (fibB (k' + 2) + fibB (k' + 3)) 1 L1
    (.r1 3 :: baseT (k' + 2))
  have h14 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 2) + fibB (k' + 3)) L1
    (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2))))
  exact (h1.trans (h2.trans (h3'.trans (h4.trans (h5.trans (h6.trans (h7'.trans (h8.trans
    (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans h14))))))))))))).mono (by omega)

theorem bounce_M1_gt (k' : Nat) (A : List Nat) (hA : AllPos A) (x : Nat) (hx : fibB (k' + 3) + 2 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM1_m1 k'))
      (.sARB, [], repP (A.sum + x - 1) (.r3 :: encBlocks A (repP (x - fibB (k' + 3) - 1)
        (tailM2 k')))) := by
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  have h1 := (bounce_M1_climb_mid k' A hA x (by omega)).cast_dst (by
    have hq : x - fibB (k' + 3) - 1 = (x - fibB (k' + 3) - 2) + 1 := by omega
    (conv => lhs; rw [hq]); try rfl)
  let L1 := repQ (x - fibB (k' + 3) - 2) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) []))
  have h2 := (era_subhub_reflect_47_p L1 (fibB (k' + 2) + fibB (k' + 3))
    (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2)))).cast_dst (by
      have hp : fibB (k' + 2) + fibB (k' + 3) + 2 = fibB (k' + 4) := by omega
      change _ = (Mode.sARB, (0, 1) :: L1, encBlocks [fibB (k' + 4)]
        (repP 2 (.r1 3 :: baseT (k' + 2))))
      simp only [encBlocks, ← hp]; try rfl)
  have h3 := (sARB_01_bounce_chain_r13 [fibB (k' + 4)] 1 L1 (baseT (k' + 2))).cast_dst (by rfl)
  have h4 := (sEL1_r1_4_sweep_chain_to_arb_H A hA (A.sum + (x - 1) - 1) (x - fibB (k' + 3) - 2)
    (tailM2 k')).cast_dst (by
    have hp : A.sum + (x - 1) - 1 + 1 = A.sum + x - 1 := by omega
    have hc : x - fibB (k' + 3) - 2 + 1 = x - fibB (k' + 3) - 1 := by omega
    rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem bounce_M1_mid (k' : Nat) (A : List Nat) (hA : AllPos A) (x : Nat)
    (hx1 : 2 ≤ x) (hx2 : x ≤ fibB (k' + 3)) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM1_m1 k'))
      (.sARB, [], repP (3 * A.sum + fibB (k' + 3) + x - 3)
        (.r3 :: encBlocks (A ++ [x + fibB (k' + 2) + 1]) (repP 2 (.r1 3 :: baseT (k' + 2))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hb1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A.sum + (x - 1) - 1) A
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM1_m1 k')).cast_dst (by
    rw [hrev])
  by_cases hlt_bk : x < fibB (k' + 2)
  · have h1' : BR 100 _ (.sARB, (0, 1) :: repQ ((x - 1) + 0) ((2, 0) :: repQ cL (revL msL [])),
        repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) ((x - 1) + (fibB (k' + 2) - x + 1))
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
      h1.cast_dst (by
        have hq : x - 1 = (x - 1) + 0 := by omega
        have hr : fibB (k' + 2) = (x - 1) + (fibB (k' + 2) - x + 1) := by omega
        (conv => lhs; rw [hq]; dsimp only [tailM1_m1]; rw [hr]); try rfl)
    have h2 := (BR.of_reachesIn (subhub_multi_bounce (x - 1) 1 (by
      omega) [] trivial 0 (fibB (k' + 2) - x + 1)
      ((2, 0) :: repQ cL (revL msL []))
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
        (Nat.zero_le _)
    simp only [bounceOut, encBlocks, repQ] at h2
    have h2' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
        repP (2 * x - 1) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - x)
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
      h2.cast_dst (by
        have ha : 1 + 2 * (x - 1) = 2 * x - 1 := by omega
        have hr : fibB (k' + 2) - x + 1 = (fibB (k' + 2) - x) + 1 := by omega
        (conv => lhs; rw [ha, hr]); try rfl)
    have h3 := (sARB_01_20_step_to_00 (2 * x - 1) (by omega) [] trivial (repQ cL (revL msL []))
      (repCons (.r1 3) (fibB (k' + 2) - x) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
        (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
        simp only [bounceOut, encBlocks]
        have ha : 2 * x - 1 + 2 * 1 = 2 * x + 1 := by omega
        have hr : fibB (k' + 2) - x = (fibB (k' + 2) - x - 1) + 1 := by omega
        (conv => lhs; rw [ha, hr]); try rfl)
    have h4 := (sARB_00_drain_r13 (2 * x + 1) (by omega) [] trivial msL cL
      (repCons (.r1 3) (fibB (k' + 2) - x - 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
        (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
        (conv => lhs; simp only [coreOut, encBlocks, hcat]); try rfl)
    have h5 := (hub_drain_list (A.sum + (x - 1) - 1) A hA
      (repP (2 * x + 2) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - x - 1)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst
          (by (conv => lhs; rw [encBlocks_snoc]); try rfl)
    have h6 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 2) + x - 5)
        (.r3 :: encBlocks (A ++ [(x + fibB (k' + 2)) + 1])
          (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
            :: baseT (k' + 1))))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - x - 1)
        (2 * (A.sum + (x - 1) - 1) + A.sum)
        (A ++ [2 * x + 2]) (validMids_append_one (2 * x + 2) hA)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
          (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 2) - x - 1) =
              3 * A.sum + fibB (k' + 2) + x - 5 := by omega
          have hl : 2 * x + 2 + (fibB (k' + 2) - x - 1) = x + fibB (k' + 2) + 1 := by omega
          (conv => lhs; rw [hp, hl]); try rfl)
    have h7 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 2) + x - 5) (x + fibB (k' + 2)) A hA
      (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
    have h8 := (hub_r1_2_step2_r13 (3 * A.sum + fibB (k' + 2) + x - 5 + 1) (x + fibB (k' + 2)) A hA
      (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
        have hcat2 : A ++ [x + fibB (k' + 2) + 1, 2] = (A ++ [x + fibB (k' + 2) + 1]) ++ [2] := by
          simp
        (conv => lhs; rw [hcat2, encBlocks_append]); try rfl)
    have h9 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (3 * A.sum + fibB (k' + 2) + x - 5 + 1
      + 1) 2
      (A ++ [x + fibB (k' + 2) + 1]) (allPos_append hA ⟨by omega, trivial⟩) (by omega)).cast_dst (by
        have hp : 3 * A.sum + fibB (k' + 2) + x - 5 + 1 + 1 + fibB (k' + 1) + 2 =
            3 * A.sum + fibB (k' + 3) + x - 3 := by omega
        have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
        rw [hp, hc])
    exact (h1'.trans (h2'.trans (h3.trans (h4.trans (h5.trans (h6.trans
      (h7.trans (h8.trans h9)))))))).mono (by omega)
  · by_cases heq_bk : x = fibB (k' + 2)
    · subst heq_bk
      have h1' : BR 100 _ (.sARB, (0, 1) :: repQ ((fibB (k' + 2) - 1) + 0)
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) ((fibB (k' + 2) - 1) + 1)
            (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
        h1.cast_dst (by
          have hq : fibB (k' + 2) - 1 = (fibB (k' + 2) - 1) + 0 := by omega
          have hr : fibB (k' + 2) = (fibB (k' + 2) - 1) + 1 := by omega
          (conv => lhs; rw [hq]; dsimp only [tailM1_m1]; rw [hr]); try rfl)
      have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 1) 1 (by
        omega) [] trivial 0 1
        ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
          (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repQ, repCons] at h2
      have h3 := (sARB_01_20_step_to_00 (1 + 2 * (fibB (k' + 2) - 1)) (by
        omega) [] trivial (repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
          :: baseT (k' + 1)))).cast_dst (by
          simp only [bounceOut, encBlocks]
          have ha : 1 + 2 * (fibB (k' + 2) - 1) + 2 * 1 = 2 * fibB (k' + 2) + 1 := by omega
          rw [ha])
      have h4 := subhub_r12_step1_nil (2 * fibB (k' + 2) + 1) ((0, 0) :: repQ cL (revL msL []))
        (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
      have h5 := (sEL1_00_drain_to_hub msL cL
        (repP (2 * fibB (k' + 2) + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
          (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
          (conv => lhs; rw [hcat]); try rfl)
      have h6 := hub_drain_list (A.sum + (fibB (k' + 2) - 1) - 1) A hA
        (repP (2 * fibB (k' + 2) + 2) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
          (.r1 2 :: .r3 :: baseT (k' + 1))))
      have h7 := (hub_r1_2_step2_r13 (2 * (A.sum + (fibB (k' + 2) - 1) - 1) + A.sum)
        (2 * fibB (k' + 2)) A hA
        (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
          have hcat2 : A ++ [2 * fibB (k' + 2) + 1, 2] = (A ++ [2 * fibB (k' + 2) + 1]) ++ [2] := by
            simp
          (conv => lhs; rw [hcat2, encBlocks_append]); try rfl)
      have h8 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (2 * (A.sum + (fibB (k' + 2) - 1) - 1)
        + A.sum + 1) 2
        (A ++ [2 * fibB (k' + 2) + 1]) (allPos_append hA ⟨by omega, trivial⟩) (by
          omega)).cast_dst (by
          have hp : 2 * (A.sum + (fibB (k' + 2) - 1) - 1) + A.sum + 1 + fibB (k' + 1) + 2 =
              3 * A.sum + fibB (k' + 3) + fibB (k' + 2) - 3 := by omega
          have hl : 2 * fibB (k' + 2) + 1 = fibB (k' + 2) + fibB (k' + 2) + 1 := by omega
          have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
          rw [hp, hl, hc])
      exact (h1'.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).mono
        (by omega)
    · 
      have h1' : BR 100 _ (.sARB, (0, 1) :: repQ (fibB (k' + 2) + (x - 1 - fibB (k' + 2)))
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) (fibB (k' + 2) + 0)
            (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
              (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
        h1.cast_dst (by
          have hq : x - 1 = fibB (k' + 2) + (x - 1 - fibB (k' + 2)) := by omega
          have hr : fibB (k' + 2) = fibB (k' + 2) + 0 := by omega
          (conv => lhs; rw [hq]; dsimp only [tailM1_m1]; rw [hr]); try rfl)
      have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2)) 1 (by omega) [] trivial
        (x - 1 - fibB (k' + 2)) 0 ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
          :: baseT (k' + 1))))).mono (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repCons] at h2
      by_cases heq_bk1 : x = fibB (k' + 2) + 1
      · subst heq_bk1
        simp only [Nat.add_sub_cancel, Nat.sub_self, repQ] at h1' h2
        have h3 := (subhub_r12_step1_nil (1 + 2 * fibB (k' + 2)) ((0, 1) :: (2, 0)
          :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
            have ha : 1 + 2 * fibB (k' + 2) = 2 * fibB (k' + 2) + 1 := by omega
            (conv => lhs; rw [ha]); try rfl)
        have h4 := sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (2 * fibB (k' + 2) + 1)
          (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
            (.r1 2 :: .r3 :: baseT (k' + 1)))
        have h5 := subhub_r12_step2_nil (2 * fibB (k' + 2) + 1) ((0, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))
        have h6 := (sEL1_00_drain_to_hub msL cL
          (repP (2 * fibB (k' + 2) + 1) (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1))
            (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
            (conv => lhs; rw [hcat]); try rfl)
        have h7 := (hub_drain_list (A.sum + fibB (k' + 2) - 1) A hA
          (repP (2 * fibB (k' + 2) + 2) (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1))
            (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
              (conv => lhs; rw [encBlocks_snoc]); try rfl)
        have h8 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (2 * (A.sum + fibB (k' + 2) - 1)
          + A.sum) 2
          (A ++ [2 * fibB (k' + 2) + 2]) (allPos_append hA ⟨by omega, trivial⟩) (by
            omega)).cast_dst (by
            have hp : 2 * (A.sum + fibB (k' + 2) - 1) + A.sum + fibB (k' + 1) + 2 =
                3 * A.sum + fibB (k' + 3) + (fibB (k' + 2) + 1) - 3 := by omega
            have hl : 2 * fibB (k' + 2) + 2 = (fibB (k' + 2) + 1) + fibB (k' + 2) + 1 := by omega
            have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
            rw [hp, hl, hc])
        exact (h1'.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).mono
          (by omega)
      · 
        have h3 := (subhub_r12_step1_nil (1 + 2 * fibB (k' + 2))
          ((0, 1) :: repQ (x - 1 - fibB (k' + 2)) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
            have hq : x - 1 - fibB (k' + 2) = (x - fibB (k' + 2) - 2) + 1 := by omega
            have ha : 1 + 2 * fibB (k' + 2) = 2 * fibB (k' + 2) + 1 := by omega
            (conv => lhs; rw [hq, ha]); try rfl)
        have h4 := era_subhub_reflect_47_p (repQ (x - fibB (k' + 2) - 2)
          ((2, 0) :: repQ cL (revL msL []))) (2 * fibB (k' + 2) + 1)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
              (.r1 2 :: .r3 :: baseT (k' + 1)))
        have h5 := subhub_r12_step2_nil (2 * fibB (k' + 2) + 1)
          ((0, 1) :: repQ (x - fibB (k' + 2) - 2) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))
        by_cases heq_bk2 : x = fibB (k' + 2) + 2
        · subst heq_bk2
          simp only [Nat.add_sub_cancel_left, Nat.sub_self, repQ] at h3 h4 h5
          have h6 := sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (2 * fibB (k' + 2) + 1)
            (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1))
              (.r1 2 :: .r3 :: baseT (k' + 1))))
          have h6' : BR 47 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
              repP (2 * fibB (k' + 2) + 3) (.r3 :: encBlocks [2] (.r1 3
                :: repCons (.r1 3) (fibB (k' + 1) - 1) (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
            h6.cast_dst (by
              change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (2 * fibB (k' + 2) + 3) (.r3 :: repP 2 (.r3 :: .r1 3
                  :: repCons (.r1 3) (fibB (k' + 1) - 1) (.r1 2 :: .r3 :: baseT (k' + 1)))))
              (conv => lhs; rw [repCons_pos (.r1 3) (by
                have := fibB_pos (k' + 1) (by omega); omega)]); try rfl)
          have h7 := (sARB_00_drain_r13 (2 * fibB (k' + 2) + 3) (by
            omega) [2] ⟨by omega, trivial⟩ msL cL
            (repCons (.r1 3) (fibB (k' + 1) - 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
              (conv => lhs; simp only [coreOut, addLast, encBlocks, hcat]); try rfl)
          have h8 := (hub_drain_list (A.sum + (fibB (k' + 2) + 2 - 1) - 1) A hA
            (repP (2 * fibB (k' + 2) + 3) (.r3 :: repP 3 (.r3 :: repCons (.r1 3) (fibB (k' + 1) - 1)
              (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
                (conv => lhs; rw [encBlocks_snoc]); try rfl)
          have h9 := (finish_hub_climb (k' + 1) (fibB (k' + 1) - 1)
            (2 * (A.sum + (fibB (k' + 2) + 2 - 1) - 1) + A.sum) 3
            (A ++ [2 * fibB (k' + 2) + 3]) (allPos_append hA ⟨by omega, trivial⟩) (by
              omega)).cast_dst (by
              have hp : 2 * (A.sum + (fibB (k' + 2) + 2 - 1) - 1) + A.sum + (fibB (k' + 1) - 1) + 2
                =
                  3 * A.sum + fibB (k' + 3) + (fibB (k' + 2) + 2) - 3 := by omega
              have hl : 2 * fibB (k' + 2) + 3 = (fibB (k' + 2) + 2) + fibB (k' + 2) + 1 := by omega
              have hc : 3 + (fibB (k' + 1) - 1) - fibB (k' + 1) = 2 := by omega
              rw [hp, hl, hc])
          exact (h1'.trans (h2.trans (h3.trans (h4.trans (h5.trans
            (h6'.trans (h7.trans (h8.trans h9)))))))).mono (by omega)
        · 
          have h5' : BR 40 _ (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: repQ (x - fibB (k' + 2) - 3)
            ((2, 0) :: repQ cL (revL msL [])),
              .r1 4 :: repP (2 * fibB (k' + 2) + 1) (.r3 :: repP 2
                (.r3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
            h5.cast_dst (by
              have hq : x - fibB (k' + 2) - 2 = (x - fibB (k' + 2) - 3) + 1 := by omega
              (conv => lhs; rw [hq]); try rfl)
          have h6 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 2) - 3)
            ((2, 0) :: repQ cL (revL msL []))) (2 * fibB (k' + 2) + 1)
              (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1))
                (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
              have hq : x - fibB (k' + 2) - 3 = (x - fibB (k' + 2) - 3) + 0 := by omega
              have hr : fibB (k' + 1) = (x - fibB (k' + 2) - 3) + (fibB (k' + 3) - x + 1) := by
                omega
              change _ = (Mode.sARB, (0, 1) :: repQ ((x - fibB (k' + 2) - 3) + 0)
                ((2, 0) :: repQ cL (revL msL [])),
                repP (2 * fibB (k' + 2) + 3) (.r3 :: encBlocks [2]
                  (repCons (.r1 3) ((x - fibB (k' + 2) - 3) + (fibB (k' + 3) - x + 1))
                    (.r1 2 :: .r3 :: baseT (k' + 1)))))
              simp only [encBlocks, ← hq, ← hr]; try rfl)
          have h7 := (BR.of_reachesIn (subhub_multi_bounce (x - fibB (k' + 2) - 3)
            (2 * fibB (k' + 2) + 3) (by omega)
            [2] trivial 0 (fibB (k' + 3) - x + 1) ((2, 0) :: repQ cL (revL msL []))
            (.r1 2 :: .r3 :: baseT (k' + 1)))).mono (Nat.zero_le _)
          simp only [bounceOut, addLast, encBlocks, repQ] at h7
          have h7' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
              repP (fibB (k' + 2) + x) (.r3 :: encBlocks [x - fibB (k' + 2) - 1]
                (.r1 3 :: repCons (.r1 3) (fibB (k' + 3) - x) (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
            h7.cast_dst (by
              have h1a : 2 * fibB (k' + 2) + 3 + (x - fibB (k' + 2) - 3) = fibB (k' + 2) + x := by
                omega
              have h2a : 2 + (x - fibB (k' + 2) - 3) = x - fibB (k' + 2) - 1 := by omega
              have hr : fibB (k' + 3) - x + 1 = (fibB (k' + 3) - x) + 1 := by omega
              (conv => lhs; rw [h1a, h2a, hr]); try rfl)
          have h8 := (sARB_01_20_step_to_00 (fibB (k' + 2) + x) (by omega) [x - fibB (k' + 2) - 1]
            ⟨by omega, trivial⟩ (repQ cL (revL msL []))
            (repCons (.r1 3) (fibB (k' + 3) - x) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
              simp only [bounceOut, addLast, encBlocks]
              have h2a : x - fibB (k' + 2) - 1 + 1 = x - fibB (k' + 2) := by omega
              rw [h2a])
          by_cases hlt_bk1 : x < fibB (k' + 3)
          · have h8' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (fibB (k' + 2) + x + 1) (.r3 :: encBlocks [x - fibB (k' + 2)]
                  (.r1 3 :: repCons (.r1 3) (fibB (k' + 3) - x - 1)
                    (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
              h8.cast_dst (by
                have hr : fibB (k' + 3) - x = (fibB (k' + 3) - x - 1) + 1 := by omega
                (conv => lhs; rw [hr]); try rfl)
            have h9 := (sARB_00_drain_r13 (fibB (k' + 2) + x + 1) (by omega) [x - fibB (k' + 2)]
              ⟨by omega, trivial⟩ msL cL
              (repCons (.r1 3) (fibB (k' + 3) - x - 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst
                (by
                simp only [coreOut, addLast, encBlocks, hcat]
                have h1a : fibB (k' + 2) + x + 1 - 1 + 1 = x + fibB (k' + 2) + 1 := by omega
                rw [h1a])
            have h10 := (hub_drain_list (A.sum + (x - 1) - 1) A hA
              (repP (x + fibB (k' + 2) + 1) (.r3 :: repP (x - fibB (k' + 2) + 1)
                (.r3 :: repCons (.r1 3) (fibB (k' + 3) - x - 1) (.r1 2 :: .r3
                  :: baseT (k' + 1)))))).cast_dst (by (conv => lhs; rw [encBlocks_snoc]); try rfl)
            have h11 := (finish_hub_climb (k' + 1) (fibB (k' + 3) - x - 1)
              (2 * (A.sum + (x - 1) - 1) + A.sum) (x - fibB (k' + 2) + 1)
              (A ++ [x + fibB (k' + 2) + 1]) (allPos_append hA ⟨by omega, trivial⟩) (by
                omega)).cast_dst (by
                have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 3) - x - 1) + 2 =
                    3 * A.sum + fibB (k' + 3) + x - 3 := by omega
                have hc : x - fibB (k' + 2) + 1 + (fibB (k' + 3) - x - 1) - fibB (k' + 1) = 2 := by
                  omega
                rw [hp, hc])
            exact (h1'.trans (h2.trans (h3.trans (h4.trans (h5'.trans
              (h6.trans (h7'.trans (h8'.trans
              (h9.trans (h10.trans h11)))))))))).mono (by omega)
          · have hxeq : x = fibB (k' + 3) := by omega
            subst hxeq
            have h8' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (fibB (k' + 2) + fibB (k' + 3) + 1)
                  (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))) :=
              h8.cast_dst (by
                have h2a : fibB (k' + 3) - fibB (k' + 2) = fibB (k' + 1) + 2 := by omega
                (conv => lhs; rw [Nat.sub_self, h2a]); try rfl)
            let L0 := (0, 0) :: repQ cL (revL msL [])
            have h9 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 2) + fibB (k' + 3) + 1) L0
              (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))
            have h10 := BR.of_reachesIn (base_sARB_r3_clean (repQ
              (fibB (k' + 2) + fibB (k' + 3) + 1) L0)
              (repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))
            have h11 := (sARB_r3_r12_wrap (fibB (k' + 1) + 2) ((2, 0)
              :: repQ (fibB (k' + 2) + fibB (k' + 3) + 1) L0)
              (.r3 :: baseT (k' + 1))).cast_dst (by
                have hq : fibB (k' + 1) + 2 = fibB (k' + 1) + 1 + 1 := by omega
                rw [hq])
            have h12 := climbTk_pass (k' + 1) 0 1 ((2, 0) :: repQ
              (fibB (k' + 2) + fibB (k' + 3) + 1) L0)
            simp only [Nat.zero_add] at h12
            have h13 := (sARB_01_bounce_r13 (fibB (k' + 2) + 1)
              (repQ 1 ((2, 0) :: repQ (fibB (k' + 2) + fibB (k' + 3) + 1) L0))
                (baseTm1 (k' + 1))).cast_dst (by
                rw [baseT_succ_cons (k' + 1)])
            have h14 := sEL1_r1_4_sweep_revL_step [] trivial (fibB (k' + 2) + fibB (k' + 3)) 1 L0
              (.r1 3 :: baseT (k' + 2))
            have h15 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 2) + fibB (k' + 3)) L0
              (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2))))
            have h16 := (sEL1_00_drain_to_hub msL cL
              (repP (fibB (k' + 2) + fibB (k' + 3)) (.r3 :: repP 2
                (.r1 3 :: baseT (k' + 2))))).cast_dst (by
                (conv => lhs; rw [hcat]); try rfl)
            have h17 := (hub_drain_list (A.sum + (fibB (k' + 3) - 1) - 1) A hA
              (repP (fibB (k' + 2) + fibB (k' + 3) + 1) (.r3 :: repP 2
                (.r1 3 :: baseT (k' + 2))))).cast_dst (by
                  (conv => lhs; rw [encBlocks_snoc]); try rfl)
            have h18 := (era_hub_entry_16_p (2 * (A.sum + (fibB (k' + 3) - 1) - 1) + A.sum)
              (.r3 :: encBlocks (A ++ [fibB (k' + 2) + fibB (k' + 3) + 1])
                (repP 2 (.r1 3 :: baseT (k' + 2))))).cast_dst (by
                have hp : 2 * (A.sum + (fibB (k' + 3) - 1) - 1) + A.sum + 1 =
                    3 * A.sum + fibB (k' + 3) + fibB (k' + 3) - 3 := by omega
                have hl : fibB (k' + 2) + fibB (k' + 3) + 1 = fibB (k' + 3) + fibB (k' + 2)
                  + 1 := by omega
                rw [hp, hl])
            exact (h1'.trans (h2.trans (h3.trans (h4.trans (h5'.trans
              (h6.trans (h7'.trans (h8'.trans
              (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans
                (h17.trans h18))))))))))))))))).mono (by omega)

end Bell295
