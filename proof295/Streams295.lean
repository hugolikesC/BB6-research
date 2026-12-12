/-
Copyright (c) 2026 Google LLC. All rights reserved.
Licensed under Apache 2.0. See LICENSE and NOTICE.
Modified for a direct Std-only proof of the literal machine, retaining
only the lemmas needed for the selected branches. The raw base reductions
are checked from scratch against our direct table.
-/
import Hub295
import reader.Queue295

namespace Bell295
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

theorem raw_sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons h t ih => simp [ih,Nat.add_assoc]

theorem fibB_ge_three : ∀ k, 2 ≤ k → 3 ≤ fibB k
  | 2, _ => by decide
  | 3, _ => by decide
  | k + 4, _ => by
      have h1 := fibB_ge_three (k + 3) (by omega)
      have h2 := fibB_ge_three (k + 2) (by omega)
      simp only [fibB]
      omega

theorem fibB_succ_gt : ∀ k, fibB k < fibB (k + 1)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      have ih := fibB_succ_gt (k + 1)
      simp only [fibB]
      omega

theorem fibB_pos : ∀ k, 1 ≤ k → 1 ≤ fibB k
  | 1, _ => by decide
  | k + 2, _ => by
      have h := fibB_ge_three (k + 2) (by omega)
      omega

def baseT : Nat → BaseR
  | 0 => [.r1 2, .r2]
  | 1 => [.r1 3, .r1 2, .r3, .r2]
  | k + 2 => repCons (.r1 3) (fibB (k + 2)) (.r1 2 :: .r3 :: baseT k)

def baseTm1 : Nat → BaseR
  | 0 => [.r2]
  | k + 1 => baseT k

theorem baseT_succ_cons (k : Nat) :
    repCons (.r1 3) (fibB (k + 1) + 1) (.r1 2 :: .r3 :: baseTm1 k) = .r1 3 :: baseT (k + 1) := by
  rcases k with _ | k'
  · rfl
  · simp only [baseTm1, baseT, repCons]

def revL : List Nat → BaseL → BaseL
  | [], L => L
  | a :: as, L => revL as ((2, 0) :: repQ a L)

def encStream : List Nat → BaseR → BaseR
  | [], R => R
  | a :: as, R => repCons (.r1 3) a (.r1 2 :: encStream as R)

def encDrainTail : List Nat → BaseR → BaseR
  | [], R => R
  | a :: as, R => .r3 :: repCons (.r1 3) a (encDrainTail as R)

def encDrainHead : List Nat → Nat → BaseR → BaseR
  | [], c, R => repCons (.r1 3) c R
  | b :: rest, c, R => repCons (.r1 3) b (.r3 :: encDrainHead rest c R)

theorem encDrainHead_to_tail : ∀ (xs : List Nat) (c : Nat) (R : BaseR),
    .r3 :: encDrainHead xs c R = encDrainTail (xs ++ [c]) R
  | [], _, _ => rfl
  | b :: rest, c, R => by
      simp only [List.cons_append, encDrainHead, encDrainTail]
      rw [encDrainHead_to_tail rest c R]

def AllPos : List Nat → Prop
  | [] => True
  | a :: as => 1 ≤ a ∧ AllPos as

theorem allPos_append : ∀ {A B : List Nat}, AllPos A → AllPos B → AllPos (A ++ B)
  | [], _, _, hB => hB
  | _ :: _, _, ⟨ha, hA⟩, hB => ⟨ha, allPos_append hA hB⟩

theorem allPos_to_validMids : ∀ {ms : List Nat}, AllPos ms → ValidMids ms
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _m2 :: _rest, ⟨hm, hrest⟩ => ⟨hm, allPos_to_validMids hrest⟩

theorem validMids_append_one : ∀ {ms : List Nat} (x : Nat), AllPos ms → ValidMids (ms ++ [x])
  | [], _, _ => trivial
  | [_], _, ⟨hm, _⟩ => ⟨hm, trivial⟩
  | _ :: _m2 :: _rest, x, ⟨hm, hrest⟩ => ⟨hm, validMids_append_one x hrest⟩

theorem encBlocks_append : ∀ (A B : List Nat) (R : BaseR),
    encBlocks (A ++ B) R = encBlocks A (encBlocks B R)
  | [], _, _ => rfl
  | _ :: as, B, R => by simp only [List.cons_append, encBlocks, encBlocks_append as B R]

theorem revL_append : ∀ (A B : List Nat) (L : BaseL),
    revL (A ++ B) L = revL B (revL A L)
  | [], _, _ => rfl
  | _ :: as, B, L => by simp only [List.cons_append, revL, revL_append as B _]

theorem encStream_append : ∀ (A B : List Nat) (R : BaseR),
    encStream (A ++ B) R = encStream A (encStream B R)
  | [], _, _ => rfl
  | _ :: as, B, R => by simp only [List.cons_append, encStream, encStream_append as B R]

theorem addLast_append_single (k : Nat) : ∀ (ms : List Nat) (x : Nat),
    addLast k (ms ++ [x]) = ms ++ [x + k]
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: m2 :: rest, x => by
      simp only [List.cons_append, addLast]
      have ih := addLast_append_single k (m2 :: rest) x
      simp only [List.cons_append] at ih
      rw [ih]

theorem bounceOut_append_single (d p : Nat) (ms : List Nat) (x : Nat) :
    bounceOut d p (ms ++ [x]) = (p + d, ms ++ [x + d]) := by
  cases ms with
  | nil => rfl
  | cons m ms' =>
      simp only [List.cons_append, bounceOut]
      have h := addLast_append_single d (m :: ms') x
      simp only [List.cons_append] at h
      rw [h]

theorem match_cons_append_single (As : List Nat) (v c : Nat) (ms : List Nat) :
    (match As ++ [v] with
      | [] => ms | _ :: _ => ms ++ c :: (As ++ [v]).dropLast) = ms ++ c :: As := by
  cases As with
  | nil => simp
  | cons a as =>
      simp only [List.cons_append]
      rw [← List.cons_append, List.dropLast_concat]

theorem BR.cast_dst {c : Nat} {a b b' : BaseState} (h : BR c a b) (heq : b = b') : BR c a b' :=
  heq ▸ h

theorem list_eq_nil_or_snoc : ∀ (xs : List Nat), xs = [] ∨ ∃ ys y, xs = ys ++ [y]
  | [] => Or.inl rfl
  | x :: xs => by
      rcases list_eq_nil_or_snoc xs with rfl | ⟨ys, y, rfl⟩
      · exact Or.inr ⟨[], x, rfl⟩
      · exact Or.inr ⟨x :: ys, y, rfl⟩

theorem repP_cons_end (m : Nat) (R : BaseR) :
    repP m (.r2 :: .r1 0 :: R) = repP (m + 1) R := by
  rw [repP_add]; rfl

theorem sARB_sweep_encBlocks : ∀ (ms : List Nat) (L : BaseL) (R : BaseR),
    BR 0 (.sARB, L, encBlocks ms R) (.sARB, revL ms L, R)
  | [], _, _ => BR.refl _
  | m :: ms, L, R => by
      have h1 := BR.of_reachesIn (sARB_sweep_P m L (.r3 :: encBlocks ms R))
      have h2 := BR.of_reachesIn (base_sARB_r3_clean (repQ m L) (encBlocks ms R))
      have h3 := sARB_sweep_encBlocks ms ((2, 0) :: repQ m L) R
      exact (h1.trans (h2.trans h3)).mono (by omega)

theorem sARB_01_bounce_r13 (c : Nat) (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, (0, 1) :: L, repP (c + 1) (.r1 3 :: R))
      (.sEL1, L, .r1 4 :: repCons (.r1 3) c (.r1 2 :: .r3 :: R)) := by
  have h1 := BR.of_reachesIn (sARB_sweep_P (c + 1) ((0, 1) :: L) (.r1 3 :: R))
  have h2 := BR.of_reachesIn (sARB_01_r13_entry (repQ c ((0, 1) :: L)) R)
  have h3 := BR.of_reachesIn (sEL1_10_sweep_Q c ((0, 1) :: L) (.r1 2 :: .r3 :: R))
  have h4 := BR.of_reachesIn (sARB_01_r13_exit L (repCons (.r1 3) c (.r1 2 :: .r3 :: R)))
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem unwind_01 (m d c : Nat) (L : BaseL) (R : BaseR) :
    BR 80 (.sARB, (0, 1) :: repQ m ((0, 1) :: repQ (d + 1) L), repP (c + 1) (.r1 3 :: R))
      (.sARB, (0, 1) :: repQ d L, repP (m + 2) (repCons (.r1 3) c (.r1 2 :: .r3 :: R))) := by
  have h1 := sARB_01_bounce_r13 c (repQ m ((0, 1) :: repQ (d + 1) L)) R
  have h2 := BR.of_reachesIn (sEL1_r1_4_sweep_Q m ((0, 1) :: repQ (d + 1) L)
    (repCons (.r1 3) c (.r1 2 :: .r3 :: R)))
  have h3 := BR.of_reachesIn (era_subhub_reflect_47 (repQ d L)
    (repP m (repCons (.r1 3) c (.r1 2 :: .r3 :: R))))
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem sEL1_r1_4_sweep_revL_step :
    ∀ (ms : List Nat), AllPos ms → ∀ (a c : Nat) (L : BaseL) (R : BaseR),
      BR 30 (.sEL1, repQ c (revL ms ((2, 0) :: repQ (a + 1) L)), .r1 4 :: R)
        (.sEL1, repQ a L, .r1 4 :: .r3 :: encBlocks ms (repP (c + 1) R))
  | [], _, a, c, L, R => by
      have h1 := BR.of_reachesIn (sEL1_r1_4_sweep_Q c ((2, 0) :: repQ (a + 1) L) R)
      have h2 := BR.of_reachesIn (sEL1_r1_4_20_Q (repQ a L) (repP c R))
      exact (h1.trans h2).mono (by omega)
  | m :: ms, ⟨hm, hms⟩, a, c, L, R => by
      rcases m with _ | m'
      · omega
      · have ih := sEL1_r1_4_sweep_revL_step ms hms m' c ((2, 0) :: repQ (a + 1) L) R
        have h1 := BR.of_reachesIn (sEL1_r1_4_sweep_Q m' ((2, 0) :: repQ (a + 1) L)
          (.r3 :: encBlocks ms (repP (c + 1) R)))
        have h2 := BR.of_reachesIn (sEL1_r1_4_20_Q (repQ a L)
          (repP m' (.r3 :: encBlocks ms (repP (c + 1) R))))
        exact (ih.trans (h1.trans h2)).mono (by omega)

theorem sEL1_r1_4_sweep_chain_H (ms : List Nat) (hms : AllPos ms) (H c : Nat) (R : BaseR) :
    BR 30 (.sEL1, repQ c (revL ms ((2, 0) :: repQ H [])), .r1 4 :: R)
      (.sEL1, [], .r1 2 :: repP H (.r3 :: encBlocks ms (repP (c + 1) R))) := by
  rcases H with _ | h
  · rcases ms with _ | ⟨m, ms'⟩
    · have h1 := BR.of_reachesIn (sEL1_r1_4_sweep_Q c [(2, 0)] R)
      have h2 := BR.of_reachesIn (sEL1_20_nil_r1_4 (repP c R))
      exact (h1.trans h2).mono (by omega)
    · rcases hms with ⟨hm, hms'⟩
      rcases m with _ | m'
      · omega
      · have h1 := sEL1_r1_4_sweep_revL_step ms' hms' m' c [(2, 0)] R
        have h2 := BR.of_reachesIn (sEL1_r1_4_sweep_Q m' [(2, 0)]
          (.r3 :: encBlocks ms' (repP (c + 1) R)))
        have h3 := BR.of_reachesIn (sEL1_20_nil_r1_4
          (repP m' (.r3 :: encBlocks ms' (repP (c + 1) R))))
        exact (h1.trans (h2.trans h3)).mono (by omega)
  · have h1 := sEL1_r1_4_sweep_revL_step ms hms h c [] R
    have h2 := BR.of_reachesIn (sEL1_r1_4_sweep_Q h [] (.r3 :: encBlocks ms (repP (c + 1) R)))
    have h3 := BR.of_reachesIn (era_hub_exit_35 (repP h (.r3 :: encBlocks ms (repP (c + 1) R))))
    exact (h1.trans (h2.trans h3)).mono (by omega)

theorem sEL1_r1_4_sweep_chain_to_arb_H (ms : List Nat) (hms : AllPos ms) (H c : Nat) (R : BaseR) :
    BR 40 (.sEL1, repQ c (revL ms ((2, 0) :: repQ H [])), .r1 4 :: R)
      (.sARB, [], repP (H + 1) (.r3 :: encBlocks ms (repP (c + 1) R))) := by
  have h1 := sEL1_r1_4_sweep_chain_H ms hms H c R
  have h2 := BR.of_reachesIn (era_hub_entry_16 (repP H (.r3 :: encBlocks ms (repP (c + 1) R))))
  exact (h1.trans h2).mono (by omega)

theorem sARB_r3_r12_wrap (c : Nat) (L : BaseL) (R : BaseR) :
    BR 20 (.sARB, L, repP c (.r3 :: .r1 2 :: R))
      (.sARB, (0, 1) :: repQ c L, repP 1 R) := by
  have h1 := BR.of_reachesIn (sARB_sweep_P c L (.r3 :: .r1 2 :: R))
  have h2 := BR.of_reachesIn (sARB_r3_r12_wrap_core (repQ c L) R)
  exact (h1.trans h2).mono (by omega)

theorem climbTk_pass : ∀ (k a d : Nat) (L : BaseL),
    BR 50 (.sARB, (0, 1) :: repQ (fibB k + 1 + d) L, repP (a + 1) (.r3 :: baseT k))
      (.sARB, (0, 1) :: repQ d L, repP (a + fibB (k + 1) + 2) (.r1 3 :: baseTm1 k))
  | 0, a, d, L => by
      simp only [fibB, baseT, baseTm1, Nat.zero_add]
      have hq : 1 + d = d + 1 := by omega
      rw [hq]
      have h1 := sARB_r3_r12_wrap (a + 1) ((0, 1) :: repQ (d + 1) L) [.r2]
      have h2 := BR.of_reachesIn (sARB_sweep_P 1 ((0, 1) :: repQ (a + 1) ((0, 1) :: repQ (d + 1) L))
        [.r2])
      have h3 := BR.of_reachesIn (sARB_r2_nil_entry ((0, 1) :: repQ (a + 1)
        ((0, 1) :: repQ (d + 1) L)))
      have h4 := BR.of_reachesIn (sARB_01_r13_exit (repQ (a + 1) ((0, 1) :: repQ (d + 1) L)) [.r1 3,
        .r2])
      have h5 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (a + 1) ((0, 1) :: repQ (d + 1) L) [.r1 3, .r2])
      have h6 := BR.of_reachesIn (era_subhub_reflect_47 (repQ d L) (repP (a + 1) [.r1 3, .r2]))
      exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))).mono (by omega)
  | 1, a, d, L => by
      simp only [fibB, baseT, baseTm1]
      have hsub := (BR.of_reachesIn (subhub_multi_bounce 1 (a + 1) (by omega) [] trivial (d + 1) 0 L
        [.r1 2, .r3, .r2])).mono (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repCons, Nat.mul_one] at hsub
      have hq_eq : 1 + (d + 1) = 1 + 1 + d := by omega
      rw [hq_eq] at hsub
      have hwrap := sARB_r3_r12_wrap (a + 1 + 2) ((0, 1) :: repQ (d + 1) L) [.r3, .r2]
      have hb := BR.of_reachesIn (sARB_01_r3_r2_bounce (repQ (a + 1 + 2)
        ((0, 1) :: repQ (d + 1) L)))
      have hs := BR.of_reachesIn (sEL1_r1_4_sweep_Q (a + 1 + 2) ((0, 1) :: repQ (d + 1) L)
        [.r1 3, .r1 2, .r2])
      have href := BR.of_reachesIn (era_subhub_reflect_47 (repQ d L)
        (repP (a + 1 + 2) [.r1 3, .r1 2, .r2]))
      have hP : a + 1 + 2 + 2 = a + (1 + 0 + 2) + 2 := by omega
      change BR 47 _ (.sARB, (0, 1) :: repQ d L, repP (a + 1 + 2 + 2) [.r1 3, .r1 2, .r2]) at href
      rw [hP] at href
      exact (hsub.trans (hwrap.trans (hb.trans (hs.trans href)))).mono (by omega)
  | k + 2, a, d, L => by
      have hq1 : fibB (k + 2) + 1 + d = fibB (k + 2) + (d + 1) := by omega
      rw [hq1]
      have hsub := (BR.of_reachesIn (subhub_multi_bounce (fibB (k + 2)) (a + 1) (by omega)
        [] trivial
        (d + 1) 0 L (.r1 2 :: .r3 :: baseT k))).mono (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repCons, Nat.add_zero] at hsub
      have hfib2 : fibB (k + 2) = fibB (k + 1) + fibB k + 2 := rfl
      have hfib3 : fibB (k + 3) = fibB (k + 2) + fibB (k + 1) + 2 := rfl
      have hq2 : a + 1 + 2 * fibB (k + 2) = fibB k + 1 + (a + 2 * fibB (k + 2) - fibB k) := by omega
      have hwrap := (sARB_r3_r12_wrap (a + 1 + 2 * fibB (k + 2)) ((0, 1) :: repQ (d + 1) L)
        (.r3 :: baseT k)).cast_dst (by rw [hq2])
      have ih := climbTk_pass k 0 (a + 2 * fibB (k + 2) - fibB k) ((0, 1) :: repQ (d + 1) L)
      simp only [Nat.zero_add] at ih
      have hunw := unwind_01 (a + 2 * fibB (k + 2) - fibB k) d (fibB (k + 1) + 1) L (baseTm1 k)
      have hfib : fibB (k + 1) + 1 + 1 = fibB (k + 1) + 2 := by omega
      rw [hfib] at hunw
      have hP_eq : a + 2 * fibB (k + 2) - fibB k + 2 = a + fibB (k + 3) + 2 := by omega
      have hR_eq : repCons (.r1 3) (fibB (k + 1) + 1) (.r1 2 :: .r3 :: baseTm1 k) =
          .r1 3 :: baseTm1 (k + 2) := baseT_succ_cons k
      rw [hP_eq, hR_eq] at hunw
      exact (hsub.trans (hwrap.trans (ih.trans hunw))).mono (by omega)

theorem eatStream_base (a : Nat) (ha : 1 ≤ a) (R : BaseR) :
    BR 100 (.sARA, [], .r1 2 :: repCons (.r1 3) a (.r1 2 :: R))
      (.sARB, (0, 1) :: repQ a ((2, 0) :: repQ (a - 1) []), repP 1 R) := by
  rcases a with _ | a1
  · omega
  · rcases a1 with _ | a2
    · exact (BR.of_reachesIn (eatStream_base_1 R)).mono (by omega)
    · have h1 := BR.of_reachesIn (eatStream_base_2_entry (repCons (.r1 3) a2 (.r1 2 :: R)))
      have h2 := (BR.of_reachesIn (hub_multi_bounce a2 0 [2] trivial (.r1 2 :: R))).mono
        (Nat.zero_le _)
      simp only [bounceOut, encBlocks, addLast, Nat.zero_add] at h2
      have h3 := BR.of_reachesIn (era_hub_entry_16 (repP a2 (.r3 :: repP (2 + a2)
        (.r3 :: .r1 2 :: R))))
      have h4 := BR.of_reachesIn (sARB_sweep_P (a2 + 1) [] (.r3 :: repP (2 + a2)
        (.r3 :: .r1 2 :: R)))
      have h5 := BR.of_reachesIn (base_sARB_r3_clean (repQ (a2 + 1) [])
        (repP (2 + a2) (.r3 :: .r1 2 :: R)))
      have h6 := (sARB_r3_r12_wrap (2 + a2) ((2, 0) :: repQ (a2 + 1) []) R).cast_dst (by
        have hq1 : 2 + a2 = a2 + 2 := by omega
        have hq2 : a2 + 1 = a2 + 2 - 1 := by omega
        rw [hq1, hq2])
      exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))).mono (by omega)

theorem eatStream_step (a c H : Nat) (ha : 1 ≤ a) (hc : 1 ≤ c) (ms : List Nat) (hms : AllPos ms)
    (R : BaseR) :
    BR 100 (.sARB, (0, 1) :: repQ c (revL ms ((2, 0) :: repQ H [])),
        repP 1 (repCons (.r1 3) a (.r1 2 :: R)))
      (.sARB, (0, 1) :: repQ a ((2, 0) :: repQ c (revL ms ((2, 0) :: repQ (H + a) []))),
        repP 1 R) := by
  rcases a with _ | a1
  · omega
  · have h1 := sARB_01_bounce_r13 0 (repQ c (revL ms ((2, 0) :: repQ H [])))
      (repCons (.r1 3) a1 (.r1 2 :: R))
    simp only [repCons] at h1
    have h2 := sEL1_r1_4_sweep_chain_H ms hms H c (.r1 2 :: .r3 :: repCons (.r1 3) a1 (.r1 2 :: R))
    rcases a1 with _ | a2
    · have h3 := BR.of_reachesIn (era_hub_entry_16 (repP H (.r3 :: encBlocks ms
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: R)))))
      have h4 := BR.of_reachesIn (sARB_sweep_P (H + 1) [] (.r3 :: encBlocks ms
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: R))))
      have h5 := BR.of_reachesIn (base_sARB_r3_clean (repQ (H + 1) [])
        (encBlocks ms (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: R))))
      have h6 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (H + 1) [])
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: R))
      have h7 := BR.of_reachesIn (sARB_sweep_P (c + 1) (revL ms ((2, 0) :: repQ (H + 1) []))
        (.r1 2 :: .r3 :: .r1 2 :: R))
      have h8 := BR.of_reachesIn (sARB_r12_r3_r12_turn (repQ c (revL ms
        ((2, 0) :: repQ (H + 1) []))) R)
      exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).mono
        (by omega)
    · have h3 := BR.of_reachesIn (era_hub_entry_16 (repP H (.r3 :: encBlocks ms
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) a2 (.r1 2 :: R))))))
      have h4 := BR.of_reachesIn (sARB_sweep_P (H + 1) [] (.r3 :: encBlocks ms
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) a2 (.r1 2 :: R)))))
      have h5 := BR.of_reachesIn (base_sARB_r3_clean (repQ (H + 1) [])
        (encBlocks ms (repP (c + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) a2 (.r1 2 :: R)))))
      have h6 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (H + 1) [])
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) a2 (.r1 2 :: R)))
      have h7 := BR.of_reachesIn (sARB_sweep_P (c + 1) (revL ms ((2, 0) :: repQ (H + 1) []))
        (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) a2 (.r1 2 :: R)))
      rcases c with _ | c'
      · omega
      · have h8 := BR.of_reachesIn (sARB_r12_r3_r13_turn (repQ c'
          (revL ms ((2, 0) :: repQ (H + 1) [])))
          (repCons (.r1 3) a2 (.r1 2 :: R)))
        have h9 := sEL1_r1_4_sweep_chain_H ms hms (H + 1) c' (.r3
          :: repP 2 (.r3 :: repCons (.r1 3) a2 (.r1 2 :: R)))
        have h10 : encBlocks ms (repP (c' + 1) (.r3 :: repP 2 (.r3
          :: repCons (.r1 3) a2 (.r1 2 :: R)))) =
            encBlocks ((ms ++ [c' + 1]) ++ [2]) (repCons (.r1 3) a2 (.r1 2 :: R)) := by
          rw [encBlocks_append, encBlocks_append]; rfl
        rw [h10] at h9
        have hv : ValidMids ((ms ++ [c' + 1]) ++ [2]) :=
          allPos_to_validMids (allPos_append (allPos_append hms ⟨by omega, trivial⟩) ⟨by omega,
            trivial⟩)
        have h11 : BR 0 _ (.sEL1, [], .r1 2 :: repP (H + 1 + a2) (.r3
          :: encBlocks (ms ++ [c' + 1]) (repP (2 + a2) (.r3 :: .r1 2 :: R)))) :=
          ((BR.of_reachesIn (hub_multi_bounce a2 (H + 1) ((ms ++ [c' + 1]) ++ [2]) hv
            (.r1 2 :: R))).mono (Nat.zero_le _)).cast_dst (by
            rw [bounceOut_append_single]
            dsimp only
            rw [encBlocks_append]
            rfl)
        have h12 := BR.of_reachesIn (era_hub_entry_16 (repP (H + 1 + a2)
          (.r3 :: encBlocks (ms ++ [c' + 1]) (repP (2 + a2) (.r3 :: .r1 2 :: R)))))
        have hP2 : H + 1 + a2 + 1 = H + (a2 + 2) := by omega
        change BR 16 _ (.sARB, [], repP (H + 1 + a2 + 1) (.r3 :: encBlocks (ms ++ [c' + 1])
          (repP (2 + a2) (.r3 :: .r1 2 :: R)))) at h12
        rw [hP2] at h12
        have h13 := BR.of_reachesIn (sARB_sweep_P (H + (a2 + 2)) []
          (.r3 :: encBlocks (ms ++ [c' + 1]) (repP (2 + a2) (.r3 :: .r1 2 :: R))))
        have h14 := BR.of_reachesIn (base_sARB_r3_clean (repQ (H + (a2 + 2)) [])
          (encBlocks (ms ++ [c' + 1]) (repP (2 + a2) (.r3 :: .r1 2 :: R))))
        have h15 := sARB_sweep_encBlocks (ms ++ [c' + 1]) ((2, 0) :: repQ (H + (a2 + 2)) [])
          (repP (2 + a2) (.r3 :: .r1 2 :: R))
        rw [revL_append] at h15
        simp only [revL] at h15
        have h16 : BR 20 _ (.sARB, (0, 1) :: repQ (a2 + 2) ((2, 0)
          :: repQ (c' + 1) (revL ms ((2, 0) :: repQ (H + (a2 + 2)) []))), repP 1 R) :=
          (sARB_r3_r12_wrap (2 + a2) ((2, 0) :: repQ (c' + 1) (revL ms
            ((2, 0) :: repQ (H + (a2 + 2)) []))) R).cast_dst (by
            have hq_end : 2 + a2 = a2 + 2 := by omega
            rw [hq_end])
        exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans
          (h9.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans h16)))))))))))))).mono
            (by omega)

theorem eatStream_list_aux :
    ∀ (vs : List Nat), AllPos vs → ∀ (c H : Nat), 1 ≤ c → ∀ (ms : List Nat), AllPos ms → ∀ (R : BaseR),
      BR 0 (.sARB, (0, 1) :: repQ c (revL ms ((2, 0) :: repQ H [])), repP 1 (encStream vs R))
        (.sARB, (0, 1) :: repQ (match vs.getLast? with | none => c | some v => v)
          (revL (match vs with
            | [] => ms | _ :: _ => ms ++ c :: vs.dropLast) ((2, 0) :: repQ (H + vs.sum) [])),
          repP 1 R)
  | [], _, c, H, _, ms, _, R => by
      simp only [List.getLast?_nil, List.sum_nil, Nat.add_zero]; exact BR.refl _
  | [v], ⟨hv, _⟩, c, H, hc, ms, hms, R => by
      simp only [encStream, List.getLast?_singleton, List.dropLast,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      have h := eatStream_step v c H hv hc ms hms R
      rw [revL_append]
      simp only [revL]
      exact h.mono (by omega)
  | v :: w :: rest, ⟨hv, hwr⟩, c, H, hc, ms, hms, R => by
      simp only [encStream]
      have h1 := eatStream_step v c H hv hc ms hms (encStream (w :: rest) R)
      have hms' : AllPos (ms ++ [c]) := allPos_append hms ⟨hc, trivial⟩
      have ih := eatStream_list_aux (w :: rest) hwr v (H + v) hv (ms ++ [c]) hms' R
      rw [revL_append] at ih
      simp only [revL, List.getLast?_cons_cons, List.dropLast_cons_of_ne_nil
        (by simp : w :: rest ≠ []),
        List.sum_cons] at ih ⊢
      have hsum : H + v + (w + rest.sum) = H + (v + (w + rest.sum)) := by omega
      have hcat : (ms ++ [c]) ++ v :: (w :: rest).dropLast = ms ++ c :: v
        :: (w :: rest).dropLast := by simp
      rw [hsum, hcat] at ih
      exact (h1.trans ih).mono (by omega)

theorem eatStream_nonempty (A : List Nat) (hA : AllPos A) (v : Nat) (hv : 1 ≤ v) (R : BaseR) :
    BR 100 (.sARA, [], .r1 2 :: encStream (A ++ [v]) R)
      (.sARB, (0, 1) :: repQ v (revL A ((2, 0) :: repQ (A.sum + v - 1) [])), repP 1 R) := by
  rcases A with _ | ⟨a0, As⟩
  · simp only [List.nil_append, encStream, List.sum_nil, Nat.zero_add, revL]
    exact eatStream_base v hv R
  · rcases hA with ⟨ha0, hAs⟩
    simp only [List.cons_append, encStream]
    have h1 := eatStream_base a0 ha0 (encStream (As ++ [v]) R)
    have h2 := eatStream_list_aux (As ++ [v]) (allPos_append hAs ⟨hv, trivial⟩) a0 (a0 - 1) ha0
      [] trivial R
    have hlast : (As ++ [v]).getLast? = some v := by simp
    rw [hlast, match_cons_append_single] at h2
    simp only [List.nil_append, raw_sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at h2
    have hH : a0 - 1 + (As.sum + v) = (a0 + As.sum) + v - 1 := by omega
    rw [hH] at h2
    exact (h1.trans h2).mono (by omega)

theorem sARA_sweep_Q : ∀ (m : Nat) (L : BaseL) (R : BaseR),
    BR 0 (.sARA, repQ m L, R) (.sARA, L, repP m R)
  | 0, _, _ => BR.refl _
  | m + 1, L, R => by
      have h1 := BR.of_reachesIn (sARA_one_Q (repQ m L) R)
      have h2 := sARA_sweep_Q m L (.r2 :: .r1 0 :: R)
      rw [repP_cons_end] at h2
      exact (h1.trans h2).mono (by omega)

theorem sARA_20_r2_r12 (m : Nat) (L : BaseL) (R : BaseR) :
    BR 30 (.sARA, (2, 0) :: L, repP m (.r2 :: .r1 2 :: R))
      (.sARA, L, .r2 :: .r1 1 :: repCons (.r1 3) m (repP 1 R)) := by
  have h1 := BR.of_reachesIn (base_sARA_20 L (repP m (.r2 :: .r1 2 :: R)))
  have h2 := BR.of_reachesIn (sARB_sweep_P m ((0, 0) :: (0, 0) :: L) (.r2 :: .r1 2 :: R))
  have h3 := BR.of_reachesIn (sARB_r2_r12_flush_entry (repQ m ((0, 0) :: (0, 0) :: L)) R)
  have h4 := BR.of_reachesIn (sEL1_10_sweep_Q m ((0, 0) :: (0, 0) :: L) (repP 1 R))
  have h5 := BR.of_reachesIn (sARA_20_exit L (repCons (.r1 3) m (repP 1 R)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem sARA_20_r2_r11 (m : Nat) (L : BaseL) (R : BaseR) :
    BR 30 (.sARA, (2, 0) :: L, repP m (.r2 :: .r1 1 :: R))
      (.sARA, L, .r2 :: .r1 1 :: repCons (.r1 3) m (.r3 :: R)) := by
  have h1 := BR.of_reachesIn (base_sARA_20 L (repP m (.r2 :: .r1 1 :: R)))
  have h2 := BR.of_reachesIn (sARB_sweep_P m ((0, 0) :: (0, 0) :: L) (.r2 :: .r1 1 :: R))
  have h3 := BR.of_reachesIn (sARB_r2_r11_flush_entry (repQ m ((0, 0) :: (0, 0) :: L)) R)
  have h4 := BR.of_reachesIn (sEL1_10_sweep_Q m ((0, 0) :: (0, 0) :: L) (.r3 :: R))
  have h5 := BR.of_reachesIn (sARA_20_exit L (repCons (.r1 3) m (.r3 :: R)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem sARA_nil_r2_r11 (m : Nat) (R : BaseR) :
    BR 40 (.sARA, [], repP m (.r2 :: .r1 1 :: R))
      (.sEL1, [], .r1 2 :: .r3 :: repCons (.r1 3) m (.r3 :: R)) := by
  have h1 := BR.of_reachesIn (base_sARA_nil (repP m (.r2 :: .r1 1 :: R)))
  have h2 := BR.of_reachesIn (sARB_sweep_P m [(0, 0)] (.r2 :: .r1 1 :: R))
  have h3 := BR.of_reachesIn (sARB_r2_r11_flush_entry (repQ m [(0, 0)]) R)
  have h4 := BR.of_reachesIn (sEL1_10_sweep_Q m [(0, 0)] (.r3 :: R))
  have h5 := BR.of_reachesIn (sARA_nil_exit (repCons (.r1 3) m (.r3 :: R)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem sARA_nil_r2_r12 (m : Nat) (R : BaseR) :
    BR 40 (.sARA, [], repP m (.r2 :: .r1 2 :: R))
      (.sEL1, [], .r1 2 :: .r3 :: repCons (.r1 3) m (repP 1 R)) := by
  have h1 := BR.of_reachesIn (base_sARA_nil (repP m (.r2 :: .r1 2 :: R)))
  have h2 := BR.of_reachesIn (sARB_sweep_P m [(0, 0)] (.r2 :: .r1 2 :: R))
  have h3 := BR.of_reachesIn (sARB_r2_r12_flush_entry (repQ m [(0, 0)]) R)
  have h4 := BR.of_reachesIn (sEL1_10_sweep_Q m [(0, 0)] (repP 1 R))
  have h5 := BR.of_reachesIn (sARA_nil_exit (repCons (.r1 3) m (repP 1 R)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem sARA_drain_from_r12 : ∀ (a : Nat) (as : List Nat) (c : Nat) (L : BaseL) (R : BaseR),
    BR 30 (.sARA, revL (a :: as) L, repP c (.r2 :: .r1 2 :: R))
      (.sARA, L, repP a (.r2 :: .r1 1 :: encDrainHead as c (repP 1 R)))
  | a, [], c, L, R => by
      simp only [revL, encDrainHead]
      have h1 := sARA_20_r2_r12 c (repQ a L) R
      have h2 := sARA_sweep_Q a L (.r2 :: .r1 1 :: repCons (.r1 3) c (repP 1 R))
      exact (h1.trans h2).mono (by omega)
  | a, b :: rest, c, L, R => by
      simp only [revL, encDrainHead]
      have ih := sARA_drain_from_r12 b rest c ((2, 0) :: repQ a L) R
      have h1 := sARA_20_r2_r11 b (repQ a L) (encDrainHead rest c (repP 1 R))
      have h2 := sARA_sweep_Q a L (.r2 :: .r1 1 :: repCons (.r1 3) b
        (.r3 :: encDrainHead rest c (repP 1 R)))
      exact (ih.trans (h1.trans h2)).mono (by omega)

theorem sEL1_00_drain_to_hub (ms : List Nat) (c : Nat) (R : BaseR) :
    BR 50 (.sEL1, (0, 0) :: repQ c (revL ms []), .r1 4 :: R)
      (.sEL1, [], .r1 2 :: encDrainTail (ms ++ [c]) (repP 1 R)) := by
  have h1 := BR.of_reachesIn (sEL1_00_r1_4 (repQ c (revL ms [])) R)
  have h2 := sARA_sweep_Q c (revL ms []) (.r2 :: .r1 2 :: R)
  rcases ms with _ | ⟨a, as⟩
  · simp only [revL, List.nil_append, encDrainTail]
    have h3 := sARA_nil_r2_r12 c R
    exact (h1.trans (h2.trans h3)).mono (by omega)
  · simp only [List.cons_append, encDrainTail]
    have h3 := sARA_drain_from_r12 a as c [] R
    have h4 := sARA_nil_r2_r11 a (encDrainHead as c (repP 1 R))
    rw [encDrainHead_to_tail] at h4
    exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem hub_drain_list_aux :
    ∀ (as : List Nat), AllPos as → ∀ (p : Nat) (ms : List Nat), AllPos ms → ∀ (R : BaseR),
      BR 0 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms (encDrainTail as R)))
        (.sEL1, [], .r1 2 :: repP (p + as.sum) (.r3 :: encBlocks (ms ++ as) R))
  | [], _, p, ms, _, R => by
      simp only [List.sum_nil, Nat.add_zero, List.append_nil, encDrainTail]
      exact BR.refl _
  | a :: as, ⟨ha, has⟩, p, ms, hms, R => by
      simp only [encDrainTail, List.sum_cons]
      have h_eq : encBlocks ms (.r3 :: repCons (.r1 3) a (encDrainTail as R)) =
          encBlocks (ms ++ [0]) (repCons (.r1 3) a (encDrainTail as R)) := by
        rw [encBlocks_append]; rfl
      rw [h_eq]
      have h1 := (BR.of_reachesIn (hub_multi_bounce a p (ms ++ [0]) (validMids_append_one 0 hms)
        (encDrainTail as R))).mono (Nat.zero_le _)
      rw [bounceOut_append_single, Nat.zero_add] at h1
      have ih := hub_drain_list_aux as has (p + a) (ms ++ [a]) (allPos_append hms ⟨ha, trivial⟩) R
      have hsum : p + a + as.sum = p + (a + as.sum) := by omega
      have hcat : (ms ++ [a]) ++ as = ms ++ a :: as := by simp
      rw [hsum, hcat] at ih
      exact (h1.trans ih).mono (by omega)

theorem hub_drain_list (H : Nat) (as : List Nat) (has : AllPos as) (R : BaseR) :
    BR 0 (.sEL1, [], .r1 2 :: encDrainTail (H :: as) R)
      (.sEL1, [], .r1 2 :: repP (2 * H + as.sum) (.r3 :: encBlocks as R)) := by
  simp only [encDrainTail]
  have h1 := (BR.of_reachesIn (hub_multi_bounce H 0 [] trivial (encDrainTail as R))).mono
    (Nat.zero_le _)
  simp only [bounceOut, encBlocks, Nat.zero_add] at h1
  have h2 := hub_drain_list_aux as has (2 * H) [] trivial R
  simp only [encBlocks, List.nil_append] at h2
  exact (h1.trans h2).mono (by omega)

theorem sEL1_10_flush_revL : ∀ (ms : List Nat) (c : Nat) (L : BaseL) (R : BaseR),
    BR 0 (.sEL1, (1, 0) :: repQ c (revL ms L), R)
      (.sEL1, (1, 0) :: L, encStream ms (repCons (.r1 3) c R))
  | [], c, L, R => (BR.of_reachesIn (sEL1_10_sweep_Q c L R)).mono (by omega)
  | m :: ms, c, L, R => by
      simp only [revL, encStream]
      have ih := sEL1_10_flush_revL ms c ((2, 0) :: repQ m L) R
      have h1 := BR.of_reachesIn (sEL1_10_one_20 (repQ m L) (encStream ms (repCons (.r1 3) c R)))
      have h2 := BR.of_reachesIn (sEL1_10_sweep_Q m L (.r1 2 :: encStream ms (repCons (.r1 3) c R)))
      exact (ih.trans (h1.trans h2)).mono (by omega)

theorem hub_r1_2_step1 (p m : Nat) (ms : List Nat) (hms : AllPos ms) (R : BaseR) :
    BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks (ms ++ [m + 1]) (.r1 2 :: .r1 3 :: R)))
      (.sEL1, [], .r1 2 :: repP (p + 1) (.r3 :: encBlocks ms (repP (m + 2)
        (.r1 2 :: .r3 :: R)))) := by
  have h1 := BR.of_reachesIn (era_hub_entry_16 (repP p (.r3 :: encBlocks (ms ++ [m + 1])
    (.r1 2 :: .r1 3 :: R))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (p + 1) [] (.r3 :: encBlocks (ms ++ [m + 1])
    (.r1 2 :: .r1 3 :: R)))
  have h3 : BR 8 _ (.sARB, (2, 0) :: repQ (p + 1) [], encBlocks ms
    (repP (m + 1) (.r3 :: .r1 2 :: .r1 3 :: R))) :=
    (BR.of_reachesIn (base_sARB_r3_clean (repQ (p + 1) []) (encBlocks (ms ++ [m + 1])
      (.r1 2 :: .r1 3 :: R)))).cast_dst (by
      rw [encBlocks_append]; rfl)
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + 1) []) (repP (m + 1)
    (.r3 :: .r1 2 :: .r1 3 :: R))
  have h5 := BR.of_reachesIn (sARB_sweep_P (m + 1) (revL ms ((2, 0) :: repQ (p + 1) []))
    (.r3 :: .r1 2 :: .r1 3 :: R))
  have h6 := BR.of_reachesIn (sARB_r3_r12_r13_turn (repQ m (revL ms ((2, 0) :: repQ (p + 1) []))) R)
  have h7 := sEL1_r1_4_sweep_chain_H ms hms (p + 1) m (.r2 :: .r1 0 :: .r1 2 :: .r3 :: R)
  rw [repP_cons_end] at h7
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem hub_r1_2_step2_r13 (p m : Nat) (ms : List Nat) (hms : AllPos ms) (R : BaseR) :
    BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms (repP (m + 2)
      (.r1 2 :: .r3 :: .r1 3 :: R))))
      (.sEL1, [], .r1 2 :: repP (p + 1) (.r3 :: encBlocks (ms ++ [m + 1, 2]) R)) := by
  have h1 := BR.of_reachesIn (era_hub_entry_16 (repP p (.r3 :: encBlocks ms
    (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R)))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (p + 1) [] (.r3 :: encBlocks ms
    (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))))
  have h3 := BR.of_reachesIn (base_sARB_r3_clean (repQ (p + 1) [])
    (encBlocks ms (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))))
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + 1) []) (repP (m + 2)
    (.r1 2 :: .r3 :: .r1 3 :: R))
  have h5 := BR.of_reachesIn (sARB_sweep_P (m + 2) (revL ms ((2, 0) :: repQ (p + 1) []))
    (.r1 2 :: .r3 :: .r1 3 :: R))
  have h6 := BR.of_reachesIn (sARB_r12_r3_r13_turn (repQ m (revL ms ((2, 0) :: repQ (p + 1) []))) R)
  have h7 := sEL1_r1_4_sweep_chain_H ms hms (p + 1) m (.r3 :: repP 2 (.r3 :: R))
  have hE : encBlocks ms (repP (m + 1) (.r3 :: repP 2 (.r3 :: R)))
    = encBlocks (ms ++ [m + 1, 2]) R := by
    rw [encBlocks_append]; rfl
  rw [hE] at h7
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem hub_sweep_to_arb (p m : Nat) (ms : List Nat) (R : BaseR) :
    BR 20 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms (repP m R)))
      (.sARB, repQ m (revL ((p + 1) :: ms) []), R) := by
  have h1 := BR.of_reachesIn (era_hub_entry_16 (repP p (.r3 :: encBlocks ms (repP m R))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (p + 1) [] (.r3 :: encBlocks ms (repP m R)))
  have h3 := BR.of_reachesIn (base_sARB_r3_clean (repQ (p + 1) []) (encBlocks ms (repP m R)))
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + 1) []) (repP m R)
  have h5 := BR.of_reachesIn (sARB_sweep_P m (revL ms ((2, 0) :: repQ (p + 1) [])) R)
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem m2_m3_halt_turn (ms : List Nat) (c : Nat) (L : BaseL) (R : BaseR) :
    BR 50 (.sARB, L, encBlocks ms (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3
      :: .r1 3 :: R)))
      (.sEL1, (0, 0) :: repQ c (revL ms L), .r1 4 :: repP 5 (.r3 :: R)) := by
  have h1 := sARB_sweep_encBlocks ms L (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3
    :: .r1 3 :: R))
  have h2 := BR.of_reachesIn (sARB_sweep_P (c + 1) (revL ms L) (.r1 2 :: .r3 :: .r1 2 :: .r3
    :: .r1 3 :: .r1 3 :: .r1 3 :: R))
  have h3 := BR.of_reachesIn (m2_m3_halt_turn_core (repQ c (revL ms L)) R)
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem finish_hub_climb (k d p c : Nat) (ms : List Nat) (hms : AllPos ms)
    (hc : fibB k + 1 ≤ c + d) :
    BR 100 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms
        (repP c (.r3 :: repCons (.r1 3) d (.r1 2 :: .r3 :: baseT k)))))
      (.sARB, [], repP (p + d + 2) (.r3 :: encBlocks ms
        (repP (c + d - fibB k) (.r1 3 :: baseT (k + 1))))) := by
  have h_enc : encBlocks ms (repP c (.r3 :: repCons (.r1 3) d (.r1 2 :: .r3 :: baseT k))) =
      encBlocks (ms ++ [c]) (repCons (.r1 3) d (.r1 2 :: .r3 :: baseT k)) := by
    rw [encBlocks_append]; rfl
  rw [h_enc]
  have h1 : BR 0 _ (.sEL1, [], .r1 2 :: repP (p + d) (.r3 :: encBlocks ms
    (repP (c + d) (.r3 :: .r1 2 :: .r3 :: baseT k)))) :=
    ((BR.of_reachesIn (hub_multi_bounce d p (ms ++ [c]) (validMids_append_one c hms)
      (.r1 2 :: .r3 :: baseT k))).mono (Nat.zero_le _)).cast_dst (by
      rw [bounceOut_append_single]
      dsimp only
      rw [encBlocks_append]
      rfl)
  have h2 := BR.of_reachesIn (era_hub_entry_16 (repP (p + d) (.r3
    :: encBlocks ms (repP (c + d) (.r3 :: .r1 2 :: .r3 :: baseT k)))))
  have h3 := BR.of_reachesIn (sARB_sweep_P (p + d + 1) [] (.r3 :: encBlocks ms
    (repP (c + d) (.r3 :: .r1 2 :: .r3 :: baseT k))))
  have h4 := BR.of_reachesIn (base_sARB_r3_clean (repQ (p + d + 1) [])
    (encBlocks ms (repP (c + d) (.r3 :: .r1 2 :: .r3 :: baseT k))))
  have h5 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + d + 1) [])
    (repP (c + d) (.r3 :: .r1 2 :: .r3 :: baseT k))
  have h6 := (sARB_r3_r12_wrap (c + d) (revL ms ((2, 0) :: repQ (p + d + 1) []))
    (.r3 :: baseT k)).cast_dst (by
    have hq : c + d = fibB k + 1 + (c + d - fibB k - 1) := by omega
    rw [hq])
  have h7 := climbTk_pass k 0 (c + d - fibB k - 1) (revL ms ((2, 0) :: repQ (p + d + 1) []))
  simp only [Nat.zero_add] at h7
  have h8 := (sARB_01_bounce_r13 (fibB (k + 1) + 1) (repQ (c + d - fibB k - 1)
    (revL ms ((2, 0) :: repQ (p + d + 1) []))) (baseTm1 k)).cast_dst (by
    rw [baseT_succ_cons])
  have h9 := (sEL1_r1_4_sweep_chain_to_arb_H ms hms (p + d + 1) (c + d - fibB k - 1)
    (.r1 3 :: baseT (k + 1))).cast_dst (by
    have hc_eq : c + d - fibB k - 1 + 1 = c + d - fibB k := by omega
    have hp_eq : p + d + 1 + 1 = p + d + 2 := by omega
    rw [hc_eq, hp_eq])
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans
    (h7.trans (h8.trans h9)))))))).mono (by omega)

theorem sARB_01_20_step_to_00 (a : Nat) (ha : 1 ≤ a) (ms : List Nat) (hms : AllPos ms)
    (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, (0, 1) :: (2, 0) :: L, repP a (.r3 :: encBlocks ms (.r1 3 :: R)))
      (.sARB, (0, 0) :: L, repP (bounceOut 1 a ms).1 (.r3 :: encBlocks
        (bounceOut 1 a ms).2 R)) := by
  have h1 := (BR.of_reachesIn (universal_bounce_core ms (allPos_to_validMids hms) a ha
    ((0, 1) :: (2, 0) :: L) R)).mono (Nat.zero_le _)
  rcases ms with _ | ⟨m0, ms'⟩
  · simp only [coreOut, bounceOut, Nat.mul_one] at h1 ⊢
    have h2 := BR.of_reachesIn (sEL1_01_20_r1_4 L (repP a (.r3 :: encBlocks [] R)))
    exact (h1.trans h2).mono (by omega)
  · rcases a with _ | a'
    · omega
    · simp only [coreOut, bounceOut, Nat.add_sub_cancel] at h1 ⊢
      have h2 := BR.of_reachesIn (sEL1_01_20_r1_4 L
        (repP a' (.r3 :: encBlocks (addLast 1 (m0 :: ms')) R)))
      exact (h1.trans h2).mono (by omega)

theorem sARB_00_drain_r13 (a : Nat) (ha : 1 ≤ a) (ms : List Nat) (hms : AllPos ms)
    (msL : List Nat) (c : Nat) (R : BaseR) :
    BR 50 (.sARB, (0, 0) :: repQ c (revL msL []), repP a (.r3 :: encBlocks ms (.r1 3 :: R)))
      (.sEL1, [], .r1 2 :: encDrainTail (msL ++ [c])
        (repP ((coreOut a ms).1 + 1) (.r3 :: encBlocks (coreOut a ms).2 R))) := by
  have h1 := (BR.of_reachesIn (universal_bounce_core ms (allPos_to_validMids hms) a ha
    ((0, 0) :: repQ c (revL msL [])) R)).mono (Nat.zero_le _)
  have h2 := sEL1_00_drain_to_hub msL c (repP (coreOut a ms).1 (.r3
    :: encBlocks (coreOut a ms).2 R))
  exact (h1.trans h2).mono (by omega)

theorem subhub_r12_step1_nil (a : Nat) (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, L, repP a (.r3 :: .r1 2 :: .r1 3 :: R))
      (.sEL1, L, .r1 4 :: repP a (.r1 2 :: .r3 :: R)) := by
  have h1 := sARB_r3_r12_wrap a L (.r1 3 :: R)
  have h2 := sARB_01_bounce_r13 0 (repQ a L) R
  simp only [repCons] at h2
  have h3 := BR.of_reachesIn (sEL1_r1_4_sweep_Q a L (.r1 2 :: .r3 :: R))
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem subhub_r12_step2_nil (m : Nat) (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, L, repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))
      (.sEL1, L, .r1 4 :: repP m (.r3 :: repP 2 (.r3 :: R))) := by
  have h1 := BR.of_reachesIn (sARB_sweep_P (m + 2) L (.r1 2 :: .r3 :: .r1 3 :: R))
  have h2 := BR.of_reachesIn (sARB_r12_r3_r13_turn (repQ m L) R)
  have h3 := BR.of_reachesIn (sEL1_r1_4_sweep_Q m L (.r3 :: repP 2 (.r3 :: R)))
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem sEL1_01_20_to_Z_turn_nil (c m : Nat) (L : BaseL) (R : BaseR) :
    BR 80 (.sEL1, (0, 1) :: (2, 0) :: repQ (c + 1) L, .r1 4 :: repP m (.r1 3 :: R))
      (.sEL1, repQ c L, .r1 4 :: .r3 :: repCons (.r1 3) (m + 1) (.r1 2 :: .r3 :: R)) := by
  have h1 := BR.of_reachesIn (sEL1_01_20_r1_4 (repQ (c + 1) L) (repP m (.r1 3 :: R)))
  have h2 := BR.of_reachesIn (sARB_sweep_P (m + 2) ((0, 0) :: repQ (c + 1) L) (.r1 3 :: R))
  have h3 := BR.of_reachesIn (sARB_01_r13_entry (repQ (m + 1) ((0, 0) :: repQ (c + 1) L)) R)
  have h4 := BR.of_reachesIn (sEL1_10_sweep_Q (m + 1) ((0, 0) :: repQ (c + 1) L)
    (.r1 2 :: .r3 :: R))
  have h5 := BR.of_reachesIn (sEL1_10_00_Q_turn (repQ c L) (repCons (.r1 3) (m + 1)
    (.r1 2 :: .r3 :: R)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem baseT_split_three (k : Nat) :
    baseT (k + 2) = .r1 3 :: .r1 3 :: .r1 3 :: repCons (.r1 3) (fibB (k + 2) - 3)
      (.r1 2 :: .r3 :: baseT k) := by
  have hge := fibB_ge_three (k + 2) (by omega)
  have hsum : 3 + (fibB (k + 2) - 3) = fibB (k + 2) := by omega
  calc baseT (k + 2)
      = repCons (.r1 3) (3 + (fibB (k + 2) - 3)) (.r1 2 :: .r3 :: baseT k) := by simp only [baseT,
        hsum]
    _ = _ := by rw [repCons_add]; rfl

theorem m2_m3_hub_finish (k p c : Nat) (ms : List Nat) (hms : AllPos ms) (hc : 1 ≤ c) :
    BR 100 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k + 2)))))
      (.sARB, [], repP (2 * p + ms.sum + c + fibB (k + 2) + 1)
        (.r3 :: encBlocks (ms ++ [c]) (repP (fibB (k + 1) + 5) (.r1 3 :: baseT (k + 1))))) := by
  rw [baseT_split_three k]
  have h1 := hub_sweep_to_arb p (c + 1) ms
    (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: repCons (.r1 3) (fibB (k + 2) - 3)
      (.r1 2 :: .r3 :: baseT k))
  have h2 := BR.of_reachesIn (m2_m3_halt_turn_core (repQ c (revL ((p + 1) :: ms) []))
    (repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  have h3 := sEL1_00_drain_to_hub ((p + 1) :: ms) c
    (repP 5 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  simp only [List.cons_append] at h3
  have h4 := hub_drain_list (p + 1) (ms ++ [c]) (allPos_append hms ⟨hc, trivial⟩)
    (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  have hge := fibB_ge_three (k + 2) (by omega)
  have hfib : fibB (k + 2) = fibB (k + 1) + fibB k + 2 := rfl
  have h5 := finish_hub_climb k (fibB (k + 2) - 3) (2 * (p + 1) + (ms ++ [c]).sum) 6
    (ms ++ [c]) (allPos_append hms ⟨hc, trivial⟩) (by omega)
  have hp_eq : 2 * (p + 1) + (ms ++ [c]).sum + (fibB (k + 2) - 3) + 2 =
      2 * p + ms.sum + c + fibB (k + 2) + 1 := by
    simp only [raw_sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
  have hc_eq : 6 + (fibB (k + 2) - 3) - fibB k = fibB (k + 1) + 5 := by omega
  have h5' : BR 100 _ (.sARB, [], repP (2 * p + ms.sum + c + fibB (k + 2) + 1)
      (.r3 :: encBlocks (ms ++ [c]) (repP (fibB (k + 1) + 5) (.r1 3 :: baseT (k + 1))))) :=
    h5.cast_dst (by rw [hp_eq, hc_eq])
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5')))).mono (by omega)

end Bell295
