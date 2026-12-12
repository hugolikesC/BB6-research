/-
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

def encStreamNoEnd : List Nat → BaseR → BaseR
  | [], R => R
  | [a], R => repCons (.r1 3) a R
  | a :: b :: rest, R => repCons (.r1 3) a (.r1 2 :: encStreamNoEnd (b :: rest) R)

def encStreamRest : List Nat → BaseR → BaseR
  | [], R => R
  | a :: as, R => .r1 2 :: repCons (.r1 3) a (encStreamRest as R)

theorem encStreamNoEnd_cons (H : Nat) : ∀ (A : List Nat) (R : BaseR),
    encStreamNoEnd (H :: A) R = repCons (.r1 3) H (encStreamRest A R)
  | [], _ => rfl
  | a :: as, R => by
      simp only [encStreamNoEnd, encStreamRest]
      rw [encStreamNoEnd_cons a as R]

theorem encStream_eq_noEnd : ∀ (A : List Nat) (c : Nat) (R : BaseR),
    encStream A (repCons (.r1 3) c R) = encStreamNoEnd (A ++ [c]) R
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, c, R => by
      have ih := encStream_eq_noEnd (b :: rest) c R
      change repCons (.r1 3) a (.r1 2 :: encStream (b :: rest) (repCons (.r1 3) c R)) =
        repCons (.r1 3) a (.r1 2 :: encStreamNoEnd ((b :: rest) ++ [c]) R)
      rw [ih]

theorem repQ_cons_end (m : Nat) (L : BaseL) :
    repQ m ((0, 0) :: (1, 0) :: L) = repQ (m + 1) L := by
  rw [repQ_add]; rfl

theorem repCons_cons_end {α : Type} (x : α) (m : Nat) (xs : List α) :
    repCons x m (x :: xs) = repCons x (m + 1) xs := by
  rw [repCons_add]; rfl

theorem sARB_r12_r3_r12_r13_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 202
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: bL,
        (.r1 2) :: .r3 :: (.r1 2) :: (.r1 3) :: bR))
      (baseEncode (.sEL1, bL, (.r1 4) :: .r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3
        :: bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=180) (c₂:=⟨.C,false,(pack 14 4238 (Rrest bR)),(pack 15 9490 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=158) (c₂:=⟨.D,false,(pack 10 267 (Rrest bR)),(pack 19 151853 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=136) (c₂:=⟨.D,false,(pack 6 19 (Rrest bR)),(pack 23 2429649 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=114) (c₂:=⟨.A,true,(pack 12 1860 (Rrest bR)),(pack 17 37963 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=92) (c₂:=⟨.E,true,(pack 14 7441 (Rrest bR)),(pack 15 9499 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=70) (c₂:=⟨.E,true,(pack 20 476576 (Rrest bR)),(pack 9 151 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=48) (c₂:=⟨.E,false,(pack 16 29786 (Rrest bR)),(pack 13 2387 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=26) (c₂:=⟨.D,false,(pack 26 30501709 (Rrest bR)),(pack 3 3 (Lword bL))⟩) rfl ?_ rfl
  refine reachesIn_trans_eq (n:=22) (m:=4) (c₂:=⟨.A,true,(pack 26 30501748 (Rrest bR)),(pack 3 3 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem sARB_r12_r3_P_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 43
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, (.r1 2) :: .r3 :: .r2 :: (.r1 0) :: bR))
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: (2, 0) :: bL, bR)) := by
  refine reachesIn_trans_eq (n:=22) (m:=21) (c₂:=⟨.C,false,(pack 10 366 (Rrest bR)),(pack 10 274 (Lword bL))⟩) rfl ?_ rfl
  rfl

theorem sARA_00_flush (ms : List Nat) (c : Nat) (R : BaseR) :
    BR 5 (.sARA, (0, 0) :: repQ c (revL ms []), R)
      (.sEL1, [], .r1 2 :: encStream ms (repCons (.r1 3) c R)) := by
  rcases c with _ | c'
  · rcases list_eq_nil_or_snoc ms with rfl | ⟨xs, x, rfl⟩
    · exact BR.of_reachesIn (first_n R)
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

theorem hub_r1_2_step2_r12_r13 (p m : Nat) (ms : List Nat) (hms : AllPos ms) (R : BaseR) :
    BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms (repP (m + 2)
      (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R))))
      (.sEL1, [], .r1 2 :: repP (p + 1) (.r3 :: encBlocks (ms ++ [m + 1])
        (repP 2 (.r1 2 :: .r3 :: R)))) := by
  have h1 := BR.of_reachesIn (era_hub_entry_16 (repP p (.r3 :: encBlocks ms
    (repP (m + 2) (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R)))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (p + 1) [] (.r3 :: encBlocks ms
    (repP (m + 2) (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R))))
  have h3 := BR.of_reachesIn (base_sARB_r3_clean (repQ (p + 1) [])
    (encBlocks ms (repP (m + 2) (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R))))
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + 1) []) (repP (m + 2)
    (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R))
  have h5 := BR.of_reachesIn (sARB_sweep_P (m + 2) (revL ms ((2, 0) :: repQ (p + 1) []))
    (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R))
  have h6 := BR.of_reachesIn (sARB_r12_r3_r12_r13_turn (repQ m (revL ms
    ((2, 0) :: repQ (p + 1) []))) R)
  have h7 := sEL1_r1_4_sweep_chain_H ms hms (p + 1) m (.r3 :: repP 2 (.r1 2 :: .r3 :: R))
  have hE : encBlocks ms (repP (m + 1) (.r3 :: repP 2 (.r1 2 :: .r3 :: R))) =
      encBlocks (ms ++ [m + 1]) (repP 2 (.r1 2 :: .r3 :: R)) := by
    rw [encBlocks_append]; rfl
  rw [hE] at h7
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem hub_mid_to_arb_end (p last m : Nat) (ms : List Nat) (R : BaseR) :
    BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms (repP (last + 2)
      (.r1 2 :: .r3 :: repP (m + 1) R))))
      (.sARB, repQ (m + 1) (revL ((p + 1) :: ms ++ [last + 1, 1]) []), R) := by
  have h1 := BR.of_reachesIn (era_hub_entry_16 (repP p (.r3 :: encBlocks ms
    (repP (last + 2) (.r1 2 :: .r3 :: repP (m + 1) R)))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (p + 1) [] (.r3 :: encBlocks ms
    (repP (last + 2) (.r1 2 :: .r3 :: repP (m + 1) R))))
  have h3 := BR.of_reachesIn (base_sARB_r3_clean (repQ (p + 1) [])
    (encBlocks ms (repP (last + 2) (.r1 2 :: .r3 :: repP (m + 1) R))))
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + 1) []) (repP (last + 2)
    (.r1 2 :: .r3 :: repP (m + 1) R))
  have h5 := BR.of_reachesIn (sARB_sweep_P (last + 2) (revL ms ((2, 0) :: repQ (p + 1) []))
    (.r1 2 :: .r3 :: repP (m + 1) R))
  have h6 := BR.of_reachesIn (sARB_r12_r3_P_turn (repQ (last + 1)
    (revL ms ((2, 0) :: repQ (p + 1) []))) (repP m R))
  have h7 := BR.of_reachesIn (sARB_sweep_P m ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: (2,
    0) ::
    repQ (last + 1) (revL ms ((2, 0) :: repQ (p + 1) []))) R)
  have hL : repQ m ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: (2, 0) ::
      repQ (last + 1) (revL ms ((2, 0) :: repQ (p + 1) []))) =
      repQ (m + 1) (revL ((p + 1) :: ms ++ [last + 1, 1]) []) := by
    rw [repQ_cons_end]
    have hcat : (p + 1) :: ms ++ [last + 1, 1] = ((p + 1) :: ms) ++ [last + 1, 1] := rfl
    rw [hcat, revL_append]
    rfl
  rw [hL] at h7
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem hub_eat_stream_mid_to_arb :
    ∀ (as : List Nat), AllPos as → ∀ (a p last m : Nat) (ms : List Nat), AllPos ms → ∀ (R : BaseR),
      BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms
          (repP (last + 2) (.r1 2 :: .r3 :: repCons (.r1 3) a (encStreamRest as
            (repP (m + 1) R))))))
        (.sARB, repQ (m + 1) (revL ((p + a + as.sum + 1) :: (ms ++ [last + 1, a + 1] ++ as)) []), R)
  | [], _, 0, p, last, m, ms, _, R => by
      simp only [repCons, encStreamRest, List.sum_nil, Nat.add_zero, List.append_nil]
      exact hub_mid_to_arb_end p last m ms R
  | [], _, a' + 1, p, last, m, ms, hms, R => by
      simp only [repCons, encStreamRest, List.sum_nil, Nat.add_zero, List.append_nil]
      have h1 := hub_r1_2_step2_r13 p last ms hms (repCons (.r1 3) a' (repP (m + 1) R))
      have hms_eq : ms ++ [last + 1, 2] = (ms ++ [last + 1]) ++ [2] := by simp
      rw [hms_eq] at h1
      have hv : ValidMids ((ms ++ [last + 1]) ++ [2]) :=
        allPos_to_validMids (allPos_append (allPos_append hms ⟨by omega, trivial⟩) ⟨by omega,
          trivial⟩)
      have h2 : BR 0 _ (.sEL1, [], .r1 2 :: repP (p + 1 + a') (.r3
        :: encBlocks ((ms ++ [last + 1]) ++ [2 + a']) (repP (m + 1) R))) :=
        ((BR.of_reachesIn (hub_multi_bounce a' (p + 1) ((ms ++ [last + 1]) ++ [2]) hv
          (repP (m + 1) R))).mono (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single])
      have h3 := (hub_sweep_to_arb (p + 1 + a') (m + 1) ((ms ++ [last + 1]) ++ [2 + a']) R).cast_dst
        (by
        have hp : p + 1 + a' + 1 = p + (a' + 1) + 1 := by omega
        have hcat : (ms ++ [last + 1]) ++ [2 + a'] = ms ++ [last + 1, a' + 1 + 1] := by
          have : 2 + a' = a' + 1 + 1 := by omega
          simp [this]
        rw [hp, hcat])
      exact (h1.trans (h2.trans h3)).mono (by omega)
  | b :: bs, ⟨hb, hbs⟩, 0, p, last, m, ms, hms, R => by
      rcases b with _ | b'
      · omega
      · simp only [repCons, encStreamRest, List.sum_cons]
        have h1 := hub_r1_2_step2_r12_r13 p last ms hms (repCons (.r1 3) b'
          (encStreamRest bs (repP (m + 1) R)))
        have ih := hub_eat_stream_mid_to_arb bs hbs b' (p + 1) 0 m (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) R
        have hp : p + 1 + b' + bs.sum + 1 = p + 0 + (b' + 1 + bs.sum) + 1 := by omega
        have hcat : ((ms ++ [last + 1]) ++ [0 + 1, b' + 1] ++ bs)
          = (ms ++ [last + 1, 0 + 1] ++ (b' + 1) :: bs) := by
          simp [List.append_assoc]
        rw [hp, hcat] at ih
        exact (h1.trans ih).mono (by omega)
  | b :: bs, ⟨hb, hbs⟩, a' + 1, p, last, m, ms, hms, R => by
      rcases b with _ | b'
      · omega
      · simp only [repCons, encStreamRest, List.sum_cons]
        have h1 := hub_r1_2_step2_r13 p last ms hms
          (repCons (.r1 3) a' (.r1 2 :: .r1 3 :: repCons (.r1 3) b'
            (encStreamRest bs (repP (m + 1) R))))
        have hms_eq : ms ++ [last + 1, 2] = (ms ++ [last + 1]) ++ [2] := by simp
        rw [hms_eq] at h1
        have hv : ValidMids ((ms ++ [last + 1]) ++ [2]) :=
          allPos_to_validMids (allPos_append (allPos_append hms ⟨by omega, trivial⟩) ⟨by omega,
            trivial⟩)
        have h2 := (BR.of_reachesIn (hub_multi_bounce a' (p + 1) ((ms ++ [last + 1]) ++ [2]) hv
          (.r1 2 :: .r1 3 :: repCons (.r1 3) b' (encStreamRest bs (repP (m + 1) R))))).mono
            (Nat.zero_le _)
        rw [bounceOut_append_single] at h2
        have h2a : 2 + a' = (a' + 1) + 1 := by omega
        rw [h2a] at h2
        have h3 := hub_r1_2_step1 (p + 1 + a') (a' + 1) (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) (repCons (.r1 3) b'
            (encStreamRest bs (repP (m + 1) R)))
        have ih := hub_eat_stream_mid_to_arb bs hbs b' (p + 1 + a' + 1) (a' + 1) m
          (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) R
        have hp : p + 1 + a' + 1 + b' + bs.sum + 1 = p + (a' + 1) + (b' + 1 + bs.sum)
          + 1 := by omega
        have hcat : ((ms ++ [last + 1]) ++ [a' + 1 + 1, b' + 1] ++ bs) =
            (ms ++ [last + 1, a' + 1 + 1] ++ (b' + 1) :: bs) := by
          simp [List.append_assoc]
        rw [hp, hcat] at ih
        exact (h1.trans (h2.trans (h3.trans ih))).mono (by omega)

theorem hub_eat_stream_to_arb (H : Nat) (hH : 2 ≤ H) (A : List Nat) (hA : AllPos A)
    (m : Nat) (hm : 1 ≤ m) (R : BaseR) :
    BR 50 (.sEL1, [], .r1 2 :: encStreamNoEnd (H :: A) (repP m R))
      (.sARB, repQ m (revL (((H :: A).sum - 1) :: H :: A) []), R) := by
  rcases H with _ | _ | h
  · omega
  · omega
  · rcases m with _ | m'
    · omega
    · rw [encStreamNoEnd_cons]
      have h0 := BR.of_reachesIn (base_sEL1_nil (.r1 2 :: .r1 3 :: .r1 3
        :: repCons (.r1 3) h (encStreamRest A (repP (m' + 1) R))))
      have h1 := BR.of_reachesIn (eatStream_base_2_entry (repCons (.r1 3) h
        (encStreamRest A (repP (m' + 1) R))))
      have h2 := (BR.of_reachesIn (hub_multi_bounce h 0 [2] trivial
        (encStreamRest A (repP (m' + 1) R)))).mono (Nat.zero_le _)
      simp only [bounceOut, addLast, Nat.zero_add] at h2
      rcases A with _ | ⟨a, as⟩
      · simp only [encStreamRest, List.sum_cons, List.sum_nil, Nat.add_zero] at h2 ⊢
        have h3 := (hub_sweep_to_arb h (m' + 1) [2 + h] R).cast_dst (by
          have h2h : 2 + h = h + 2 := by omega
          have hp : h + 1 = h + 2 - 1 := by omega
          rw [h2h, hp])
        exact (h0.trans (h1.trans (h2.trans h3))).mono (by omega)
      · rcases hA with ⟨ha, has⟩
        rcases a with _ | a'
        · omega
        · simp only [encStreamRest, repCons, List.sum_cons] at h2 ⊢
          have h2h : [2 + h] = [] ++ [(h + 1) + 1] := by
            have : 2 + h = h + 1 + 1 := by omega
            simp [this]
          rw [h2h] at h2
          have h3 := hub_r1_2_step1 h (h + 1) [] trivial (repCons (.r1 3) a'
            (encStreamRest as (repP (m' + 1) R)))
          have h4 := hub_eat_stream_mid_to_arb as has a' (h + 1) (h + 1) m' [] trivial R
          have hp : h + 1 + a' + as.sum + 1 = h + 2 + (a' + 1 + as.sum) - 1 := by omega
          rw [hp] at h4
          simp only [List.nil_append, List.cons_append] at h4
          exact (h0.trans (h1.trans (h2.trans (h3.trans h4)))).mono (by omega)

theorem hub_eat_stream_mid_to_hub :
    ∀ (as : List Nat), AllPos as → ∀ (a p last : Nat) (ms : List Nat), AllPos ms →
      (match as.getLast? with | none => 1 ≤ a | some v => 2 ≤ v) → ∀ (R : BaseR),
      BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms
          (repP (last + 2) (.r1 2 :: .r3 :: repCons (.r1 3) a (encStreamRest as R)))))
        (.sEL1, [], .r1 2 :: repP (p + a + as.sum) (.r3 :: encBlocks
          (ms ++ [last + 1, a + 1] ++ as) R))
  | [], _, 0, _, _, _, _, hlast, _ => by simp at hlast
  | [], _, a' + 1, p, last, ms, hms, _, R => by
      simp only [repCons, encStreamRest, List.sum_nil, Nat.add_zero, List.append_nil]
      have h1 := hub_r1_2_step2_r13 p last ms hms (repCons (.r1 3) a' R)
      have hms_eq : ms ++ [last + 1, 2] = (ms ++ [last + 1]) ++ [2] := by simp
      rw [hms_eq] at h1
      have hv : ValidMids ((ms ++ [last + 1]) ++ [2]) :=
        allPos_to_validMids (allPos_append (allPos_append hms ⟨by omega, trivial⟩) ⟨by omega,
          trivial⟩)
      have h2 := (BR.of_reachesIn (hub_multi_bounce a' (p + 1) ((ms ++ [last + 1])
        ++ [2]) hv R)).mono (Nat.zero_le _)
      rw [bounceOut_append_single] at h2
      have hp : p + 1 + a' = p + (a' + 1) := by omega
      have hcat : (ms ++ [last + 1]) ++ [2 + a'] = ms ++ [last + 1, a' + 1 + 1] := by
        have : 2 + a' = a' + 1 + 1 := by omega
        simp [this]
      rw [hp, hcat] at h2
      exact (h1.trans h2).mono (by omega)
  | b :: bs, ⟨hb, hbs⟩, 0, p, last, ms, hms, hlast, R => by
      rcases b with _ | b'
      · omega
      · simp only [repCons, encStreamRest, List.sum_cons]
        have h1 := hub_r1_2_step2_r12_r13 p last ms hms (repCons (.r1 3) b' (encStreamRest bs R))
        have hlast' : match bs.getLast? with | none => 1 ≤ b' | some v => 2 ≤ v := by
          cases bs with
          | nil => simp at hlast ⊢; omega
          | cons c cs => simp only [List.getLast?_cons_cons] at hlast ⊢; exact hlast
        have ih := hub_eat_stream_mid_to_hub bs hbs b' (p + 1) 0 (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) hlast' R
        have hp : p + 1 + b' + bs.sum = p + 0 + (b' + 1 + bs.sum) := by omega
        have hcat : ((ms ++ [last + 1]) ++ [0 + 1, b' + 1] ++ bs)
          = (ms ++ [last + 1, 0 + 1] ++ (b' + 1) :: bs) := by
          simp [List.append_assoc]
        rw [hp, hcat] at ih
        exact (h1.trans ih).mono (by omega)
  | b :: bs, ⟨hb, hbs⟩, a' + 1, p, last, ms, hms, hlast, R => by
      rcases b with _ | b'
      · omega
      · simp only [repCons, encStreamRest, List.sum_cons]
        have h1 := hub_r1_2_step2_r13 p last ms hms
          (repCons (.r1 3) a' (.r1 2 :: .r1 3 :: repCons (.r1 3) b' (encStreamRest bs R)))
        have hms_eq : ms ++ [last + 1, 2] = (ms ++ [last + 1]) ++ [2] := by simp
        rw [hms_eq] at h1
        have hv : ValidMids ((ms ++ [last + 1]) ++ [2]) :=
          allPos_to_validMids (allPos_append (allPos_append hms ⟨by omega, trivial⟩) ⟨by omega,
            trivial⟩)
        have h2 := (BR.of_reachesIn (hub_multi_bounce a' (p + 1) ((ms ++ [last + 1]) ++ [2]) hv
          (.r1 2 :: .r1 3 :: repCons (.r1 3) b' (encStreamRest bs R)))).mono (Nat.zero_le _)
        rw [bounceOut_append_single] at h2
        have h2a : 2 + a' = (a' + 1) + 1 := by omega
        rw [h2a] at h2
        have h3 := hub_r1_2_step1 (p + 1 + a') (a' + 1) (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) (repCons (.r1 3) b' (encStreamRest bs R))
        have hlast' : match bs.getLast? with | none => 1 ≤ b' | some v => 2 ≤ v := by
          cases bs with
          | nil => simp at hlast ⊢; omega
          | cons c cs => simp only [List.getLast?_cons_cons] at hlast ⊢; exact hlast
        have ih := hub_eat_stream_mid_to_hub bs hbs b' (p + 1 + a' + 1) (a' + 1) (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) hlast' R
        have hp : p + 1 + a' + 1 + b' + bs.sum = p + (a' + 1) + (b' + 1 + bs.sum) := by omega
        have hcat : ((ms ++ [last + 1]) ++ [a' + 1 + 1, b' + 1] ++ bs) =
            (ms ++ [last + 1, a' + 1 + 1] ++ (b' + 1) :: bs) := by
          simp [List.append_assoc]
        rw [hp, hcat] at ih
        exact (h1.trans (h2.trans (h3.trans ih))).mono (by omega)

theorem hub_eat_stream_to_hub (H : Nat) (hH : 2 ≤ H) (A : List Nat) (hA : AllPos A)
    (v : Nat) (hv : 2 ≤ v) (R : BaseR) :
    BR 50 (.sEL1, [], .r1 2 :: encStreamNoEnd (H :: (A ++ [v])) R)
      (.sEL1, [], .r1 2 :: repP (H + A.sum + v - 2) (.r3 :: encBlocks (H :: (A ++ [v])) R)) := by
  rcases H with _ | _ | h
  · omega
  · omega
  · rw [encStreamNoEnd_cons]
    obtain ⟨a, as, h_eq⟩ : ∃ a as, A ++ [v] = a :: as := by cases A <;> simp
    have hAv : AllPos (a :: as) := h_eq ▸ allPos_append hA ⟨by omega, trivial⟩
    have hlast : (a :: as).getLast? = some v := by rw [← h_eq]; simp
    rcases hAv with ⟨ha, has⟩
    rcases a with _ | a'
    · omega
    · rw [h_eq]
      have h0 := BR.of_reachesIn (base_sEL1_nil (.r1 2 :: .r1 3 :: .r1 3
        :: repCons (.r1 3) h (encStreamRest ((a' + 1) :: as) R)))
      have h1 := BR.of_reachesIn (eatStream_base_2_entry (repCons (.r1 3) h
        (encStreamRest ((a' + 1) :: as) R)))
      have h2 := (BR.of_reachesIn (hub_multi_bounce h 0 [2] trivial
        (encStreamRest ((a' + 1) :: as) R))).mono (Nat.zero_le _)
      simp only [bounceOut, addLast, Nat.zero_add, encStreamRest, repCons] at h2
      have h2h : [2 + h] = [] ++ [(h + 1) + 1] := by
        have : 2 + h = h + 1 + 1 := by omega
        simp [this]
      rw [h2h] at h2
      have h3 := hub_r1_2_step1 h (h + 1) [] trivial (repCons (.r1 3) a' (encStreamRest as R))
      have hlast' : match as.getLast? with | none => 1 ≤ a' | some w => 2 ≤ w := by
        cases as with
        | nil => simp at hlast ⊢; omega
        | cons c cs => simp only [List.getLast?_cons_cons] at hlast ⊢; rw [hlast]; exact hv
      have h4 := hub_eat_stream_mid_to_hub as has a' (h + 1) (h + 1) [] trivial hlast' R
      have hsum : (a' + 1) + as.sum = A.sum + v := by
        have := congrArg List.sum h_eq
        simp only [raw_sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at this
        omega
      have hp : h + 1 + a' + as.sum = h + 2 + A.sum + v - 2 := by omega
      rw [hp] at h4
      simp only [List.nil_append, List.cons_append] at h4
      exact (h0.trans (h1.trans (h2.trans (h3.trans h4)))).mono (by omega)

theorem m2_m3_eq_turn_nil (c : Nat) (L : BaseL) (R : BaseR) :
    BR 80 (.sARB, (0, 1) :: (2, 0) :: L, repP c (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: .r1 3
      :: .r1 3 :: .r1 3 :: R))
      (.sEL1, (0, 0) :: repQ (c + 1) ((0, 0) :: L), .r1 4 :: repP 5 (.r3 :: R)) := by
  have h1 := sARB_r3_r12_wrap c ((0, 1) :: (2, 0) :: L) (.r1 3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3
    :: .r1 3 :: R)
  have h2 := sARB_01_bounce_r13 0 (repQ c ((0, 1) :: (2, 0) :: L))
    (.r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: R)
  simp only [repCons] at h2
  have h3 := BR.of_reachesIn (sEL1_r1_4_sweep_Q c ((0, 1) :: (2, 0) :: L)
    (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: R))
  have h4 := BR.of_reachesIn (sEL1_01_20_r1_4 L
    (repP c (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: R)))
  have h5 := m2_m3_halt_turn [] (c + 1) ((0, 0) :: L) R
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem subhub_r12_step1_cons (a m : Nat) (ms : List Nat) (hms : AllPos ms) (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, L, repP (a + 1) (.r3 :: encBlocks ms (repP m (.r3 :: .r1 2 :: .r1 3 :: R))))
      (.sEL1, L, .r1 4 :: repP a (.r3 :: encBlocks ms (repP (m + 1) (.r1 2 :: .r3 :: R)))) := by
  have h1 := BR.of_reachesIn (sARB_sweep_P (a + 1) L (.r3 :: encBlocks ms
    (repP m (.r3 :: .r1 2 :: .r1 3 :: R))))
  have h2 := BR.of_reachesIn (base_sARB_r3_clean (repQ (a + 1) L)
    (encBlocks ms (repP m (.r3 :: .r1 2 :: .r1 3 :: R))))
  have h3 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (a + 1) L) (repP m
    (.r3 :: .r1 2 :: .r1 3 :: R))
  have h4 := sARB_r3_r12_wrap m (revL ms ((2, 0) :: repQ (a + 1) L)) (.r1 3 :: R)
  have h5 := sARB_01_bounce_r13 0 (repQ m (revL ms ((2, 0) :: repQ (a + 1) L))) R
  simp only [repCons] at h5
  have h6 := sEL1_r1_4_sweep_revL_step ms hms a m L (.r1 2 :: .r3 :: R)
  have h7 := BR.of_reachesIn (sEL1_r1_4_sweep_Q a L (.r3 :: encBlocks ms
    (repP (m + 1) (.r1 2 :: .r3 :: R))))
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem subhub_r12_step2_cons (a m : Nat) (ms : List Nat) (hms : AllPos ms) (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, L, repP (a + 1) (.r3 :: encBlocks ms (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))))
      (.sEL1, L, .r1 4 :: repP a (.r3 :: encBlocks (ms ++ [m + 1, 2]) R)) := by
  have h1 := BR.of_reachesIn (sARB_sweep_P (a + 1) L (.r3 :: encBlocks ms
    (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))))
  have h2 := BR.of_reachesIn (base_sARB_r3_clean (repQ (a + 1) L)
    (encBlocks ms (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))))
  have h3 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (a + 1) L) (repP (m + 2)
    (.r1 2 :: .r3 :: .r1 3 :: R))
  have h4 := BR.of_reachesIn (sARB_sweep_P (m + 2) (revL ms ((2, 0) :: repQ (a + 1) L))
    (.r1 2 :: .r3 :: .r1 3 :: R))
  have h5 := BR.of_reachesIn (sARB_r12_r3_r13_turn (repQ m (revL ms ((2, 0) :: repQ (a + 1) L))) R)
  have h6 := sEL1_r1_4_sweep_revL_step ms hms a m L (.r3 :: repP 2 (.r3 :: R))
  have h7 : BR (37 * a) _ (.sEL1, L, .r1 4 :: repP a (.r3 :: encBlocks (ms ++ [m + 1, 2]) R)) :=
    (BR.of_reachesIn (sEL1_r1_4_sweep_Q a L (.r3 :: encBlocks ms (repP (m + 1)
      (.r3 :: repP 2 (.r3 :: R)))))).cast_dst (by
      rw [encBlocks_append]; rfl)
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem sEL1_01_20_to_Z_turn_cons (c m0 m : Nat) (ms : List Nat) (L : BaseL) (R : BaseR) :
    BR 80 (.sEL1, (0, 1) :: (2, 0) :: repQ (c + 1) L,
        .r1 4 :: repP m0 (.r3 :: encBlocks ms (repP (m + 1) (.r1 3 :: R))))
      (.sEL1, repQ c L,
        .r1 4 :: .r3 :: repCons (.r1 3) (m0 + 2) (.r1 2 :: encStream ms
          (repCons (.r1 3) m (.r1 2 :: .r3 :: R)))) := by
  have h1 := BR.of_reachesIn (sEL1_01_20_r1_4 (repQ (c + 1) L)
    (repP m0 (.r3 :: encBlocks ms (repP (m + 1) (.r1 3 :: R)))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (m0 + 2) ((0, 0) :: repQ (c + 1) L)
    (.r3 :: encBlocks ms (repP (m + 1) (.r1 3 :: R))))
  have h3 := BR.of_reachesIn (base_sARB_r3_clean (repQ (m0 + 2) ((0, 0) :: repQ (c + 1) L))
    (encBlocks ms (repP (m + 1) (.r1 3 :: R))))
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (m0 + 2) ((0, 0) :: repQ (c + 1) L))
    (repP (m + 1) (.r1 3 :: R))
  have h5 := BR.of_reachesIn (sARB_sweep_P (m + 1)
    (revL ms ((2, 0) :: repQ (m0 + 2) ((0, 0) :: repQ (c + 1) L))) (.r1 3 :: R))
  have h6 := BR.of_reachesIn (sARB_01_r13_entry
    (repQ m (revL ms ((2, 0) :: repQ (m0 + 2) ((0, 0) :: repQ (c + 1) L)))) R)
  have h7 := sEL1_10_flush_revL ((m0 + 2) :: ms) m ((0, 0) :: repQ (c + 1) L) (.r1 2 :: .r3 :: R)
  have h8 := BR.of_reachesIn (sEL1_10_00_Q_turn (repQ c L)
    (encStream ((m0 + 2) :: ms) (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).mono
    (by omega)

theorem m2_m3_eq_pass2_r12 (k H p1 : Nat) (hH : 3 ≤ H) (hp1 : 2 ≤ p1) (A : List Nat) (hA : AllPos A) :
    BR 100 (.sEL1, [], .r1 2 :: encStreamNoEnd (H :: A)
        (repP p1 (.r2 :: .r1 2 :: repP 5 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3)
          (.r1 2 :: .r3 :: baseT k)))))
      (.sARB, [], repP (2 * (H + A.sum) + p1 + fibB (k + 2) - 4)
        (.r3 :: encBlocks (((H + A.sum - 1) :: H :: A) ++ [p1])
          (repP (fibB (k + 1) + 5) (.r1 3 :: baseT (k + 1))))) := by
  have h1 := hub_eat_stream_to_arb H (by omega) A hA p1 (by omega)
    (.r2 :: .r1 2 :: repP 5 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  have h2 := BR.of_reachesIn (sARB_r2_r12_flush_entry
    (repQ p1 (revL (((H :: A).sum - 1) :: H :: A) []))
    (repP 5 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k))))
  have h3 := sEL1_10_flush_revL (((H :: A).sum - 1) :: H :: A) p1 []
    (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  have h4 := BR.of_reachesIn (sEL1_10_nil_r12_exit
    (encStream (((H :: A).sum - 1) :: H :: A)
      (repCons (.r1 3) p1 (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3)
        (.r1 2 :: .r3 :: baseT k))))))
  have hsum : (H :: A).sum = H + A.sum := rfl
  have h4' : BR 6 _ (.sEL1, [], .r1 2 :: encStreamNoEnd ((H + A.sum - 1) :: ((H :: A) ++ [p1]))
      (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))) :=
    h4.cast_dst (by rw [hsum, encStream_eq_noEnd]; rfl)
  have h5 := hub_eat_stream_to_hub (H + A.sum - 1) (by omega) (H :: A) ⟨by omega, hA⟩ p1 hp1
    (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  have hge := fibB_ge_three (k + 2) (by omega)
  have hfib : fibB (k + 2) = fibB (k + 1) + fibB k + 2 := rfl
  have hms_pos : AllPos ((H + A.sum - 1) :: ((H :: A) ++ [p1])) :=
    ⟨by omega, allPos_append ⟨by omega, hA⟩ ⟨by omega, trivial⟩⟩
  have h6 := finish_hub_climb k (fibB (k + 2) - 3) ((H + A.sum - 1) + (H :: A).sum + p1 - 2) 6
    ((H + A.sum - 1) :: ((H :: A) ++ [p1])) hms_pos (by omega)
  have hp_eq : (H + A.sum - 1) + (H :: A).sum + p1 - 2 + (fibB (k + 2) - 3) + 2 =
      2 * (H + A.sum) + p1 + fibB (k + 2) - 4 := by simp only [List.sum_cons]; omega
  have hc_eq : 6 + (fibB (k + 2) - 3) - fibB k = fibB (k + 1) + 5 := by omega
  have h6' : BR 100 _ (.sARB, [], repP (2 * (H + A.sum) + p1 + fibB (k + 2) - 4)
      (.r3 :: encBlocks (((H + A.sum - 1) :: H :: A) ++ [p1])
        (repP (fibB (k + 1) + 5) (.r1 3 :: baseT (k + 1))))) :=
    h6.cast_dst (by rw [hp_eq, hc_eq]; rfl)
  exact (h1.trans (h2.trans (h3.trans (h4'.trans (h5.trans h6'))))).mono (by omega)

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

private theorem encBlocks_snoc (A : List Nat) (x : Nat) (R : BaseR) :
    encBlocks A (repP x (.r3 :: R)) = encBlocks (A ++ [x]) R := by
  rw [encBlocks_append]; rfl

private theorem encBlocks_snoc2 (A : List Nat) (x y : Nat) (R : BaseR) :
    encBlocks A (repP x (.r3 :: repP y (.r3 :: R))) = encBlocks (A ++ [x, y]) R := by
  rw [encBlocks_append]; rfl

private theorem encBlocks_snoc_snoc (A : List Nat) (x y : Nat) (R : BaseR) :
    encBlocks A (repP x (.r3 :: repP y (.r3 :: R))) = encBlocks ((A ++ [x]) ++ [y]) R := by
  rw [encBlocks_append, encBlocks_append]; rfl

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

private theorem sEL1_01_to_Z_cons_finish_cons (H aLast m0 m : Nat) (A_pre ms : List Nat)
    (hA_pre : AllPos A_pre) (R : BaseR) :
    BR 40 (.sEL1, (0, 1) :: (2, 0) :: repQ (aLast + 1) (revL A_pre ((2, 0) :: repQ H [])),
        .r1 4 :: repP m0 (.r3 :: encBlocks ms (repP (m + 1) (.r1 3 :: R))))
      (.sARB, [], repP (H + m0 + 3)
        (.r3 :: encBlocks (A_pre ++ [aLast + m0 + 3])
          (.r1 2 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))) := by
  have h1 := sEL1_01_20_to_Z_turn_cons aLast m0 m ms (revL A_pre ((2, 0) :: repQ H [])) R
  have h2 := (sEL1_r1_4_sweep_chain_H A_pre hA_pre H aLast
    (.r3 :: repCons (.r1 3) (m0 + 2) (.r1 2 :: encStream ms (repCons (.r1 3) m
      (.r1 2 :: .r3 :: R))))).cast_dst (by (conv => lhs; rw [encBlocks_snoc]); try rfl)
  have h3 : BR 0 _ (.sEL1, [], .r1 2 :: repP (H + (m0 + 2))
      (.r3 :: encBlocks (A_pre ++ [aLast + 1 + (m0 + 2)])
        (.r1 2 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))) :=
    ((BR.of_reachesIn (hub_multi_bounce (m0 + 2) H (A_pre ++ [aLast + 1])
      (validMids_append_one (aLast + 1) hA_pre)
      (.r1 2 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))).mono
        (Nat.zero_le _)).cast_dst (by
        rw [bounceOut_append_single])
  have h4 := (era_hub_entry_16_p (H + (m0 + 2)) (.r3 :: encBlocks (A_pre ++ [aLast + 1 + (m0 + 2)])
        (.r1 2 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))).cast_dst (by
      have hp : H + (m0 + 2) + 1 = H + m0 + 3 := by omega
      have hl : aLast + 1 + (m0 + 2) = aLast + m0 + 3 := by omega
      rw [hp, hl])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

def tailM1Z (k' : Nat) : BaseR :=
  .r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))

def tailM2Z (k' : Nat) : BaseR :=
  .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)

def tailM3 (k' : Nat) : BaseR :=
  repCons (.r1 3) (fibB (k' + 3) + 1)
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))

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

theorem bounce_S_x1_eq_cons (k' : Nat) (A_pre' : List Nat) (hA : AllPos A_pre') (aLast : Nat)
    (haL : 1 ≤ aLast) :
    BR 40 (.sARA, [], .r1 2 :: encStream ((A_pre' ++ [aLast]) ++ [fibB (k' + 2)])
      (.r1 2 :: .r3 :: baseT (k' + 2)))
      (.sARB, [], repP ((A_pre' ++ [aLast]).sum + 2 * fibB (k' + 2) + 1)
        (.r3 :: encBlocks (A_pre' ++ [aLast + fibB (k' + 2) + 1]) (tailM1Z k'))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  rcases aLast with _ | aL'
  · omega
  · have h1 := bounce_S_x1_climb_mid k' (A_pre' ++ [aL' + 1]) (allPos_append hA ⟨by omega, trivial⟩)
      (fibB (k' + 2)) (Nat.le_refl _)
    simp only [Nat.sub_self, repQ] at h1
    rw [revL_append] at h1
    simp only [revL] at h1
    have h2 := (sEL1_01_to_Z_cons_finish_cons ((A_pre' ++ [aL' + 1]).sum + fibB (k' + 2) - 1) aL'
      (fibB (k' + 2) - 1) (fibB (k' + 1) + 2) A_pre' [] hA (baseT (k' + 1))).cast_dst (by
        have hp : (A_pre' ++ [aL' + 1]).sum + fibB (k' + 2) - 1 + (fibB (k' + 2) - 1) + 3 =
            (A_pre' ++ [aL' + 1]).sum + 2 * fibB (k' + 2) + 1 := by omega
        have hl : aL' + (fibB (k' + 2) - 1) + 3 = aL' + 1 + fibB (k' + 2) + 1 := by omega
        (conv => lhs; rw [hp, hl]); try rfl)
    exact (h1.trans h2).mono (by omega)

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

theorem bounce_M1_eq_cons (k' : Nat) (A_pre : List Nat) (hA_pre : AllPos A_pre) (aLast : Nat)
    (haL : 1 ≤ aLast) :
    BR 40 (.sARA, [], .r1 2 :: encStream ((A_pre ++ [aLast]) ++ [fibB (k' + 3)])
      (.r3 :: tailM1_m1 k'))
      (.sARB, [], repP ((A_pre ++ [aLast]).sum + fibB (k' + 4) + fibB (k' + 3))
        (.r3 :: encBlocks (A_pre ++ [aLast + fibB (k' + 4)]) (tailM2Z k'))) := by
  have hge := fibB_ge_three (k' + 3) (by omega)
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  rcases aLast with _ | aL'
  · omega
  · have h1 := bounce_M1_climb_mid k' (A_pre ++ [aL' + 1]) (allPos_append hA_pre ⟨by omega,
      trivial⟩) (fibB (k' + 3) + 1) (Nat.le_refl _)
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.sub_self, repQ] at h1
    rw [revL_append] at h1
    simp only [revL] at h1
    have h2 := (sEL1_01_to_Z_cons_finish_cons ((A_pre ++ [aL' + 1]).sum + fibB (k' + 3) - 1) aL'
      (fibB (k' + 2) + fibB (k' + 3)) 1 A_pre [] hA_pre (baseT (k' + 2))).cast_dst (by
        have hp : (A_pre ++ [aL' + 1]).sum + fibB (k' + 3) - 1 + (fibB (k' + 2) + fibB (k' + 3)) + 3
          =
            (A_pre ++ [aL' + 1]).sum + fibB (k' + 4) + fibB (k' + 3) := by omega
        have hl : aL' + (fibB (k' + 2) + fibB (k' + 3)) + 3 = aL' + 1 + fibB (k' + 4) := by omega
        (conv => lhs; rw [hp, hl]); try rfl)
    exact (h1.trans h2).mono (by omega)

private theorem bounce_M1_x1_climb_mid (k' : Nat) (A_pre : List Nat) (hA_pre : AllPos A_pre) (a : Nat)
    (ha : fibB (k' + 3) ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM1_m1 k'))
      (.sEL1, (0, 1) :: repQ (a - fibB (k' + 3)) (revL A_pre ((2, 0)
        :: repQ (A_pre.sum + a - 1) [])),
        .r1 4 :: repP (fibB (k' + 3) - 1) (.r3 :: repP (fibB (k' + 2) + 1)
          (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hb1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  let L_under := revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) [])
  have hr : tailM1_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))) := by
    unfold tailM1_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a (by omega)
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
      (conv => lhs; rw [repQ_pos (by omega)]); try rfl)
  have h2 := (BR.of_reachesIn (x1_entry (repQ (a - 1) L_under)
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
      (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
      have hq : a - 1 = (fibB (k' + 2) - 1) + (a - fibB (k' + 2)) := by omega
      have hr2 : fibB (k' + 2) - 1 = (fibB (k' + 2) - 1) + 0 := by omega
      (conv => lhs; rw [hq]; rw [hr2]); try rfl)
  have h3 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 1) 1 (by omega) [2] trivial
    (a - fibB (k' + 2)) 0 L_under
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
      (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h3
  have h3' : BR 0 _ (.sARB, (0, 1) :: repQ (a - fibB (k' + 2)) L_under,
      repP ((fibB (k' + 2) - 1) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 1)
        (.r3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
          (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
    h3.cast_dst (by
      have h1a : 1 + (fibB (k' + 2) - 1) = (fibB (k' + 2) - 1) + 1 := by omega
      have h2a : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
      (conv => lhs; rw [h1a, h2a]); try rfl)
  have h4 := (subhub_r12_step1_cons (fibB (k' + 2) - 1) (fibB (k' + 2) + 1) [] trivial
    ((0, 1) :: repQ (a - fibB (k' + 2)) L_under)
    (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
      have hq : a - fibB (k' + 2) = (a - fibB (k' + 2) - 1) + 1 := by omega
      (conv => lhs; rw [hq]); try rfl)
  have h5 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 2) - 1) L_under) (fibB (k' + 2) - 1)
    (.r3 :: repP (fibB (k' + 2) + 2)
      (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3
        :: baseT (k' + 1))))).cast_dst (by
        have h1a : fibB (k' + 2) - 1 + 2 = fibB (k' + 2) + 1 := by omega
        change _ = (Mode.sARB, (0, 1) :: repQ (a - fibB (k' + 2) - 1) L_under,
          repP (fibB (k' + 2) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 2)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
              (.r1 2 :: .r3 :: baseT (k' + 1))))))
        simp only [encBlocks, ← h1a]; try rfl)
  have h6 := (subhub_r12_step2_cons (fibB (k' + 2)) (fibB (k' + 2)) [] trivial
    ((0, 1) :: repQ (a - fibB (k' + 2) - 1) L_under)
    (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
      have hq : a - fibB (k' + 2) - 1 = (a - fibB (k' + 2) - 2) + 1 := by omega
      (conv => lhs; rw [hq]); try rfl)
  have h7 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 2) - 2) L_under) (fibB (k' + 2))
    (.r3 :: encBlocks [fibB (k' + 2) + 1, 2]
      (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
        have hq : a - fibB (k' + 2) - 2 = fibB (k' + 1) + (a - fibB (k' + 3)) := by omega
        have hr2 : fibB (k' + 1) = fibB (k' + 1) + 0 := by omega
        (conv => lhs; rw [hq]; rw [hr2]); try rfl)
  have h8 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 1)) (fibB (k' + 2) + 2) (by omega)
    [fibB (k' + 2) + 1, 2] ⟨by omega, trivial⟩ (a - fibB (k' + 3)) 0 L_under
    (.r1 2 :: .r3 :: baseT (k' + 1)))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h8
  let L1 := (0, 1) :: repQ (a - fibB (k' + 3)) L_under
  have h8' : BR 0 _ (.sARB, L1, repP (fibB (k' + 3))
      (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 2)
        (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))) :=
    h8.cast_dst (by
      have h1a : fibB (k' + 2) + 2 + fibB (k' + 1) = fibB (k' + 3) := by omega
      have h2a : 2 + fibB (k' + 1) = fibB (k' + 1) + 2 := by omega
      rw [h1a, h2a])
  have h9 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 3)) L1
    (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 2)
      (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))))
  have h10 := BR.of_reachesIn (base_sARB_r3_clean (repQ (fibB (k' + 3)) L1)
    (repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3
      :: baseT (k' + 1)))))
  have h11 := sARB_sweep_encBlocks [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L1)
    (repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))
  have h12 := (sARB_r3_r12_wrap (fibB (k' + 1) + 2)
    (revL [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L1)) (.r3 :: baseT (k' + 1))).cast_dst
      (by
      have hq : fibB (k' + 1) + 2 = fibB (k' + 1) + 1 + 1 := by omega
      rw [hq])
  have h13 := climbTk_pass (k' + 1) 0 1 (revL [fibB (k' + 2) + 1]
    ((2, 0) :: repQ (fibB (k' + 3)) L1))
  simp only [Nat.zero_add] at h13
  have h14 := (sARB_01_bounce_r13 (fibB (k' + 2) + 1)
    (repQ 1 (revL [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L1)))
      (baseTm1 (k' + 1))).cast_dst (by
      have hq : fibB (k' + 3) = (fibB (k' + 3) - 1) + 1 := by omega
      (conv => lhs; rw [baseT_succ_cons (k' + 1), hq]); try rfl)
  have h15 := sEL1_r1_4_sweep_revL_step [fibB (k' + 2) + 1] ⟨by omega, trivial⟩
    (fibB (k' + 3) - 1) 1 L1 (.r1 3 :: baseT (k' + 2))
  have h16 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 3) - 1) L1
    (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2)))))
  exact (h1.trans (h2.trans (h3'.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8'.trans
    (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans
      (h15.trans h16))))))))))))))).mono (by omega)

theorem bounce_M1_x1_gt (k' : Nat) (A_pre : List Nat) (hA_pre : AllPos A_pre) (a : Nat)
    (ha : fibB (k' + 3) + 1 ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM1_m1 k'))
      (.sARB, [], repP (A_pre.sum + a) (.r3 :: encBlocks A_pre (repP (a - fibB (k' + 3))
        (tailM3 k')))) := by
  have hge := fibB_ge_three (k' + 3) (by omega)
  have h1 := (bounce_M1_x1_climb_mid k' A_pre hA_pre a (by omega)).cast_dst (by
    have hq : a - fibB (k' + 3) = (a - fibB (k' + 3) - 1) + 1 := by omega
    (conv => lhs; rw [hq]); try rfl)
  let L1 := repQ (a - fibB (k' + 3) - 1) (revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) []))
  have h2 := (era_subhub_reflect_47_p L1 (fibB (k' + 3) - 1) (.r3
    :: repP (fibB (k' + 2) + 1) (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2))))).cast_dst (by
      have hp : fibB (k' + 3) - 1 + 2 = fibB (k' + 3) + 1 := by omega
      change _ = (Mode.sARB, (0, 1) :: L1, encBlocks [fibB (k' + 3) + 1,
        fibB (k' + 2) + 1] (repP 2 (.r1 3 :: baseT (k' + 2))))
      simp only [encBlocks, ← hp]; try rfl)
  have h3 := (sARB_01_bounce_chain_r13 [fibB (k' + 3) + 1, fibB (k' + 2) + 1] 1 L1
    (baseT (k' + 2))).cast_dst (by rfl)
  have h4 := (sEL1_r1_4_sweep_chain_to_arb_H A_pre hA_pre (A_pre.sum + a - 1)
    (a - fibB (k' + 3) - 1) (tailM3 k')).cast_dst (by
      have hp : A_pre.sum + a - 1 + 1 = A_pre.sum + a := by omega
      have hc : a - fibB (k' + 3) - 1 + 1 = a - fibB (k' + 3) := by omega
      rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem bounce_M1_x1_lt (k' : Nat) (A_pre : List Nat) (hA_pre : AllPos A_pre) (a : Nat)
    (ha1 : 1 ≤ a) (ha2 : a ≤ fibB (k' + 3) - 1) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM1_m1 k'))
      (.sARB, [], repP (3 * A_pre.sum + fibB (k' + 3) + a - 2)
        (.r3 :: encBlocks (A_pre ++ [a + 1, fibB (k' + 2) + 1]) (repP 2
          (.r1 3 :: baseT (k' + 2))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hb1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A_pre.sum + a - 1) A_pre
  have hr : tailM1_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))) := by
    unfold tailM1_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a ha1
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
      have hq : a = (a - 1) + 1 := by omega
      (conv => lhs; rw [hrev, hq]); try rfl)
  have h2 := BR.of_reachesIn (x1_entry (repQ (a - 1) ((2, 0) :: repQ cL (revL msL [])))
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
      (.r1 2 :: .r3 :: baseT (k' + 1)))))
  by_cases hlt_bk : a < fibB (k' + 2) - 1
  · have h2' : BR 197 _ (.sARB, (0, 1) :: repQ ((a - 1) + 0) ((2, 0) :: repQ cL (revL msL [])),
        repP 1 (.r3 :: encBlocks [2] (repCons (.r1 3) ((a - 1) + (fibB (k' + 2) - a))
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
      h2.cast_dst (by
        have hq : a - 1 = (a - 1) + 0 := by omega
        have hr2 : fibB (k' + 2) - 1 = (a - 1) + (fibB (k' + 2) - a) := by omega
        (conv => lhs; rw [hq]; rw [hr2]); try rfl)
    have h3 := (BR.of_reachesIn (subhub_multi_bounce (a - 1) 1 (by
      omega) [2] trivial 0 (fibB (k' + 2) - a)
      ((2, 0) :: repQ cL (revL msL []))
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
        (Nat.zero_le _)
    simp only [bounceOut, addLast, encBlocks, repQ] at h3
    have h3' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
        repP a (.r3 :: encBlocks [a + 1] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - a - 1)
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
      h3.cast_dst (by
        have h1a : 1 + (a - 1) = a := by omega
        have h2a : 2 + (a - 1) = a + 1 := by omega
        have hr2 : fibB (k' + 2) - a = (fibB (k' + 2) - a - 1) + 1 := by omega
        (conv => lhs; rw [h1a, h2a, hr2]); try rfl)
    have h4 := (sARB_01_20_step_to_00 a ha1 [a + 1] ⟨by omega, trivial⟩ (repQ cL (revL msL []))
      (repCons (.r1 3) (fibB (k' + 2) - a - 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
        (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
        simp only [bounceOut, addLast, encBlocks]
        have h2a : a + 1 + 1 = a + 2 := by omega
        have hr2 : fibB (k' + 2) - a - 1 = (fibB (k' + 2) - a - 2) + 1 := by omega
        (conv => lhs; rw [h2a, hr2]); try rfl)
    have h5 := (sARB_00_drain_r13 (a + 1) (by omega) [a + 2] ⟨by omega, trivial⟩ msL cL
      (repCons (.r1 3) (fibB (k' + 2) - a - 2) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
        (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
        simp only [coreOut, addLast, encBlocks, hcat]
        have h1a : a + 1 - 1 + 1 = a + 1 := by omega
        have h2a : a + 2 + 1 = a + 3 := by omega
        rw [h1a, h2a])
    have h6 := (hub_drain_list (A_pre.sum + a - 1) A_pre hA_pre
      (repP (a + 1) (.r3 :: repP (a + 3) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - a - 2)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))))).cast_dst
          (by
          change _ = (Mode.sEL1, [], .r1 2 :: repP (2 * (A_pre.sum + a - 1) + A_pre.sum)
            (.r3 :: encBlocks ((A_pre ++ [a + 1]) ++ [a + 3]) (repCons (.r1 3)
              (fibB (k' + 2) - a - 2)
              (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))))
          (conv => lhs; rw [encBlocks_snoc_snoc]); try rfl)
    have h7 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A_pre.sum + fibB (k' + 2) + a - 4)
        (.r3 :: encBlocks ((A_pre ++ [a + 1]) ++ [fibB (k' + 2) + 1])
          (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
            :: baseT (k' + 1))))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - a - 2)
        (2 * (A_pre.sum + a - 1) + A_pre.sum)
        ((A_pre ++ [a + 1]) ++ [a + 3]) (validMids_append_one (a + 3)
          (allPos_append hA_pre ⟨by omega, trivial⟩))
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
          (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 2 * (A_pre.sum + a - 1) + A_pre.sum + (fibB (k' + 2) - a - 2) =
              3 * A_pre.sum + fibB (k' + 2) + a - 4 := by omega
          have hl : a + 3 + (fibB (k' + 2) - a - 2) = fibB (k' + 2) + 1 := by omega
          (conv => lhs; rw [hp, hl]); try rfl)
    have h8 := hub_r1_2_step1 (3 * A_pre.sum + fibB (k' + 2) + a - 4) (fibB (k' + 2))
      (A_pre ++ [a + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
      (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
    have h9 := (hub_r1_2_step2_r13 (3 * A_pre.sum + fibB (k' + 2) + a - 4 + 1) (fibB (k' + 2))
      (A_pre ++ [a + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
      (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
        have hcat2 : (A_pre ++ [a + 1]) ++ [fibB (k' + 2) + 1, 2]
          = (A_pre ++ [a + 1, fibB (k' + 2) + 1]) ++ [2] := by simp
        (conv => lhs; rw [hcat2, encBlocks_append]); try rfl)
    have h10 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (3 * A_pre.sum + fibB (k' + 2) + a - 4
      + 1 + 1) 2
      (A_pre ++ [a + 1, fibB (k' + 2) + 1]) (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩)
        (by omega)).cast_dst (by
        have hp : 3 * A_pre.sum + fibB (k' + 2) + a - 4 + 1 + 1 + fibB (k' + 1) + 2 =
            3 * A_pre.sum + fibB (k' + 3) + a - 2 := by omega
        have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
        rw [hp, hc])
    exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans (h6.trans
      (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)
  · by_cases heq_bkm1 : a = fibB (k' + 2) - 1
    · subst heq_bkm1
      have h2' : BR 197 _ (.sARB, (0, 1) :: repQ ((fibB (k' + 2) - 2) + 0)
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [2] (repCons (.r1 3) ((fibB (k' + 2) - 2) + 1)
            (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
        h2.cast_dst (by
          have hq : fibB (k' + 2) - 1 - 1 = (fibB (k' + 2) - 2) + 0 := by omega
          have hr2 : fibB (k' + 2) - 1 = (fibB (k' + 2) - 2) + 1 := by omega
          (conv => lhs; rw [hq]; rw [hr2]); try rfl)
      have h3 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 2) 1 (by
        omega) [2] trivial 0 1
        ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
          (Nat.zero_le _)
      simp only [bounceOut, addLast, encBlocks, repQ, repCons] at h3
      have h3' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
          repP (fibB (k' + 2) - 1) (.r3 :: encBlocks [fibB (k' + 2)]
            (.r1 3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
              (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
        h3.cast_dst (by
          have h1a : 1 + (fibB (k' + 2) - 2) = fibB (k' + 2) - 1 := by omega
          have h2a : 2 + (fibB (k' + 2) - 2) = fibB (k' + 2) := by omega
          (conv => lhs; rw [h1a, h2a]); try rfl)
      have h4 := (sARB_01_20_step_to_00 (fibB (k' + 2) - 1) (by omega) [fibB (k' + 2)] ⟨by omega,
        trivial⟩
        (repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
          :: baseT (k' + 1)))).cast_dst (by
          simp only [bounceOut, addLast, encBlocks]
          change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
            repP ((fibB (k' + 2) - 1) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 1)
              (.r3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
                (.r1 2 :: .r3 :: baseT (k' + 1))))))
          rfl)
      have h5 := subhub_r12_step1_cons (fibB (k' + 2) - 1) (fibB (k' + 2) + 1) [] trivial
        ((0, 0) :: repQ cL (revL msL []))
        (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
      have h6 := (sEL1_00_drain_to_hub msL cL
        (repP (fibB (k' + 2) - 1) (.r3 :: repP (fibB (k' + 2) + 2)
          (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
            (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
            (conv => lhs; rw [hcat]); try rfl)
      have h7 := (hub_drain_list (A_pre.sum + (fibB (k' + 2) - 1) - 1) A_pre hA_pre
        (repP (fibB (k' + 2) - 1 + 1) (.r3 :: repP (fibB (k' + 2) + 2)
          (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
            (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
              (conv => lhs; rw [encBlocks_snoc]); try rfl)
      have h8 := (hub_r1_2_step2_r13 (2 * (A_pre.sum + (fibB (k' + 2) - 1) - 1) + A_pre.sum)
        (fibB (k' + 2))
        (A_pre ++ [fibB (k' + 2) - 1 + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
        (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
          have hcat2 : (A_pre ++ [fibB (k' + 2) - 1 + 1]) ++ [fibB (k' + 2) + 1, 2] =
              (A_pre ++ [fibB (k' + 2) - 1 + 1, fibB (k' + 2) + 1]) ++ [2] := by simp
          (conv => lhs; rw [hcat2, encBlocks_append]); try rfl)
      have h9 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (2 * (A_pre.sum
        + (fibB (k' + 2) - 1) - 1) + A_pre.sum + 1) 2
        (A_pre ++ [fibB (k' + 2) - 1 + 1, fibB (k' + 2) + 1]) (allPos_append hA_pre ⟨by omega,
          ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
          have hp : 2 * (A_pre.sum + (fibB (k' + 2) - 1) - 1) + A_pre.sum + 1 + fibB (k' + 1) + 2 =
              3 * A_pre.sum + fibB (k' + 3) + (fibB (k' + 2) - 1) - 2 := by omega
          have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
          rw [hp, hc])
      exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans (h6.trans
        (h7.trans (h8.trans h9)))))))).mono (by omega)
    · 
      have h2' : BR 197 _ (.sARB, (0, 1) :: repQ ((fibB (k' + 2) - 1) + (a - fibB (k' + 2)))
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [2] (repCons (.r1 3) ((fibB (k' + 2) - 1) + 0)
            (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
              (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
        h2.cast_dst (by
          have hq : a - 1 = (fibB (k' + 2) - 1) + (a - fibB (k' + 2)) := by omega
          have hr2 : fibB (k' + 2) - 1 = (fibB (k' + 2) - 1) + 0 := by omega
          (conv => lhs; rw [hq]; rw [hr2]); try rfl)
      have h3 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 1) 1 (by omega) [2] trivial
        (a - fibB (k' + 2)) 0 ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
          :: baseT (k' + 1))))).mono (Nat.zero_le _)
      simp only [bounceOut, addLast, encBlocks, repCons] at h3
      have h3' : BR 0 _ (.sARB, (0, 1) :: repQ (a - fibB (k' + 2))
        ((2, 0) :: repQ cL (revL msL [])),
          repP ((fibB (k' + 2) - 1) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 1)
            (.r3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
              (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
        h3.cast_dst (by
          have h1a : 1 + (fibB (k' + 2) - 1) = (fibB (k' + 2) - 1) + 1 := by omega
          have h2a : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
          (conv => lhs; rw [h1a, h2a]); try rfl)
      by_cases heq_bk : a = fibB (k' + 2)
      · subst heq_bk
        simp only [Nat.sub_self, repQ] at h2' h3'
        have h4 := subhub_r12_step1_cons (fibB (k' + 2) - 1) (fibB (k' + 2) + 1) [] trivial
          ((0, 1) :: (2, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
        have h5 := (sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (fibB (k' + 2) - 1)
          (.r3 :: repP (fibB (k' + 2) + 2)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
              (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
              have h1a : fibB (k' + 2) - 1 + 2 = fibB (k' + 2) + 1 := by omega
              change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (fibB (k' + 2) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 2)
                  (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
                    (.r1 2 :: .r3 :: baseT (k' + 1))))))
              simp only [encBlocks, ← h1a]; try rfl)
        have h6 := subhub_r12_step2_cons (fibB (k' + 2)) (fibB (k' + 2)) [] trivial
          ((0, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))
        have h7 := (sEL1_00_drain_to_hub msL cL
          (repP (fibB (k' + 2)) (.r3 :: encBlocks [fibB (k' + 2) + 1, 2]
            (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
              (conv => lhs; rw [hcat]); try rfl)
        have h8 := (hub_drain_list (A_pre.sum + fibB (k' + 2) - 1) A_pre hA_pre
          (repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP 2
            (.r3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))))).cast_dst
              (by
              (conv => lhs; rw [encBlocks_snoc2]); try rfl)
        have h9 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (2 * (A_pre.sum + fibB (k' + 2) - 1)
          + A_pre.sum) 2
          (A_pre ++ [fibB (k' + 2) + 1, fibB (k' + 2) + 1]) (allPos_append hA_pre ⟨by omega,
            ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
            have hp : 2 * (A_pre.sum + fibB (k' + 2) - 1) + A_pre.sum + fibB (k' + 1) + 2 =
                3 * A_pre.sum + fibB (k' + 3) + fibB (k' + 2) - 2 := by omega
            have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
            rw [hp, hc])
        exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans
          (h6.trans (h7.trans (h8.trans h9)))))))).mono (by omega)
      · 
        have h4 := (subhub_r12_step1_cons (fibB (k' + 2) - 1) (fibB (k' + 2) + 1) [] trivial
          ((0, 1) :: repQ (a - fibB (k' + 2)) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
            have hq : a - fibB (k' + 2) = (a - fibB (k' + 2) - 1) + 1 := by omega
            (conv => lhs; rw [hq]); try rfl)
        have h5 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 2) - 1)
          ((2, 0) :: repQ cL (revL msL []))) (fibB (k' + 2) - 1) (.r3 :: repP (fibB (k' + 2) + 2)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
              (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
              have h1a : fibB (k' + 2) - 1 + 2 = fibB (k' + 2) + 1 := by omega
              change _ = (Mode.sARB, (0, 1) :: repQ (a - fibB (k' + 2) - 1)
                ((2, 0) :: repQ cL (revL msL [])),
                repP (fibB (k' + 2) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 2)
                  (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
                    (.r1 2 :: .r3 :: baseT (k' + 1))))))
              simp only [encBlocks, ← h1a]; try rfl)
        have h6 := subhub_r12_step2_cons (fibB (k' + 2)) (fibB (k' + 2)) [] trivial
          ((0, 1) :: repQ (a - fibB (k' + 2) - 1) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))
        by_cases heq_bk1 : a = fibB (k' + 2) + 1
        · subst heq_bk1
          simp only [Nat.add_sub_cancel_left, Nat.sub_self, repQ] at h2' h3' h4 h5 h6
          have h7 := (sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (fibB (k' + 2))
            (.r3 :: encBlocks [fibB (k' + 2) + 1, 2]
              (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
                change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
                  repP (fibB (k' + 2) + 2) (.r3 :: encBlocks [fibB (k' + 2) + 1, 2]
                    (.r1 3 :: repCons (.r1 3) (fibB (k' + 1) - 1)
                      (.r1 2 :: .r3 :: baseT (k' + 1)))))
                (conv => lhs; rw [repCons_pos (.r1 3) (by
                  have := fibB_pos (k' + 1) (by omega); omega)]); try rfl)
          have h8 := (sARB_00_drain_r13 (fibB (k' + 2) + 2) (by omega) [fibB (k' + 2) + 1, 2]
            ⟨by omega, ⟨by omega, trivial⟩⟩ msL cL
            (repCons (.r1 3) (fibB (k' + 1) - 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
              (conv => lhs; simp only [coreOut, addLast, encBlocks, hcat]); try rfl)
          have h9 := (hub_drain_list (A_pre.sum + (fibB (k' + 2) + 1) - 1) A_pre hA_pre
            (repP (fibB (k' + 2) + 2) (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP 3
              (.r3 :: repCons (.r1 3) (fibB (k' + 1) - 1) (.r1 2 :: .r3
                :: baseT (k' + 1))))))).cast_dst (by
                (conv => lhs; rw [encBlocks_snoc2]); try rfl)
          have h10 := (finish_hub_climb (k' + 1) (fibB (k' + 1) - 1)
            (2 * (A_pre.sum + (fibB (k' + 2) + 1) - 1) + A_pre.sum) 3
            (A_pre ++ [fibB (k' + 2) + 2, fibB (k' + 2) + 1])
            (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
              have hp : 2 * (A_pre.sum + (fibB (k' + 2) + 1) - 1) + A_pre.sum + (fibB (k' + 1) - 1)
                + 2 =
                  3 * A_pre.sum + fibB (k' + 3) + (fibB (k' + 2) + 1) - 2 := by omega
              have hc : 3 + (fibB (k' + 1) - 1) - fibB (k' + 1) = 2 := by omega
              rw [hp, hc])
          exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans
            (h6.trans (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)
        · 
          have h6' : BR 40 _ (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: repQ (a - fibB (k' + 2) - 2)
            ((2, 0) :: repQ cL (revL msL [])),
              .r1 4 :: repP (fibB (k' + 2)) (.r3 :: encBlocks [fibB (k' + 2) + 1, 2]
                (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
            h6.cast_dst (by
              have hq : a - fibB (k' + 2) - 1 = (a - fibB (k' + 2) - 2) + 1 := by omega
              (conv => lhs; rw [hq]); try rfl)
          have h7 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 2) - 2)
            ((2, 0) :: repQ cL (revL msL []))) (fibB (k' + 2)) (.r3 :: encBlocks [fibB (k' + 2) + 1,
              2]
              (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
                have hq : a - fibB (k' + 2) - 2 = (a - fibB (k' + 2) - 2) + 0 := by omega
                have hr2 : fibB (k' + 1) = (a - fibB (k' + 2) - 2) + (fibB (k' + 3) - a) := by omega
                (conv => lhs; rw [hq]; rw [hr2]); try rfl)
          have h8 := (BR.of_reachesIn (subhub_multi_bounce (a - fibB (k' + 2) - 2)
            (fibB (k' + 2) + 2) (by omega)
            [fibB (k' + 2) + 1, 2] ⟨by omega, trivial⟩ 0 (fibB (k' + 3) - a)
              ((2, 0) :: repQ cL (revL msL []))
            (.r1 2 :: .r3 :: baseT (k' + 1)))).mono (Nat.zero_le _)
          simp only [bounceOut, addLast, encBlocks, repQ] at h8
          have h8' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
              repP a (.r3 :: encBlocks [fibB (k' + 2) + 1, a - fibB (k' + 2)]
                (.r1 3 :: repCons (.r1 3) (fibB (k' + 3) - a - 1)
                  (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
            h8.cast_dst (by
              have h1a : fibB (k' + 2) + 2 + (a - fibB (k' + 2) - 2) = a := by omega
              have h2a : 2 + (a - fibB (k' + 2) - 2) = a - fibB (k' + 2) := by omega
              have hr2 : fibB (k' + 3) - a = (fibB (k' + 3) - a - 1) + 1 := by omega
              (conv => lhs; rw [h1a, h2a, hr2]); try rfl)
          have h9 := (sARB_01_20_step_to_00 a ha1 [fibB (k' + 2) + 1, a - fibB (k' + 2)]
            ⟨by omega, ⟨by omega, trivial⟩⟩ (repQ cL (revL msL []))
            (repCons (.r1 3) (fibB (k' + 3) - a - 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
              (conv => lhs; simp only [bounceOut, addLast, encBlocks]); try rfl)
          by_cases hlt_bk1m1 : a < fibB (k' + 3) - 1
          · have h9' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (a + 1) (.r3 :: encBlocks [fibB (k' + 2) + 1, a - fibB (k' + 2) + 1]
                  (.r1 3 :: repCons (.r1 3) (fibB (k' + 3) - a - 2)
                    (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
              h9.cast_dst (by
                have hr2 : fibB (k' + 3) - a - 1 = (fibB (k' + 3) - a - 2) + 1 := by omega
                (conv => lhs; rw [hr2]); try rfl)
            have h10 := (sARB_00_drain_r13 (a + 1) (by omega) [fibB (k' + 2) + 1,
              a - fibB (k' + 2) + 1]
              ⟨by omega, ⟨by omega, trivial⟩⟩ msL cL
              (repCons (.r1 3) (fibB (k' + 3) - a - 2) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst
                (by
                simp only [coreOut, addLast, encBlocks, hcat]
                have h1a : a + 1 - 1 + 1 = a + 1 := by omega
                rw [h1a])
            have h11 := (hub_drain_list (A_pre.sum + a - 1) A_pre hA_pre
              (repP (a + 1) (.r3 :: repP (fibB (k' + 2) + 1) (.r3
                :: repP (a - fibB (k' + 2) + 1 + 1)
                (.r3 :: repCons (.r1 3) (fibB (k' + 3) - a - 2) (.r1 2 :: .r3
                  :: baseT (k' + 1))))))).cast_dst (by
                  (conv => lhs; rw [encBlocks_snoc2]); try rfl)
            have h12 := (finish_hub_climb (k' + 1) (fibB (k' + 3) - a - 2)
              (2 * (A_pre.sum + a - 1) + A_pre.sum) (a - fibB (k' + 2) + 1 + 1)
              (A_pre ++ [a + 1, fibB (k' + 2) + 1])
              (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
                have hp : 2 * (A_pre.sum + a - 1) + A_pre.sum + (fibB (k' + 3) - a - 2) + 2 =
                    3 * A_pre.sum + fibB (k' + 3) + a - 2 := by omega
                have hc : a - fibB (k' + 2) + 1 + 1 + (fibB (k' + 3) - a - 2) - fibB (k' + 1)
                  = 2 := by omega
                rw [hp, hc])
            exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans
              (h6'.trans (h7.trans (h8'.trans
              (h9'.trans (h10.trans (h11.trans h12))))))))))).mono (by omega)
          · have haeq : a = fibB (k' + 3) - 1 := by omega
            subst haeq
            have h9' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (fibB (k' + 3)) (.r3 :: repP (fibB (k' + 2) + 1)
                  (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))) :=
              h9.cast_dst (by
                have h1a : fibB (k' + 3) - 1 + 1 = fibB (k' + 3) := by omega
                have h2a : fibB (k' + 3) - 1 - fibB (k' + 2) + 1 = fibB (k' + 1) + 2 := by omega
                have h3a : fibB (k' + 3) - (fibB (k' + 3) - 1) - 1 = 0 := by omega
                (conv => lhs; rw [h1a, h2a, h3a]); try rfl)
            let L0 := (0, 0) :: repQ cL (revL msL [])
            have h10 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 3)) L0
              (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 2)
                (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))))
            have h11 := BR.of_reachesIn (base_sARB_r3_clean (repQ (fibB (k' + 3)) L0)
              (repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 2)
                (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))))
            have h12 := sARB_sweep_encBlocks [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L0)
              (repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))
            have h13 := (sARB_r3_r12_wrap (fibB (k' + 1) + 2)
              (revL [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L0))
                (.r3 :: baseT (k' + 1))).cast_dst (by
                have hq : fibB (k' + 1) + 2 = fibB (k' + 1) + 1 + 1 := by omega
                rw [hq])
            have h14 := climbTk_pass (k' + 1) 0 1 (revL [fibB (k' + 2) + 1]
              ((2, 0) :: repQ (fibB (k' + 3)) L0))
            simp only [Nat.zero_add] at h14
            have h15 := (sARB_01_bounce_r13 (fibB (k' + 2) + 1)
              (repQ 1 (revL [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L0)))
                (baseTm1 (k' + 1))).cast_dst (by
                have hq : fibB (k' + 3) = (fibB (k' + 3) - 1) + 1 := by omega
                (conv => lhs; rw [baseT_succ_cons (k' + 1), hq]); try rfl)
            have h16 := sEL1_r1_4_sweep_revL_step [fibB (k' + 2) + 1] ⟨by omega, trivial⟩
              (fibB (k' + 3) - 1) 1 L0 (.r1 3 :: baseT (k' + 2))
            have h17 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 3) - 1) L0
              (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2)))))
            have h18 := (sEL1_00_drain_to_hub msL cL
              (repP (fibB (k' + 3) - 1) (.r3 :: repP (fibB (k' + 2) + 1)
                (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2)))))).cast_dst (by
                (conv => lhs; rw [hcat]); try rfl)
            have h19 := (hub_drain_list (A_pre.sum + (fibB (k' + 3) - 1) - 1) A_pre hA_pre
              (repP (fibB (k' + 3) - 1 + 1) (.r3 :: repP (fibB (k' + 2) + 1)
                (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2)))))).cast_dst (by
                (conv => lhs; rw [encBlocks_snoc2]); try rfl)
            have h20 := (era_hub_entry_16_p (2 * (A_pre.sum + (fibB (k' + 3) - 1) - 1) + A_pre.sum)
              (.r3 :: encBlocks (A_pre ++ [fibB (k' + 3) - 1 + 1, fibB (k' + 2) + 1])
                (repP 2 (.r1 3 :: baseT (k' + 2))))).cast_dst (by
                have hp : 2 * (A_pre.sum + (fibB (k' + 3) - 1) - 1) + A_pre.sum + 1 =
                    3 * A_pre.sum + fibB (k' + 3) + (fibB (k' + 3) - 1) - 2 := by omega
                rw [hp])
            exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans
              (h6'.trans (h7.trans (h8'.trans
              (h9'.trans (h10.trans (h11.trans (h12.trans (h13.trans
                (h14.trans (h15.trans (h16.trans
                (h17.trans (h18.trans (h19.trans h20))))))))))))))))))).mono (by omega)

theorem bounce_M1Z_cons (k' a0 : Nat) (A_rest : List Nat) (hA : AllPos A_rest) (a : Nat) (ha : 1 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []),
        repP 1 (repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))
      (.sARB, [], repP (a0 + fibB (k' + 1) + 3)
        (.r3 :: encBlocks (A_rest ++ [a]) (repP 2 (.r1 3 :: baseT (k' + 2))))) := by
  have h1 := sARB_01_bounce_r13 0 (repQ a (revL A_rest ((2, 0) :: repQ a0 [])))
    (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
  simp only [repCons] at h1
  have h2 := (sEL1_r1_4_sweep_chain_H A_rest hA a0 a
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3
      :: baseT (k' + 1)))).cast_dst (by
      have ha_eq : a + 1 = (a - 1) + 2 := by omega
      rw [ha_eq])
  have h3 := (hub_r1_2_step2_r13 a0 (a - 1) A_rest hA
    (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
      have hcat : A_rest ++ [a - 1 + 1, 2] = (A_rest ++ [a]) ++ [2] := by
        have : a - 1 + 1 = a := by omega
        simp [this]
      (conv => lhs; rw [hcat, encBlocks_append]); try rfl)
  have h4 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (a0 + 1) 2 (A_rest ++ [a])
    (allPos_append hA ⟨ha, trivial⟩) (by omega)).cast_dst (by
      have hp : a0 + 1 + fibB (k' + 1) + 2 = a0 + fibB (k' + 1) + 3 := by omega
      have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
      rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

private theorem fibB_k4_ge (k' : Nat) : 11 ≤ fibB (k' + 4) := by
  have h2 := fibB_ge_three (k' + 2) (by omega)
  have h1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have h3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  have h4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  omega

private theorem fibB_k3_ge (k' : Nat) : 6 ≤ fibB (k' + 3) := by
  have h2 := fibB_ge_three (k' + 2) (by omega)
  have h1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have h3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  omega

def tailM3_m1 (k' : Nat) : BaseR :=
  repCons (.r1 3) (fibB (k' + 3))
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))

theorem bounce_M2_eq (k' : Nat) (A : List Nat) (hA : AllPos A) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [fibB (k' + 4) - 1]) (.r3 :: tailM2_m1 k'))
      (.sARB, [], repP (4 * A.sum + 4 * fibB (k' + 4) + fibB (k' + 2) - 8)
        (.r3 :: encBlocks (((2 * A.sum + fibB (k' + 4) - 3) :: (A.sum + fibB (k' + 4) - 2) :: A)
          ++ [2 * fibB (k' + 4)])
          (repP (fibB (k' + 1) + 5) (.r1 3 :: baseT (k' + 1))))) := by
  have h4 := fibB_k4_ge k'
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A.sum + fibB (k' + 4) - 2) A
  have hH : A.sum + (fibB (k' + 4) - 1) - 1 = A.sum + fibB (k' + 4) - 2 := by omega
  have h1 := (eatStream_nonempty A hA (fibB (k' + 4) - 1) (by omega) (.r3 :: tailM2_m1 k')).cast_dst
    (by
    have hq : fibB (k' + 4) - 1 = (fibB (k' + 4) - 1) + 0 := by omega
    (conv => lhs; rw [hH, hrev]; dsimp only [tailM2_m1]; rw [hq]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 4) - 1) 1 (by omega) [] trivial 0 0
    ((2, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repQ, repCons] at h2
  have h2' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      repP (2 * fibB (k' + 4) - 1) (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3
        :: tailTk_m3 k')) :=
    h2.cast_dst (by
      have ha : 1 + 2 * (fibB (k' + 4) - 1) = 2 * fibB (k' + 4) - 1 := by omega
      (conv => lhs; rw [ha, baseT_split_three k']); try rfl)
  have h3 := (m2_m3_eq_turn_nil (2 * fibB (k' + 4) - 1) (repQ cL (revL msL []))
    (tailTk_m3 k')).cast_dst (by
    have ha : 2 * fibB (k' + 4) - 1 + 1 = 2 * fibB (k' + 4) := by omega
    rw [ha])
  have h4' := BR.of_reachesIn (sEL1_00_r1_4 (repQ (2 * fibB (k' + 4))
    ((0, 0) :: repQ cL (revL msL [])))
    (repP 5 (.r3 :: tailTk_m3 k')))
  have h5 := sARA_sweep_Q (2 * fibB (k' + 4)) ((0, 0) :: repQ cL (revL msL []))
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  have h6 := (sARA_00_flush msL cL (repP (2 * fibB (k' + 4)) (.r2 :: .r1 2
    :: repP 5 (.r3 :: tailTk_m3 k')))).cast_dst (by
    (conv => lhs; rw [encStream_eq_noEnd, hcat]); try rfl)
  have h7 := (m2_m3_eq_pass2_r12 k' (A.sum + fibB (k' + 4) - 2) (2 * fibB (k' + 4)) (by omega) (by
    omega) A hA).cast_dst (by
    have hp : 2 * (A.sum + fibB (k' + 4) - 2 + A.sum) + 2 * fibB (k' + 4) + fibB (k' + 2) - 4 =
        4 * A.sum + 4 * fibB (k' + 4) + fibB (k' + 2) - 8 := by omega
    have hh : A.sum + fibB (k' + 4) - 2 + A.sum - 1 = 2 * A.sum + fibB (k' + 4) - 3 := by omega
    rw [hp, hh])
  exact (h1.trans (h2'.trans (h3.trans (h4'.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem bounce_M2_halt_x1 (k' : Nat) (A_pre : List Nat) (hA_pre : AllPos A_pre) (a : Nat)
    (ha : fibB (k' + 4) ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM2_m1 k'))
      (.sARA, (0, 1) :: repQ (a - fibB (k' + 4)) (revL A_pre ((2, 0)
        :: repQ (A_pre.sum + a - 1) [])),
        repP (fibB (k' + 4)) (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 4))
          (repP 6 (.r3 :: tailTk_m3 k')))) := by
  have h4 := fibB_k4_ge k'
  let L_under := revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) [])
  have hr : tailM2_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 4) - 2)
    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)) := by
    unfold tailM2_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a (by omega)
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 4) - 2)
      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      (conv => lhs; rw [repQ_pos (by omega)]); try rfl)
  have h2 := (BR.of_reachesIn (x1_entry (repQ (a - 1) L_under)
    (repCons (.r1 3) (fibB (k' + 4) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2))))).cast_dst (by
      have hq : a - 1 = (fibB (k' + 4) - 2) + (a - fibB (k' + 4) + 1) := by omega
      have hr2 : fibB (k' + 4) - 2 = (fibB (k' + 4) - 2) + 0 := by omega
      (conv => lhs; rw [hq]; rw [hr2]); try rfl)
  have h3 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 4) - 2) 1 (by omega) [2] trivial
    (a - fibB (k' + 4) + 1) 0 L_under (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h3
  have h3' : BR 0 _ (.sARB, (0, 1) :: repQ (a - fibB (k' + 4) + 1) L_under,
      repP ((fibB (k' + 4) - 2) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 4))
        (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
    h3.cast_dst (by
      have h1a : 1 + (fibB (k' + 4) - 2) = (fibB (k' + 4) - 2) + 1 := by omega
      have h2a : 2 + (fibB (k' + 4) - 2) = fibB (k' + 4) := by omega
      (conv => lhs; rw [h1a, h2a]); try rfl)
  have h4' := (subhub_r12_step1_cons (fibB (k' + 4) - 2) (fibB (k' + 4)) [] trivial
    ((0, 1) :: repQ (a - fibB (k' + 4) + 1) L_under) (.r1 2 :: .r3 :: baseT (k' + 2))).cast_dst (by
      rfl)
  have h5 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 4)) L_under) (fibB (k' + 4) - 2)
    (.r3 :: repP (fibB (k' + 4) + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      have h1a : fibB (k' + 4) - 2 + 2 = fibB (k' + 4) := by omega
      change _ = (Mode.sARB, (0, 1) :: repQ (a - fibB (k' + 4)) L_under,
        encBlocks [fibB (k' + 4)] (repP (fibB (k' + 4) + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3
          :: .r1 3 :: .r1 3 :: tailTk_m3 k')))
      (conv => lhs; rw [baseT_split_three k', h1a]); try rfl)
  have h6 := m2_m3_halt_turn [fibB (k' + 4)] (fibB (k' + 4)) ((0, 1)
    :: repQ (a - fibB (k' + 4)) L_under) (tailTk_m3 k')
  simp only [revL] at h6
  have h7 := BR.of_reachesIn (sEL1_00_r1_4
    (repQ (fibB (k' + 4)) ((2, 0) :: repQ (fibB (k' + 4)) ((0, 1)
      :: repQ (a - fibB (k' + 4)) L_under)))
    (repP 5 (.r3 :: tailTk_m3 k')))
  have h8 := sARA_sweep_Q (fibB (k' + 4)) ((2, 0) :: repQ (fibB (k' + 4))
    ((0, 1) :: repQ (a - fibB (k' + 4)) L_under))
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  have h9 := sARA_20_r2_r12 (fibB (k' + 4)) (repQ (fibB (k' + 4))
    ((0, 1) :: repQ (a - fibB (k' + 4)) L_under))
    (repP 5 (.r3 :: tailTk_m3 k'))
  have h10 := sARA_sweep_Q (fibB (k' + 4)) ((0, 1) :: repQ (a - fibB (k' + 4)) L_under)
    (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 4)) (repP 6 (.r3 :: tailTk_m3 k')))
  exact (h1.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans
    (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)

theorem bounce_M2Z_cons (k' a0 : Nat) (A_rest : List Nat) (hA : AllPos A_rest) (a : Nat) (ha : 1 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []), repP 1
      (.r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
      (.sARB, [], repP (2 * a0 + A_rest.sum + a + fibB (k' + 2) + 1)
        (.r3 :: encBlocks (A_rest ++ [a]) (repP (fibB (k' + 1) + 5)
          (.r1 3 :: baseT (k' + 1))))) := by
  have h1 := sARB_01_bounce_r13 0 (repQ a (revL A_rest ((2, 0) :: repQ a0 [])))
    (.r1 2 :: .r3 :: baseT (k' + 2))
  simp only [repCons] at h1
  have h2 := sEL1_r1_4_sweep_chain_H A_rest hA a0 a (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2))
  have h3 := m2_m3_hub_finish k' a0 a A_rest hA ha
  exact (h1.trans (h2.trans h3)).mono (by omega)

private theorem bounce_M3_cross_mid (k' : Nat) (A : List Nat) (hA : AllPos A) (x : Nat)
    (hx : fibB (k' + 4) ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM3_m1 k'))
      (.sARB, (0, 1) :: repQ (x - fibB (k' + 4)) (revL A ((2, 0) :: repQ (A.sum + x - 2) [])),
        repP (fibB (k' + 4) + fibB (k' + 3)) (.r3 :: repP (fibB (k' + 2) + 1)
          (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have h3 := fibB_k3_ge k'
  have h4 := fibB_k4_ge k'
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  let L_under := revL A ((2, 0) :: repQ (A.sum + x - 2) [])
  have hH : A.sum + (x - 1) - 1 = A.sum + x - 2 := by omega
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM3_m1 k')).cast_dst (by
    have hq : x - 1 = fibB (k' + 3) + (x - 1 - fibB (k' + 3)) := by omega
    have hr : fibB (k' + 3) = fibB (k' + 3) + 0 := by omega
    (conv => lhs; rw [hH, hq]; dsimp only [tailM3_m1]; rw [hr]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 3)) 1 (by omega) [] trivial
    (x - 1 - fibB (k' + 3)) 0 L_under
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2))))).mono (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repCons] at h2
  have h3' := (subhub_r12_step1_nil (1 + 2 * fibB (k' + 3))
    ((0, 1) :: repQ (x - 1 - fibB (k' + 3)) L_under)
    (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst
      (by
      have hq : x - 1 - fibB (k' + 3) = (x - fibB (k' + 3) - 2) + 1 := by omega
      have ha : 1 + 2 * fibB (k' + 3) = 2 * fibB (k' + 3) + 1 := by omega
      (conv => lhs; rw [hq, ha]); try rfl)
  have h4' := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 3) - 2) L_under)
    (2 * fibB (k' + 3) + 1) (.r1 2 :: .r3 :: repCons (.r1 3) (fibB (k' + 2))
      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      change _ = (Mode.sARB, (0, 1) :: repQ (x - fibB (k' + 3) - 2) L_under,
        repP (2 * fibB (k' + 3) + 3) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))
      (conv => lhs; rw [repCons_pos (.r1 3) (by have := fibB_ge_three (k' + 2) (by omega); omega)]);
        try rfl)
  have h5 := (subhub_r12_step2_nil (2 * fibB (k' + 3) + 1)
    ((0, 1) :: repQ (x - fibB (k' + 3) - 2) L_under)
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))).cast_dst (by
      have hq : x - fibB (k' + 3) - 2 = (x - fibB (k' + 3) - 3) + 1 := by omega
      (conv => lhs; rw [hq]); try rfl)
  have h6 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 3) - 3) L_under) (2 * fibB (k' + 3) + 1)
    (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
      have hq : x - fibB (k' + 3) - 3 = (fibB (k' + 2) - 1) + (x - fibB (k' + 4)) := by omega
      have hr : fibB (k' + 2) - 1 = (fibB (k' + 2) - 1) + 0 := by omega
      change _ = (Mode.sARB, (0, 1) :: repQ ((fibB (k' + 2) - 1) + (x - fibB (k' + 4))) L_under,
        repP (2 * fibB (k' + 3) + 3) (.r3 :: encBlocks [2] (repCons (.r1 3)
          ((fibB (k' + 2) - 1) + 0)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))
      conv => lhs; rw [hq]
      simp only [encBlocks, ← hr]; try rfl)
  have h7 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 1) (2 * fibB (k' + 3) + 3) (by
    omega) [2] trivial
    (x - fibB (k' + 4)) 0 L_under (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h7
  have h7' : BR 0 _ (.sARB, (0, 1) :: repQ (x - fibB (k' + 4)) L_under,
      repP (fibB (k' + 4) + fibB (k' + 3)) (.r3 :: repP (fibB (k' + 2) + 1)
        (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
    h7.cast_dst (by
      have h1a : 2 * fibB (k' + 3) + 3 + (fibB (k' + 2) - 1) = fibB (k' + 4) + fibB (k' + 3) := by
        omega
      have h2a : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
      rw [h1a, h2a])
  exact (h1.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans h7')))))).mono (by omega)

theorem bounce_M3_halt_gt (k' : Nat) (A : List Nat) (hA : AllPos A) (x : Nat)
    (hx : fibB (k' + 4) + 1 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM3_m1 k'))
      (.sARA, (0, 1) :: repQ (x - fibB (k' + 4) - 1) (revL A ((2, 0) :: repQ (A.sum + x - 2) [])),
        repP (fibB (k' + 4) + fibB (k' + 3) + 1)
          (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 2) + 1) (repP 6
            (.r3 :: tailTk_m3 k')))) := by
  have h4 := fibB_k4_ge k'
  let L_under := revL A ((2, 0) :: repQ (A.sum + x - 2) [])
  have h1 := (bounce_M3_cross_mid k' A hA x (by omega)).cast_dst (by
    have hq : x - fibB (k' + 4) = (x - fibB (k' + 4) - 1) + 1 := by omega
    have ha : fibB (k' + 4) + fibB (k' + 3) = (fibB (k' + 4) + fibB (k' + 3) - 1) + 1 := by omega
    change _ = (Mode.sARB, (0, 1) :: repQ ((x - fibB (k' + 4) - 1) + 1) L_under,
      repP ((fibB (k' + 4) + fibB (k' + 3) - 1) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 1)
        (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))
    simp only [encBlocks, ← hq, ← ha]; try rfl)
  have h2 := subhub_r12_step1_cons (fibB (k' + 4) + fibB (k' + 3) - 1) (fibB (k' + 2) + 1)
    [] trivial
    ((0, 1) :: repQ ((x - fibB (k' + 4) - 1) + 1) L_under) (.r1 2 :: .r3 :: baseT (k' + 2))
  have h3 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 4) - 1) L_under)
    (fibB (k' + 4) + fibB (k' + 3) - 1) (.r3 :: repP (fibB (k' + 2) + 2)
      (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      have ha : fibB (k' + 4) + fibB (k' + 3) - 1 + 2 = fibB (k' + 4) + fibB (k' + 3) + 1 := by
        omega
      change _ = (Mode.sARB, (0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under,
        encBlocks [fibB (k' + 4) + fibB (k' + 3) + 1] (repP (fibB (k' + 2) + 2)
          (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: tailTk_m3 k')))
      (conv => lhs; rw [baseT_split_three k', ha]); try rfl)
  have h4' := m2_m3_halt_turn [fibB (k' + 4) + fibB (k' + 3) + 1] (fibB (k' + 2) + 1)
    ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under) (tailTk_m3 k')
  simp only [revL] at h4'
  have h5 := BR.of_reachesIn (sEL1_00_r1_4
    (repQ (fibB (k' + 2) + 1) ((2, 0) :: repQ (fibB (k' + 4) + fibB (k' + 3) + 1)
      ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under))) (repP 5 (.r3 :: tailTk_m3 k')))
  have h6 := sARA_sweep_Q (fibB (k' + 2) + 1)
    ((2, 0) :: repQ (fibB (k' + 4) + fibB (k' + 3) + 1) ((0, 1) :: repQ
      (x - fibB (k' + 4) - 1) L_under))
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  have h7 := sARA_20_r2_r12 (fibB (k' + 2) + 1)
    (repQ (fibB (k' + 4) + fibB (k' + 3) + 1) ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under))
    (repP 5 (.r3 :: tailTk_m3 k'))
  have h8 := sARA_sweep_Q (fibB (k' + 4) + fibB (k' + 3) + 1) ((0, 1)
    :: repQ (x - fibB (k' + 4) - 1) L_under)
    (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 2) + 1) (repP 6 (.r3 :: tailTk_m3 k')))
  exact (h1.trans (h2.trans (h3.trans (h4'.trans (h5.trans (h6.trans (h7.trans h8))))))).mono (by
    omega)

theorem bounce_M3_mid (k' : Nat) (A : List Nat) (hA : AllPos A) (x : Nat)
    (hx1 : 2 ≤ x) (hx2 : x ≤ fibB (k' + 4) - 1) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM3_m1 k'))
      (.sARB, [], repP (7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * x - 9)
        (.r3 :: encBlocks (A ++ [fibB (k' + 3) + 1 + x, fibB (k' + 2) + 1])
          (repP (fibB (k' + 1) + 5) (.r1 3 :: baseT (k' + 1))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have h3 := fibB_k3_ge k'
  have h4 := fibB_k4_ge k'
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A.sum + (x - 1) - 1) A
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM3_m1 k')).cast_dst (by
    rw [hrev])
  by_cases hlt1 : x < fibB (k' + 3)
  · have h1' : BR 100 _ (.sARB, (0, 1) :: repQ ((x - 1) + 0) ((2, 0) :: repQ cL (revL msL [])),
        repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) ((x - 1) + (fibB (k' + 3) - x + 1))
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))))) :=
      h1.cast_dst (by
        have hq : x - 1 = (x - 1) + 0 := by omega
        have hr : fibB (k' + 3) = (x - 1) + (fibB (k' + 3) - x + 1) := by omega
        (conv => lhs; rw [hq]; dsimp only [tailM3_m1]; rw [hr]); try rfl)
    have h2 := (BR.of_reachesIn (subhub_multi_bounce (x - 1) 1 (by
      omega) [] trivial 0 (fibB (k' + 3) - x + 1)
      ((2, 0) :: repQ cL (revL msL []))
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2))))).mono (Nat.zero_le _)
    simp only [bounceOut, encBlocks, repQ] at h2
    have h2' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
        repP (2 * x - 1) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 3) - x)
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))))) :=
      h2.cast_dst (by
        have ha : 1 + 2 * (x - 1) = 2 * x - 1 := by omega
        have hr : fibB (k' + 3) - x + 1 = (fibB (k' + 3) - x) + 1 := by omega
        (conv => lhs; rw [ha, hr]); try rfl)
    have h3' := (sARB_01_20_step_to_00 (2 * x - 1) (by omega) [] trivial (repQ cL (revL msL []))
      (repCons (.r1 3) (fibB (k' + 3) - x) (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
        simp only [bounceOut, encBlocks]
        have ha : 2 * x - 1 + 2 * 1 = 2 * x + 1 := by omega
        have hr : fibB (k' + 3) - x = (fibB (k' + 3) - x - 1) + 1 := by omega
        (conv => lhs; rw [ha, hr]); try rfl)
    have h4' := (sARB_00_drain_r13 (2 * x + 1) (by omega) [] trivial msL cL
      (repCons (.r1 3) (fibB (k' + 3) - x - 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
        (conv => lhs; simp only [coreOut, encBlocks, hcat]); try rfl)
    have h5 := (hub_drain_list (A.sum + (x - 1) - 1) A hA
      (repP (2 * x + 2) (.r3 :: repCons (.r1 3) (fibB (k' + 3) - x - 1)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))))).cast_dst (by (conv => lhs; rw [encBlocks_snoc]); try rfl)
    have h6 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 3) + x - 5)
        (.r3 :: encBlocks (A ++ [(fibB (k' + 3) + x) + 1])
          (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2))))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 3) - x - 1)
        (2 * (A.sum + (x - 1) - 1) + A.sum)
        (A ++ [2 * x + 2]) (validMids_append_one (2 * x + 2) hA)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))).mono (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 3) - x - 1) =
              3 * A.sum + fibB (k' + 3) + x - 5 := by omega
          have hl : 2 * x + 2 + (fibB (k' + 3) - x - 1) = fibB (k' + 3) + x + 1 := by omega
          (conv => lhs; rw [hp, hl]); try rfl)
    have h7 := (hub_r1_2_step1 (3 * A.sum + fibB (k' + 3) + x - 5) (fibB (k' + 3) + x) A hA
      (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst
        (by
        (conv => lhs; rw [repCons_pos (.r1 3) (by
          have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
    have h8 := (hub_r1_2_step2_r13 (3 * A.sum + fibB (k' + 3) + x - 5 + 1) (fibB (k' + 3) + x) A hA
      (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2)))).cast_dst (by
        have hcat2 : A ++ [fibB (k' + 3) + x + 1, 2] = (A ++ [fibB (k' + 3) + 1 + x]) ++ [2] := by
          have : fibB (k' + 3) + x + 1 = fibB (k' + 3) + 1 + x := by omega
          simp [this]
        rw [hcat2])
    have h9 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4) + x - 6)
        (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + x]) ++ [fibB (k' + 2) + 1])
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1) (3 * A.sum + fibB (k' + 3) + x - 5 + 1
        + 1)
        ((A ++ [fibB (k' + 3) + 1 + x]) ++ [2]) (validMids_append_one 2
          (allPos_append hA ⟨by omega, trivial⟩))
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 3 * A.sum + fibB (k' + 3) + x - 5 + 1 + 1 + (fibB (k' + 2) - 1) =
              3 * A.sum + fibB (k' + 4) + x - 6 := by omega
          have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
          rw [hp, hl])
    have h10 := (hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + x - 6) (fibB (k' + 2))
      (A ++ [fibB (k' + 3) + 1 + x]) (allPos_append hA ⟨by omega, trivial⟩)
        (.r1 2 :: .r3 :: baseT (k' + 2))).cast_dst (by rfl)
    have h11 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + x - 6 + 1) (fibB (k' + 2) + 1)
      (A ++ [fibB (k' + 3) + 1 + x]) (allPos_append hA ⟨by omega, trivial⟩) (by omega)).cast_dst (by
        have hp : 2 * (3 * A.sum + fibB (k' + 4) + x - 6 + 1) + (A ++ [fibB (k' + 3) + 1 + x]).sum +
            (fibB (k' + 2) + 1) + fibB (k' + 2) + 1 =
            7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * x - 9 := by
          simp only [raw_sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
        have hcat2 : (A ++ [fibB (k' + 3) + 1 + x]) ++ [fibB (k' + 2) + 1] =
            A ++ [fibB (k' + 3) + 1 + x, fibB (k' + 2) + 1] := by simp
        rw [hp, hcat2])
    exact (h1'.trans (h2'.trans (h3'.trans (h4'.trans (h5.trans (h6.trans (h7.trans (h8.trans
      (h9.trans (h10.trans h11)))))))))).mono (by omega)
  · by_cases heq1 : x = fibB (k' + 3)
    · subst heq1
      have h1' : BR 100 _ (.sARB, (0, 1) :: repQ ((fibB (k' + 3) - 1) + 0)
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) ((fibB (k' + 3) - 1) + 1)
            (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))))) :=
        h1.cast_dst (by
          have hq : fibB (k' + 3) - 1 = (fibB (k' + 3) - 1) + 0 := by omega
          have hr : fibB (k' + 3) = (fibB (k' + 3) - 1) + 1 := by omega
          (conv => lhs; rw [hq]; dsimp only [tailM3_m1]; rw [hr]); try rfl)
      have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 3) - 1) 1 (by
        omega) [] trivial 0 1
        ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))).mono (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repQ, repCons] at h2
      have h3' := (sARB_01_20_step_to_00 (1 + 2 * (fibB (k' + 3) - 1)) (by
        omega) [] trivial (repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))).cast_dst (by
          simp only [bounceOut, encBlocks]
          have ha : 1 + 2 * (fibB (k' + 3) - 1) + 2 * 1 = 2 * fibB (k' + 3) + 1 := by omega
          rw [ha])
      have h4' := (subhub_r12_step1_nil (2 * fibB (k' + 3) + 1) ((0, 0) :: repQ cL (revL msL []))
        (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))).cast_dst (by
          (conv => lhs; rw [repCons_pos (.r1 3) (by
            have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
      have h5 := (sEL1_00_drain_to_hub msL cL (repP (2 * fibB (k' + 3) + 1)
        (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
          (conv => lhs; rw [hcat]); try rfl)
      have h6 := hub_drain_list (A.sum + (fibB (k' + 3) - 1) - 1) A hA
        (repP (2 * fibB (k' + 3) + 2) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))
      have h7 := (hub_r1_2_step2_r13 (2 * (A.sum + (fibB (k' + 3) - 1) - 1) + A.sum)
        (2 * fibB (k' + 3)) A hA
        (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))).cast_dst (by
          have hcat2 : A ++ [2 * fibB (k' + 3) + 1, 2] = (A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)])
            ++ [2] := by
            have : 2 * fibB (k' + 3) + 1 = fibB (k' + 3) + 1 + fibB (k' + 3) := by omega
            simp [this]
          rw [hcat2])
      have h8 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4) + fibB (k' + 3) - 6)
          (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]) ++ [fibB (k' + 2) + 1])
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
        ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1)
          (2 * (A.sum + (fibB (k' + 3) - 1) - 1) + A.sum + 1)
          ((A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]) ++ [2])
          (validMids_append_one 2 (allPos_append hA ⟨by omega, trivial⟩))
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
            rw [bounceOut_append_single]
            have hp : 2 * (A.sum + (fibB (k' + 3) - 1) - 1) + A.sum + 1 + (fibB (k' + 2) - 1) =
                3 * A.sum + fibB (k' + 4) + fibB (k' + 3) - 6 := by omega
            have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
            rw [hp, hl])
      have h9 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + fibB (k' + 3) - 6) (fibB (k' + 2))
        (A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]) (allPos_append hA ⟨by omega, trivial⟩)
          (.r1 2 :: .r3 :: baseT (k' + 2))
      have h10 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + fibB (k' + 3) - 6 + 1)
        (fibB (k' + 2) + 1)
        (A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]) (allPos_append hA ⟨by omega, trivial⟩) (by
          omega)).cast_dst (by
          have hp : 2 * (3 * A.sum + fibB (k' + 4) + fibB (k' + 3) - 6 + 1) +
              (A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]).sum + (fibB (k' + 2) + 1) + fibB (k' + 2)
                + 1 =
              7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * fibB (k' + 3) - 9 := by
            simp only [raw_sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
          have hcat2 : (A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]) ++ [fibB (k' + 2) + 1] =
              A ++ [fibB (k' + 3) + 1 + fibB (k' + 3), fibB (k' + 2) + 1] := by simp
          rw [hp, hcat2])
      exact (h1'.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans
        (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)
    · 
      have h1' : BR 100 _ (.sARB, (0, 1) :: repQ (fibB (k' + 3) + (x - 1 - fibB (k' + 3)))
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) (fibB (k' + 3) + 0)
            (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))))) :=
        h1.cast_dst (by
          have hq : x - 1 = fibB (k' + 3) + (x - 1 - fibB (k' + 3)) := by omega
          have hr : fibB (k' + 3) = fibB (k' + 3) + 0 := by omega
          (conv => lhs; rw [hq]; dsimp only [tailM3_m1]; rw [hr]); try rfl)
      have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 3)) 1 (by omega) [] trivial
        (x - 1 - fibB (k' + 3)) 0 ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))).mono (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repCons] at h2
      by_cases heq2 : x = fibB (k' + 3) + 1
      · subst heq2
        simp only [Nat.add_sub_cancel, Nat.sub_self, repQ] at h1' h2
        have h3' := (subhub_r12_step1_nil (1 + 2 * fibB (k' + 3))
          ((0, 1) :: (2, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))).cast_dst (by
            have ha : 1 + 2 * fibB (k' + 3) = 2 * fibB (k' + 3) + 1 := by omega
            (conv => lhs; rw [ha, repCons_pos (.r1 3) (by
              have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
        have h4' := sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (2 * fibB (k' + 3) + 1)
          (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
        have h5 := subhub_r12_step2_nil (2 * fibB (k' + 3) + 1) ((0, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
        have h6 := (sEL1_00_drain_to_hub msL cL (repP (2 * fibB (k' + 3) + 1)
          (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))).cast_dst (by
            (conv => lhs; rw [hcat]); try rfl)
        have h7 := (hub_drain_list (A.sum + fibB (k' + 3) - 1) A hA
          (repP (2 * fibB (k' + 3) + 2) (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))).cast_dst (by
              have hcat2 : encBlocks A (repP (2 * fibB (k' + 3) + 2) (.r3 :: repP 2 (.r3 ::
                  repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                    :: baseT (k' + 2))))) =
                  encBlocks ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]) ++ [2])
                    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                      :: baseT (k' + 2))) := by
                have : 2 * fibB (k' + 3) + 2 = fibB (k' + 3) + 1 + (fibB (k' + 3) + 1) := by omega
                rw [encBlocks_append, encBlocks_append, this]; rfl
              rw [hcat2])
        have h8 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4)
          + (fibB (k' + 3) + 1) - 6)
            (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)])
              ++ [fibB (k' + 2) + 1])
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
          ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1)
            (2 * (A.sum + fibB (k' + 3) - 1) + A.sum)
            ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]) ++ [2])
            (validMids_append_one 2 (allPos_append hA ⟨by omega, trivial⟩))
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
              rw [bounceOut_append_single]
              have hp : 2 * (A.sum + fibB (k' + 3) - 1) + A.sum + (fibB (k' + 2) - 1) =
                  3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 6 := by omega
              have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
              rw [hp, hl])
        have h9 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 6)
          (fibB (k' + 2))
          (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]) (allPos_append hA ⟨by omega, trivial⟩)
            (.r1 2 :: .r3 :: baseT (k' + 2))
        have h10 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 6 + 1)
          (fibB (k' + 2) + 1)
          (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]) (allPos_append hA ⟨by omega, trivial⟩)
            (by omega)).cast_dst (by
            have hp : 2 * (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 6 + 1) +
                (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]).sum + (fibB (k' + 2) + 1)
                  + fibB (k' + 2) + 1 =
                7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * (fibB (k' + 3) + 1) - 9 := by
              simp only [raw_sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
            have hcat2 : (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]) ++ [fibB (k' + 2) + 1] =
                A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1), fibB (k' + 2) + 1] := by simp
            rw [hp, hcat2])
        exact (h1'.trans (h2.trans (h3'.trans (h4'.trans (h5.trans
          (h6.trans (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)
      · 
        have h3' := (subhub_r12_step1_nil (1 + 2 * fibB (k' + 3))
          ((0, 1) :: repQ (x - 1 - fibB (k' + 3)) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))).cast_dst (by
            have hq : x - 1 - fibB (k' + 3) = (x - fibB (k' + 3) - 2) + 1 := by omega
            have ha : 1 + 2 * fibB (k' + 3) = 2 * fibB (k' + 3) + 1 := by omega
            (conv => lhs; rw [hq, ha, repCons_pos (.r1 3) (by
              have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
        have h4' := era_subhub_reflect_47_p (repQ (x - fibB (k' + 3) - 2)
          ((2, 0) :: repQ cL (revL msL []))) (2 * fibB (k' + 3) + 1)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
        have h5 := subhub_r12_step2_nil (2 * fibB (k' + 3) + 1)
          ((0, 1) :: repQ (x - fibB (k' + 3) - 2) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
        by_cases heq3 : x = fibB (k' + 3) + 2
        · subst heq3
          simp only [Nat.add_sub_cancel_left, Nat.sub_self, repQ] at h3' h4' h5
          have h6 := (sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (2 * fibB (k' + 3) + 1)
            (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
                change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
                  repP (2 * fibB (k' + 3) + 3) (.r3 :: encBlocks [2]
                    (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 2)
                    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))
                (conv => lhs; rw [repCons_pos (.r1 3) (by
                  have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
          have h7 := (sARB_00_drain_r13 (2 * fibB (k' + 3) + 3) (by
            omega) [2] ⟨by omega, trivial⟩ msL cL
            (repCons (.r1 3) (fibB (k' + 2) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))).cast_dst (by
              (conv => lhs; simp only [coreOut, addLast, encBlocks, hcat]); try rfl)
          have h8 := (hub_drain_list (A.sum + (fibB (k' + 3) + 2 - 1) - 1) A hA
            (repP (2 * fibB (k' + 3) + 3) (.r3 :: repP 3 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 2)
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))).cast_dst (by
                have hcat2 : encBlocks A (repP (2 * fibB (k' + 3) + 3) (.r3 :: repP 3 (.r3 ::
                    repCons (.r1 3) (fibB (k' + 2) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                      :: baseT (k' + 2))))) =
                    encBlocks ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]) ++ [3])
                      (repCons (.r1 3) (fibB (k' + 2) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                        :: baseT (k' + 2))) := by
                  have : 2 * fibB (k' + 3) + 3 = fibB (k' + 3) + 1 + (fibB (k' + 3) + 2) := by omega
                  rw [encBlocks_append, encBlocks_append, this]; rfl
                rw [hcat2])
          have h9 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4)
            + (fibB (k' + 3) + 2) - 6)
              (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)])
                ++ [fibB (k' + 2) + 1])
                (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
            ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 2)
              (2 * (A.sum + (fibB (k' + 3) + 2 - 1) - 1) + A.sum)
              ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]) ++ [3])
              (validMids_append_one 3 (allPos_append hA ⟨by omega, trivial⟩))
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst
                (by
                rw [bounceOut_append_single]
                have hp : 2 * (A.sum + (fibB (k' + 3) + 2 - 1) - 1) + A.sum + (fibB (k' + 2) - 2) =
                    3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 2) - 6 := by omega
                have hl : 3 + (fibB (k' + 2) - 2) = fibB (k' + 2) + 1 := by omega
                rw [hp, hl])
          have h10 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 2) - 6)
            (fibB (k' + 2))
            (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]) (allPos_append hA ⟨by omega, trivial⟩)
              (.r1 2 :: .r3 :: baseT (k' + 2))
          have h11 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 2) - 6 + 1)
            (fibB (k' + 2) + 1)
            (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]) (allPos_append hA ⟨by omega, trivial⟩)
              (by omega)).cast_dst (by
              have hp : 2 * (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 2) - 6 + 1) +
                  (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]).sum + (fibB (k' + 2) + 1)
                    + fibB (k' + 2) + 1 =
                  7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * (fibB (k' + 3) + 2) - 9 := by
                simp only [raw_sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
              have hcat2 : (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]) ++ [fibB (k' + 2) + 1] =
                  A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2), fibB (k' + 2) + 1] := by simp
              rw [hp, hcat2])
          exact (h1'.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans (h7.trans (h8.trans
            (h9.trans (h10.trans h11)))))))))).mono (by omega)
        · 
          have h5' : BR 40 _ (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: repQ (x - fibB (k' + 3) - 3)
            ((2, 0) :: repQ cL (revL msL [])),
              .r1 4 :: repP (2 * fibB (k' + 3) + 1) (.r3 :: repP 2
                (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
                (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
            h5.cast_dst (by
              have hq : x - fibB (k' + 3) - 2 = (x - fibB (k' + 3) - 3) + 1 := by omega
              (conv => lhs; rw [hq]); try rfl)
          have h6 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 3) - 3)
            ((2, 0) :: repQ cL (revL msL []))) (2 * fibB (k' + 3) + 1)
              (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
              have hq : x - fibB (k' + 3) - 3 = (x - fibB (k' + 3) - 3) + 0 := by omega
              have hr : fibB (k' + 2) - 1 = (x - fibB (k' + 3) - 3) + (fibB (k' + 4) - x) := by
                omega
              change _ = (Mode.sARB, (0, 1) :: repQ ((x - fibB (k' + 3) - 3) + 0)
                ((2, 0) :: repQ cL (revL msL [])),
                repP (2 * fibB (k' + 3) + 3) (.r3 :: encBlocks [2]
                  (repCons (.r1 3) ((x - fibB (k' + 3) - 3) + (fibB (k' + 4) - x))
                  (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))
              simp only [encBlocks, ← hq, ← hr]; try rfl)
          have h7 := (BR.of_reachesIn (subhub_multi_bounce (x - fibB (k' + 3) - 3)
            (2 * fibB (k' + 3) + 3) (by omega)
            [2] trivial 0 (fibB (k' + 4) - x) ((2, 0) :: repQ cL (revL msL []))
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)
          simp only [bounceOut, addLast, encBlocks, repQ] at h7
          have h7' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
              repP (fibB (k' + 3) + x) (.r3 :: encBlocks [x - fibB (k' + 3) - 1]
                (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - x - 1)
                  (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
            h7.cast_dst (by
              have h1a : 2 * fibB (k' + 3) + 3 + (x - fibB (k' + 3) - 3) = fibB (k' + 3) + x := by
                omega
              have h2a : 2 + (x - fibB (k' + 3) - 3) = x - fibB (k' + 3) - 1 := by omega
              have hr : fibB (k' + 4) - x = (fibB (k' + 4) - x - 1) + 1 := by omega
              (conv => lhs; rw [h1a, h2a, hr]); try rfl)
          have h8 := (sARB_01_20_step_to_00 (fibB (k' + 3) + x) (by omega) [x - fibB (k' + 3) - 1]
            ⟨by omega, trivial⟩ (repQ cL (revL msL []))
            (repCons (.r1 3) (fibB (k' + 4) - x - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))).cast_dst (by
              simp only [bounceOut, addLast, encBlocks]
              have h2a : x - fibB (k' + 3) - 1 + 1 = x - fibB (k' + 3) := by omega
              rw [h2a])
          by_cases hlt2 : x < fibB (k' + 4) - 1
          · have h8' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (fibB (k' + 3) + x + 1) (.r3 :: encBlocks [x - fibB (k' + 3)]
                  (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - x - 2)
                    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
              h8.cast_dst (by
                have hr : fibB (k' + 4) - x - 1 = (fibB (k' + 4) - x - 2) + 1 := by omega
                (conv => lhs; rw [hr]); try rfl)
            have h9 := (sARB_00_drain_r13 (fibB (k' + 3) + x + 1) (by omega) [x - fibB (k' + 3)]
              ⟨by omega, trivial⟩ msL cL
              (repCons (.r1 3) (fibB (k' + 4) - x - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                :: baseT (k' + 2)))).cast_dst (by
                simp only [coreOut, addLast, encBlocks, hcat]
                have h1a : fibB (k' + 3) + x + 1 - 1 + 1 = fibB (k' + 3) + 1 + x := by omega
                rw [h1a])
            have h10 := (hub_drain_list (A.sum + (x - 1) - 1) A hA
              (repP (fibB (k' + 3) + 1 + x) (.r3 :: repP (x - fibB (k' + 3) + 1)
                (.r3 :: repCons (.r1 3) (fibB (k' + 4) - x - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                  :: baseT (k' + 2)))))).cast_dst (by
                  change _ = (Mode.sEL1, [], .r1 2 :: repP (2 * (A.sum + (x - 1) - 1) + A.sum)
                    (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + x]) ++ [x - fibB (k' + 3) + 1])
                      (repCons (.r1 3) (fibB (k' + 4) - x - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                        :: baseT (k' + 2)))))
                  (conv => lhs; rw [encBlocks_snoc_snoc]); try rfl)
            have h11 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4) + x - 6)
                (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + x]) ++ [fibB (k' + 2) + 1])
                  (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
              ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 4) - x - 2)
                (2 * (A.sum + (x - 1) - 1) + A.sum)
                ((A ++ [fibB (k' + 3) + 1 + x]) ++ [x - fibB (k' + 3) + 1])
                (validMids_append_one (x - fibB (k' + 3) + 1) (allPos_append hA ⟨by omega,
                  trivial⟩))
                (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst
                  (by
                  rw [bounceOut_append_single]
                  have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 4) - x - 2) =
                      3 * A.sum + fibB (k' + 4) + x - 6 := by omega
                  have hl : x - fibB (k' + 3) + 1 + (fibB (k' + 4) - x - 2) = fibB (k' + 2)
                    + 1 := by omega
                  rw [hp, hl])
            have h12 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + x - 6) (fibB (k' + 2))
              (A ++ [fibB (k' + 3) + 1 + x]) (allPos_append hA ⟨by omega, trivial⟩)
                (.r1 2 :: .r3 :: baseT (k' + 2))
            have h13 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + x - 6 + 1)
              (fibB (k' + 2) + 1)
              (A ++ [fibB (k' + 3) + 1 + x]) (allPos_append hA ⟨by omega, trivial⟩) (by
                omega)).cast_dst (by
                have hp : 2 * (3 * A.sum + fibB (k' + 4) + x - 6 + 1)
                  + (A ++ [fibB (k' + 3) + 1 + x]).sum +
                    (fibB (k' + 2) + 1) + fibB (k' + 2) + 1 =
                    7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * x - 9 := by
                  simp only [raw_sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
                have hcat2 : (A ++ [fibB (k' + 3) + 1 + x]) ++ [fibB (k' + 2) + 1] =
                    A ++ [fibB (k' + 3) + 1 + x, fibB (k' + 2) + 1] := by simp
                rw [hp, hcat2])
            exact (h1'.trans (h2.trans (h3'.trans (h4'.trans (h5'.trans
              (h6.trans (h7'.trans (h8'.trans
              (h9.trans (h10.trans (h11.trans (h12.trans h13)))))))))))).mono (by omega)
          · have hxeq : x = fibB (k' + 4) - 1 := by omega
            subst hxeq
            have h8' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP ((fibB (k' + 4) + fibB (k' + 3) - 1) + 1) (.r3
                  :: encBlocks [] (repP (fibB (k' + 2) + 1)
                  (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
              h8.cast_dst (by
                have h1a : fibB (k' + 3) + (fibB (k' + 4) - 1) + 1
                  = (fibB (k' + 4) + fibB (k' + 3) - 1) + 1 := by omega
                have h2a : fibB (k' + 4) - 1 - fibB (k' + 3) = fibB (k' + 2) + 1 := by omega
                have hr : fibB (k' + 4) - (fibB (k' + 4) - 1) - 1 = 0 := by omega
                (conv => lhs; rw [h1a, h2a, hr]); try rfl)
            have h9 := subhub_r12_step1_cons (fibB (k' + 4) + fibB (k' + 3) - 1) (fibB (k' + 2) + 1)
              [] trivial
              ((0, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r3 :: baseT (k' + 2))
            have h10 := (sEL1_00_drain_to_hub msL cL (repP (fibB (k' + 4) + fibB (k' + 3) - 1)
              (.r3 :: repP (fibB (k' + 2) + 2) (.r1 2 :: .r3 :: .r1 2 :: .r3
                :: baseT (k' + 2))))).cast_dst (by
                (conv => lhs; rw [hcat]); try rfl)
            have h11 := (hub_drain_list (A.sum + (fibB (k' + 4) - 1 - 1) - 1) A hA
              (repP (fibB (k' + 4) + fibB (k' + 3)) (.r3 :: repP (fibB (k' + 2) + 2)
                (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
                  have h1a : fibB (k' + 4) + fibB (k' + 3) = fibB (k' + 3) + 1
                    + (fibB (k' + 4) - 1) := by omega
                  (conv => lhs; rw [h1a, encBlocks_snoc]); try rfl)
            have h12 := (m2_m3_hub_finish k' (2 * (A.sum + (fibB (k' + 4) - 1 - 1) - 1) + A.sum)
              (fibB (k' + 2) + 1)
              (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 4) - 1)]) (allPos_append hA ⟨by omega,
                trivial⟩) (by omega)).cast_dst (by
                have hp : 2 * (2 * (A.sum + (fibB (k' + 4) - 1 - 1) - 1) + A.sum) +
                    (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 4) - 1)]).sum + (fibB (k' + 2) + 1)
                      + fibB (k' + 2) + 1 =
                    7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2)
                      + 3 * (fibB (k' + 4) - 1) - 9 := by
                  simp only [raw_sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
                have hcat2 : (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 4) - 1)]) ++ [fibB (k' + 2) + 1]
                  =
                    A ++ [fibB (k' + 3) + 1 + (fibB (k' + 4) - 1), fibB (k' + 2) + 1] := by simp
                rw [hp, hcat2])
            exact (h1'.trans (h2.trans (h3'.trans (h4'.trans (h5'.trans
              (h6.trans (h7'.trans (h8'.trans
              (h9.trans (h10.trans (h11.trans h12))))))))))).mono (by omega)

#print axioms bounce_M1Z_cons
#print axioms bounce_M1_eq_cons
#print axioms bounce_M1_x1_gt
#print axioms bounce_M1_x1_lt
#print axioms bounce_M2Z_cons
#print axioms bounce_M2_eq
#print axioms bounce_M2_halt_x1
#print axioms bounce_M3_halt_gt
#print axioms bounce_M3_mid
#print axioms bounce_S_x1_eq_cons
end Bell295.Variants.More
