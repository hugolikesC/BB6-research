/-
Copyright (c) 2026 Google LLC. All rights reserved.
Licensed under Apache 2.0. See LICENSE and NOTICE.
Modified for a direct Std-only proof of the literal machine, retaining
only the lemmas needed for the selected branches. The raw base reductions
are checked from scratch against our direct table.
-/
import Atoms295

namespace Bell295
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

def addLast (k : Nat) : List Nat → List Nat
  | [] => []
  | [m] => [m + k]
  | m :: m2 :: rest => m :: addLast k (m2 :: rest)

def bounceOut (k a : Nat) (ms : List Nat) : Nat × List Nat :=
  match ms with
  | [] => (a + 2 * k, [])
  | _ :: _ => (a + k, addLast k ms)

theorem sARB_sweep_P : ∀ (n : Nat) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (13 * n)
      (baseEncode (.sARB, bL, repP n bR))
      (baseEncode (.sARB, repQ n bL, bR))
  | 0, _, _ => ReachesIn.zero tm _
  | n + 1, bL, bR => by
    
    have h1 := sARB_one_P bL (repP n bR)
    have h2 := sARB_sweep_P n ((0, 0) :: (1, 0) :: bL) bR
    have hsnoc : ∀ (m : Nat) (xs : BaseL), repQ m ((0, 0) :: (1, 0) :: xs) = repQ (m + 1) xs := by
      intro m xs; induction m with
      | zero => rfl
      | succ m ih => simp only [repQ, ih]
    rw [hsnoc n bL] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

theorem sEL1_r1_4_sweep_Q : ∀ (n : Nat) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (37 * n)
      (baseEncode (.sEL1, repQ n bL, .r1 4 :: bR))
      (baseEncode (.sEL1, bL, .r1 4 :: repP n bR))
  | 0, _, _ => ReachesIn.zero tm _
  | n + 1, bL, bR => by
    have h1 := sEL1_r1_4_one_Q (repQ n bL) bR
    have h2 := sEL1_r1_4_sweep_Q n bL (.r2 :: .r1 0 :: bR)
    have hsnoc : ∀ (m : Nat) (xs : BaseR), repP m (.r2 :: .r1 0 :: xs) = repP (m + 1) xs := by
      intro m xs; induction m with
      | zero => rfl
      | succ m ih => simp only [repP, ih]
    rw [hsnoc n bR] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

theorem sEL1_10_sweep_Q : ∀ (n : Nat) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (7 * n)
      (baseEncode (.sEL1, (1, 0) :: repQ n bL, bR))
      (baseEncode (.sEL1, (1, 0) :: bL, repCons (.r1 3) n bR))
  | 0, _, _ => ReachesIn.zero tm _
  | n + 1, bL, bR => by
    have h1 := sEL1_10_one_Q (repQ n bL) bR
    have h2 := sEL1_10_sweep_Q n bL (.r1 3 :: bR)
    have hsnoc : ∀ (m : Nat) (xs : BaseR), repCons (.r1 3) m (.r1 3 :: xs)
      = repCons (.r1 3) (m + 1) xs := by
      intro m xs; induction m with
      | zero => rfl
      | succ m ih => simp only [repCons, ih]
    rw [hsnoc n bR] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

theorem sEL1_10_sweep_20 : ∀ (n : Nat) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (6 * n)
      (baseEncode (.sEL1, (1, 0) :: repCons (2, 0) n bL, bR))
      (baseEncode (.sEL1, (1, 0) :: bL, repCons (.r1 2) n bR))
  | 0, _, _ => ReachesIn.zero tm _
  | n + 1, bL, bR => by
    have h1 := sEL1_10_one_20 (repCons (2, 0) n bL) bR
    have h2 := sEL1_10_sweep_20 n bL (.r1 2 :: bR)
    have hsnoc : ∀ (m : Nat) (xs : BaseR), repCons (.r1 2) m (.r1 2 :: xs)
      = repCons (.r1 2) (m + 1) xs := by
      intro m xs; induction m with
      | zero => rfl
      | succ m ih => simp only [repCons, ih]
    rw [hsnoc n bR] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

theorem sEL1_10_10_sweep_Q : ∀ (n : Nat) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (15 * n)
      (baseEncode (.sEL1, (1, 0) :: (1, 0) :: repQ n bL, bR))
      (baseEncode (.sEL1, (1, 0) :: (1, 0) :: bL, repP n bR))
  | 0, _, _ => ReachesIn.zero tm _
  | n + 1, bL, bR => by
    have h1 := sEL1_10_10_one_Q (repQ n bL) bR
    have h2 := sEL1_10_10_sweep_Q n bL (.r2 :: .r1 0 :: bR)
    have hsnoc : ∀ (m : Nat) (xs : BaseR), repP m (.r2 :: .r1 0 :: xs) = repP (m + 1) xs := by
      intro m xs; induction m with
      | zero => rfl
      | succ m ih => simp only [repP, ih]
    rw [hsnoc n bR] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

def encBlocks : List Nat → BaseR → BaseR
  | [], tail => tail
  | m :: ms, tail => repP m (.r3 :: encBlocks ms tail)

def ValidMids : List Nat → Prop
  | [] => True
  | [_] => True
  | m :: m2 :: rest => 1 ≤ m ∧ ValidMids (m2 :: rest)

theorem addLast_ne_nil (k : Nat) : ∀ (ms : List Nat), ms ≠ [] → addLast k ms ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [addLast]
  | _ :: _ :: _, _ => by simp [addLast]

theorem validMids_addLast (k : Nat) : ∀ (ms : List Nat), ValidMids ms → ValidMids (addLast k ms)
  | [], _ => trivial
  | [_], _ => trivial
  | m :: m2 :: rest, ⟨hm, hrest⟩ => by
    have ih := validMids_addLast k (m2 :: rest) hrest
    rcases h_eq : addLast k (m2 :: rest) with _ | ⟨y, ys⟩
    · exact absurd h_eq (addLast_ne_nil k (m2 :: rest) (by simp))
    · simp only [addLast, h_eq, ValidMids]
      rw [h_eq] at ih
      exact ⟨hm, ih⟩

theorem addLast_length (k : Nat) : ∀ (ms : List Nat), (addLast k ms).length = ms.length
  | [] => rfl
  | [_] => rfl
  | _ :: m2 :: rest => by simp [addLast, addLast_length k (m2 :: rest)]

theorem addLast_sum (k : Nat) : ∀ (ms : List Nat), ms ≠ [] → (addLast k ms).sum = ms.sum + k
  | [], h => absurd rfl h
  | [m], _ => by simp [addLast]
  | m :: m2 :: rest, _ => by
    simp only [addLast, List.sum_cons, addLast_sum k (m2 :: rest) (by simp)]
    omega

theorem addLast_add : ∀ (a b : Nat) (ms : List Nat),
    addLast b (addLast a ms) = addLast (a + b) ms
  | _, _, [] => rfl
  | a, b, [m] => by simp [addLast, Nat.add_assoc]
  | a, b, m :: m2 :: rest => by
    have ih := addLast_add a b (m2 :: rest)
    rcases h_eq : addLast a (m2 :: rest) with _ | ⟨y, ys⟩
    · exact absurd h_eq (addLast_ne_nil a (m2 :: rest) (by simp))
    · simp only [addLast, h_eq] at ih ⊢
      rw [ih]

theorem addLast_zero_id : ∀ (ms : List Nat), addLast 0 ms = ms
  | [] => rfl
  | [m] => by simp [addLast]
  | m :: m2 :: rest => by simp [addLast, addLast_zero_id (m2 :: rest)]

def coreOut (A : Nat) (ms : List Nat) : Nat × List Nat :=
  match ms with
  | [] => (A, [])
  | _ :: _ => (A - 1, addLast 1 ms)

theorem universal_bounce_core :
    ∀ (ms : List Nat), ValidMids ms → ∀ (A : Nat), 1 ≤ A → ∀ (L : BaseL) (tailR : BaseR),
      ReachesIn tm (50 * (A + ms.sum) + 44 * ms.length + 42)
        (baseEncode (.sARB, L, repP A (.r3 :: encBlocks ms (.r1 3 :: tailR))))
        (baseEncode (.sEL1, L, .r1 4 :: repP (coreOut A ms).1 (.r3
          :: encBlocks (coreOut A ms).2 tailR)))
  | [], _, A, _, L, tailR => by
    simp only [coreOut, encBlocks, List.sum_nil, List.length_nil]
    have h1 := sARB_sweep_P A L (.r3 :: .r1 3 :: tailR)
    have h2 := base_sARB_r3_clean (repQ A L) (.r1 3 :: tailR)
    have h3 := era_top_turn_34 (repQ A L) tailR
    have h4 := sEL1_r1_4_sweep_Q A L (.r3 :: tailR)
    have h12 := reachesIn_trans_eq h1 h2 rfl
    have h123 := reachesIn_trans_eq h12 h3 rfl
    exact reachesIn_trans_eq h123 h4 (by omega)
  | [m], _, A, hA, L, tailR => by
    rcases A with _ | A'
    · omega
    · simp only [coreOut, encBlocks, addLast, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil, Nat.add_sub_cancel]
      have h1 := sARB_sweep_P (A' + 1) L (.r3 :: repP m (.r3 :: .r1 3 :: tailR))
      have h2 := base_sARB_r3_clean (repQ (A' + 1) L) (repP m (.r3 :: .r1 3 :: tailR))
      have h3 := sARB_sweep_P m ((2, 0) :: repQ (A' + 1) L) (.r3 :: .r1 3 :: tailR)
      have h4 := base_sARB_r3_clean (repQ m ((2, 0) :: repQ (A' + 1) L)) (.r1 3 :: tailR)
      have h5 := era_top_turn_34 (repQ m ((2, 0) :: repQ (A' + 1) L)) tailR
      have h6 := sEL1_r1_4_sweep_Q m ((2, 0) :: repQ (A' + 1) L) (.r3 :: tailR)
      have h7 : ReachesIn tm 73
          (baseEncode (.sEL1, (2, 0) :: repQ (A' + 1) L, .r1 4 :: repP m (.r3 :: tailR)))
          (baseEncode (.sEL1, repQ A' L, .r1 4 :: .r3 :: repP (m + 1) (.r3 :: tailR))) :=
        sEL1_r1_4_20_Q (repQ A' L) (repP m (.r3 :: tailR))
      have h8 := sEL1_r1_4_sweep_Q A' L (.r3 :: repP (m + 1) (.r3 :: tailR))
      have hc := reachesIn_trans_eq h1 h2 rfl
      have hc := reachesIn_trans_eq hc h3 rfl
      have hc := reachesIn_trans_eq hc h4 rfl
      have hc := reachesIn_trans_eq hc h5 rfl
      have hc := reachesIn_trans_eq hc h6 rfl
      have hc := reachesIn_trans_eq hc h7 rfl
      exact reachesIn_trans_eq hc h8 (by omega)
  | m :: m2 :: rest, ⟨hm, hrest⟩, A, hA, L, tailR => by
    rcases A with _ | A'
    · omega
    · rcases m with _ | m'
      · omega
      · simp only [coreOut, encBlocks, addLast, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
        have h1 := sARB_sweep_P (A' + 1) L (.r3 :: repP (m' + 1) (.r3
          :: encBlocks (m2 :: rest) (.r1 3 :: tailR)))
        have h2 := base_sARB_r3_clean (repQ (A' + 1) L) (repP (m' + 1)
          (.r3 :: encBlocks (m2 :: rest) (.r1 3 :: tailR)))
        have ih := universal_bounce_core (m2 :: rest) hrest (m' + 1) (by omega)
          ((2, 0) :: repQ (A' + 1) L) tailR
        simp only [coreOut, List.sum_cons, List.length_cons, Nat.add_sub_cancel] at ih
        have h3 : ReachesIn tm 73
            (baseEncode (.sEL1, (2, 0) :: repQ (A' + 1) L,
              .r1 4 :: repP m' (.r3 :: encBlocks (addLast 1 (m2 :: rest)) tailR)))
            (baseEncode (.sEL1, repQ A' L,
              .r1 4 :: .r3 :: repP (m' + 1) (.r3 :: encBlocks (addLast 1 (m2 :: rest)) tailR))) :=
          sEL1_r1_4_20_Q (repQ A' L) (repP m' (.r3 :: encBlocks (addLast 1 (m2 :: rest)) tailR))
        have h4 := sEL1_r1_4_sweep_Q A' L
          (.r3 :: repP (m' + 1) (.r3 :: encBlocks (addLast 1 (m2 :: rest)) tailR))
        have hc := reachesIn_trans_eq h1 h2 rfl
        have hc := reachesIn_trans_eq hc ih rfl
        have hc := reachesIn_trans_eq hc h3 rfl
        exact reachesIn_trans_eq hc h4 (by omega)

theorem hub_one_bounce (a : Nat) (ms : List Nat) (hValid : ValidMids ms) (tailR : BaseR) :
    ReachesIn tm (50 * (a + ms.sum) + 44 * ms.length + 143)
      (baseEncode (.sEL1, [], .r1 2 :: repP a (.r3 :: encBlocks ms (.r1 3 :: tailR))))
      (baseEncode (.sEL1, [], .r1 2 :: repP (bounceOut 1 a ms).1 (.r3
        :: encBlocks (bounceOut 1 a ms).2 tailR))) := by
  have hentry : ReachesIn tm 16
      (baseEncode (.sEL1, [], .r1 2 :: repP a (.r3 :: encBlocks ms (.r1 3 :: tailR))))
      (baseEncode (.sARB, [], repP (a + 1) (.r3 :: encBlocks ms (.r1 3 :: tailR)))) :=
    era_hub_entry_16 (repP a (.r3 :: encBlocks ms (.r1 3 :: tailR)))
  have hcore := universal_bounce_core ms hValid (a + 1) (by omega) [] tailR
  rcases ms with _ | ⟨m0, msRest⟩
  · simp only [coreOut, bounceOut, Nat.mul_one] at hcore ⊢
    have hexit : ReachesIn tm 35
        (baseEncode (.sEL1, [], .r1 4 :: repP (a + 1) (.r3 :: encBlocks [] tailR)))
        (baseEncode (.sEL1, [], .r1 2 :: repP (a + 2) (.r3 :: encBlocks [] tailR))) :=
      era_hub_exit_35 (repP (a + 1) (.r3 :: encBlocks [] tailR))
    have h12 := reachesIn_trans_eq hentry hcore rfl
    exact reachesIn_trans_eq h12 hexit (by omega)
  · simp only [coreOut, bounceOut, Nat.add_sub_cancel] at hcore ⊢
    have hexit : ReachesIn tm 35
        (baseEncode (.sEL1, [], .r1 4 :: repP a (.r3 :: encBlocks
          (addLast 1 (m0 :: msRest)) tailR)))
        (baseEncode (.sEL1, [], .r1 2 :: repP (a + 1) (.r3 :: encBlocks
          (addLast 1 (m0 :: msRest)) tailR))) :=
      era_hub_exit_35 (repP a (.r3 :: encBlocks (addLast 1 (m0 :: msRest)) tailR))
    have h12 := reachesIn_trans_eq hentry hcore rfl
    exact reachesIn_trans_eq h12 hexit (by omega)

theorem hub_multi_bounce :
    ∀ (c : Nat) (a : Nat) (ms : List Nat), ValidMids ms → ∀ (tailR : BaseR),
      ReachesIn tm (c * (50 * (a + ms.sum) + 44 * ms.length + 93) + 50 * c * c)
        (baseEncode (.sEL1, [], .r1 2 :: repP a (.r3 :: encBlocks ms (repCons (.r1 3) c tailR))))
        (baseEncode (.sEL1, [], .r1 2 :: repP (bounceOut c a ms).1
          (.r3 :: encBlocks (bounceOut c a ms).2 tailR)))
  | 0, a, ms, _, tailR => by
    rcases ms with _ | ⟨m0, msRest⟩ <;> simp [bounceOut, repCons, addLast_zero_id]
  | c + 1, a, ms, hValid, tailR => by
    have h1 := hub_one_bounce a ms hValid (repCons (.r1 3) c tailR)
    rcases ms with _ | ⟨m0, msRest⟩
    · simp only [bounceOut, repCons, Nat.mul_one] at h1 ⊢
      have ih := hub_multi_bounce c (a + 2) [] trivial tailR
      simp only [bounceOut, List.sum_nil, List.length_nil] at h1 ih ⊢
      have h_eq : a + 2 + 2 * c = a + 2 * (c + 1) := by omega
      rw [h_eq] at ih
      refine reachesIn_trans_eq h1 ih ?_
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm _ 50]
      omega
    · simp only [bounceOut, repCons] at h1 ⊢
      have hne : addLast 1 (m0 :: msRest) ≠ [] := addLast_ne_nil 1 _ (by simp)
      have hv' : ValidMids (addLast 1 (m0 :: msRest)) := validMids_addLast 1 _ hValid
      have ih := hub_multi_bounce c (a + 1) (addLast 1 (m0 :: msRest)) hv' tailR
      rcases h_al : addLast 1 (m0 :: msRest) with _ | ⟨y, ys⟩
      · exact absurd h_al hne
      · simp only [h_al, bounceOut] at h1 ih
        have h_comb : addLast c (y :: ys) = addLast (c + 1) (m0 :: msRest) := by
          rw [← h_al, addLast_add, Nat.add_comm 1 c]
        have h_sum : (y :: ys).sum = (m0 :: msRest).sum + 1 := by
          rw [← h_al, addLast_sum 1 _ (by simp)]
        have h_len : (y :: ys).length = (m0 :: msRest).length := by
          rw [← h_al, addLast_length]
        have h_a : a + 1 + c = a + (c + 1) := by omega
        rw [h_comb, h_sum, h_len, h_a] at ih
        refine reachesIn_trans_eq h1 ih ?_
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm _ 50]
        omega

theorem subhub_one_bounce (a : Nat) (ha : 1 ≤ a) (ms : List Nat) (hValid : ValidMids ms)
    (tailL : BaseL) (tailR : BaseR) :
    ReachesIn tm (50 * (a + ms.sum) + 44 * ms.length + 89)
      (baseEncode (.sARB, (0, 1) :: (0, 0) :: (1, 0) :: tailL,
        repP a (.r3 :: encBlocks ms (.r1 3 :: tailR))))
      (baseEncode (.sARB, (0, 1) :: tailL,
        repP (bounceOut 1 a ms).1 (.r3 :: encBlocks (bounceOut 1 a ms).2 tailR))) := by
  have hcore := universal_bounce_core ms hValid a ha ((0, 1) :: (0, 0) :: (1, 0) :: tailL) tailR
  rcases ms with _ | ⟨m0, msRest⟩
  · simp only [coreOut, bounceOut, Nat.mul_one] at hcore ⊢
    have href := era_subhub_reflect_47 tailL (repP a (.r3 :: encBlocks [] tailR))
    exact reachesIn_trans_eq hcore href (by omega)
  · rcases a with _ | a'
    · omega
    · simp only [coreOut, bounceOut, Nat.add_sub_cancel] at hcore ⊢
      have href : ReachesIn tm 47
          (baseEncode (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: tailL,
            .r1 4 :: repP a' (.r3 :: encBlocks (addLast 1 (m0 :: msRest)) tailR)))
          (baseEncode (.sARB, (0, 1) :: tailL,
            repP (a' + 2) (.r3 :: encBlocks (addLast 1 (m0 :: msRest)) tailR))) :=
        era_subhub_reflect_47 tailL (repP a' (.r3 :: encBlocks (addLast 1 (m0 :: msRest)) tailR))
      exact reachesIn_trans_eq hcore href (by omega)

theorem repQ_add : ∀ (a b : Nat) (xs : BaseL), repQ (a + b) xs = repQ a (repQ b xs)
  | 0, _, _ => by simp [repQ]
  | a + 1, b, xs => by simp [repQ, Nat.succ_add, repQ_add a b xs]

theorem repP_add : ∀ (a b : Nat) (xs : BaseR), repP (a + b) xs = repP a (repP b xs)
  | 0, _, _ => by simp [repP]
  | a + 1, b, xs => by simp [repP, Nat.succ_add, repP_add a b xs]

theorem repCons_add {α : Type} (x : α) : ∀ (a b : Nat) (xs : List α),
    repCons x (a + b) xs = repCons x a (repCons x b xs)
  | 0, _, _ => by simp [repCons]
  | a + 1, b, xs => by simp [repCons, Nat.succ_add, repCons_add x a b xs]

theorem subhub_multi_bounce :
    ∀ (k : Nat) (a : Nat), 1 ≤ a → ∀ (ms : List Nat), ValidMids ms →
      ∀ (uRem cRem : Nat) (tailL : BaseL) (tailR : BaseR),
      ReachesIn tm (k * (50 * (a + ms.sum) + 44 * ms.length + 39) + 50 * k * k)
        (baseEncode (.sARB, (0, 1) :: repQ (k + uRem) tailL,
          repP a (.r3 :: encBlocks ms (repCons (.r1 3) (k + cRem) tailR))))
        (baseEncode (.sARB, (0, 1) :: repQ uRem tailL,
          repP (bounceOut k a ms).1 (.r3 :: encBlocks (bounceOut k a ms).2
            (repCons (.r1 3) cRem tailR))))
  | 0, a, _, ms, _, uRem, cRem, tailL, tailR => by
    rcases ms with _ | ⟨m0, msRest⟩ <;> simp [bounceOut, addLast_zero_id]
  | k + 1, a, ha, ms, hValid, uRem, cRem, tailL, tailR => by
    have hq : repQ (k + 1 + uRem) tailL = (0, 0) :: (1, 0) :: repQ (k + uRem) tailL := by
      rw [Nat.succ_add]; rfl
    have hr : repCons (.r1 3) (k + 1 + cRem) tailR = .r1 3 :: repCons (.r1 3) (k + cRem) tailR := by
      rw [Nat.succ_add]; rfl
    rw [hq, hr]
    have h1 := subhub_one_bounce a ha ms hValid (repQ (k + uRem) tailL)
      (repCons (.r1 3) (k + cRem) tailR)
    rcases ms with _ | ⟨m0, msRest⟩
    · simp only [bounceOut, Nat.mul_one] at h1 ⊢
      have ih := subhub_multi_bounce k (a + 2) (by omega) [] trivial uRem cRem tailL tailR
      simp only [bounceOut, List.sum_nil, List.length_nil] at h1 ih ⊢
      have h_eq : a + 2 + 2 * k = a + 2 * (k + 1) := by omega
      rw [h_eq] at ih
      refine reachesIn_trans_eq h1 ih ?_
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm _ 50]
      omega
    · simp only [bounceOut] at h1 ⊢
      have hne : addLast 1 (m0 :: msRest) ≠ [] := addLast_ne_nil 1 _ (by simp)
      have hv' : ValidMids (addLast 1 (m0 :: msRest)) := validMids_addLast 1 _ hValid
      have ih := subhub_multi_bounce k (a + 1) (by omega) (addLast 1
        (m0 :: msRest)) hv' uRem cRem tailL tailR
      rcases h_al : addLast 1 (m0 :: msRest) with _ | ⟨y, ys⟩
      · exact absurd h_al hne
      · simp only [h_al, bounceOut] at h1 ih
        have h_comb : addLast k (y :: ys) = addLast (k + 1) (m0 :: msRest) := by
          rw [← h_al, addLast_add, Nat.add_comm 1 k]
        have h_sum : (y :: ys).sum = (m0 :: msRest).sum + 1 := by
          rw [← h_al, addLast_sum 1 _ (by simp)]
        have h_len : (y :: ys).length = (m0 :: msRest).length := by
          rw [← h_al, addLast_length]
        have h_a : a + 1 + k = a + (k + 1) := by omega
        rw [h_comb, h_sum, h_len, h_a] at ih
        refine reachesIn_trans_eq h1 ih ?_
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm _ 50]
        omega

def BR (minSteps : Nat) (c₁ c₂ : BaseState) : Prop :=
  ∃ n, minSteps ≤ n ∧ ReachesIn tm n (baseEncode c₁) (baseEncode c₂)

theorem BR.refl (c : BaseState) : BR 0 c c :=
  ⟨0, (Nat.le_refl _), ReachesIn.zero tm _⟩

theorem BR.of_reachesIn {n : Nat} {c₁ c₂ : BaseState}
    (h : ReachesIn tm n (baseEncode c₁) (baseEncode c₂)) : BR n c₁ c₂ :=
  ⟨n, (Nat.le_refl _), h⟩

theorem BR.mono {a b : Nat} {c₁ c₂ : BaseState} (hab : a ≤ b) (h : BR b c₁ c₂) : BR a c₁ c₂ :=
  let ⟨n, hn, hr⟩ := h
  ⟨n, Nat.le_trans hab hn, hr⟩

theorem BR.trans {a b : Nat} {c₁ c₂ c₃ : BaseState}
    (h₁ : BR a c₁ c₂) (h₂ : BR b c₂ c₃) : BR (a + b) c₁ c₃ :=
  let ⟨n₁, hn₁, hr₁⟩ := h₁
  let ⟨n₂, hn₂, hr₂⟩ := h₂
  ⟨n₁ + n₂, Nat.add_le_add hn₁ hn₂, ReachesIn.trans hr₁ hr₂⟩

end Bell295
