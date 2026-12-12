import Front295

/-! Row-by-row transfer to the raw table. The list Q is oldest first.
AllPos Q.reverse supplies exactly the prefix hypotheses used by each
bounce. Auxiliary checkpoints M1 and M2 omit the temporarily removed
front entry. -/
namespace Bell295
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem revTotal (Q : List Nat) : Q.reverse.sum = Q.sum := by
  induction Q with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, raw_sum_append, List.sum_cons, List.sum_nil, ih]
    omega

theorem revPositive (Q : List Nat) (h : ∀ v ∈ Q, 1 ≤ v) : AllPos Q.reverse := by
  induction Q with
  | nil => trivial
  | cons x xs ih =>
    rw [List.reverse_cons]
    exact allPos_append (ih (by intro v hv; exact h v (by simp [hv])))
      ⟨h x (by simp), trivial⟩

private theorem cEq {T : BaseR} {A B : List Nat} {x y : Nat}
    (h : A = B) (k : x = y) : checkpoint A x T = checkpoint B y T := by
  rw [h,k]

private theorem sEq {n : Nat} {A B : List Nat} {x y : Nat}
    (h : A = B) (k : x = y) : sPoint n A x = sPoint n B y := cEq h k

/-- The middle branch descends by one, emits and takes an upper step. -/
theorem pair_raw (k x : Nat) (Q : List Nat) (hQ : AllPos Q.reverse)
    (lo : 2 ≤ x) (hi : x ≤ fibB (k+2)) :
    BR 1 (sPoint (k+2) Q.reverse x)
      (sPoint (k+2) (pair2 (k+2) x Q :: pair1 (k+2) x Q :: Q.reverse) (x+2)) := by
  let y := pair1 (k+2) x Q
  let A := y :: Q.reverse
  have hA : AllPos A := by
    have h := fibB_ge_three (k+2) (by omega)
    exact ⟨by unfold y pair1; omega, hQ⟩
  have h1 := sweep Q.reverse x (by omega) (baseT (k+2))
  have h2 := bounce_S_mid k Q.reverse hQ x lo hi
  rw [revTotal] at h2
  have h3 := up_raw (k+1) A (x + fibB (k+1) + 3) (by omega) hA (by omega)
  apply ((h1.trans (h2.trans h3)).mono (a:=1) (by omega)).cast_dst
  apply sEq _ (by omega)
  unfold A
  apply congrArg (fun z => z :: y :: Q.reverse)
  simp only [List.sum_cons,revTotal,pair2, (show k+2-1=k+1 by omega)]
  unfold y
  omega

theorem small_raw (k v : Nat) (Q : List Nat) (hQ : AllPos Q.reverse)
    (lo : 1 ≤ v) (hi : v < fibB (k+2)) :
    BR 1 (sPoint (k+2) (Q.reverse ++ [v]) 1)
      (sPoint (k+2) (small2 (k+2) v Q :: small1 (k+2) v Q :: (Q.reverse ++ [v+1])) 2) := by
  let y := small1 (k+2) v Q
  let A := y :: (Q.reverse ++ [v+1])
  have hA : AllPos A := by
    have h := fibB_ge_three (k+2) (by omega)
    exact ⟨by unfold y small1; omega, allPos_append hQ ⟨by omega, trivial⟩⟩
  have h1 := sweep_one (Q.reverse ++ [v]) (k+2)
  have h2 := bounce_S_x1_lt k Q.reverse hQ v lo (by omega)
  rw [revTotal] at h2
  have h3 := up_raw (k+1) A (fibB (k+1) + 3) (by omega) hA (by omega)
  apply ((h1.trans (h2.trans h3)).mono (a:=1) (by omega)).cast_dst
  apply sEq _ (by omega)
  unfold A
  apply congrArg (fun z => z :: y :: (Q.reverse ++ [v+1]))
  simp only [List.sum_cons,raw_sum_append,List.sum_nil,revTotal,small2,(show k+2-1=k+1 by omega)]
  unfold y
  omega

def oneList (v : Nat) (Q : List Nat) := enter1 v Q :: Q.reverse
def twoList (k v : Nat) (Q : List Nat) := enter2 (k+2) v Q :: oneList v Q

theorem first_good (v : Nat) (Q : List Nat) (hQ : AllPos Q.reverse) (hv : 1 ≤ v) :
    AllPos (oneList v Q) := ⟨by unfold enter1; omega, hQ⟩

theorem second_good (k v : Nat) (Q : List Nat) (hQ : AllPos Q.reverse)
    (lo : fibB (k+4) + 1 ≤ v) : AllPos (twoList k v Q) := by
  have he : fibB (k+4) = fibB (k+3) + fibB (k+2) + 2 := rfl
  exact ⟨by unfold enter2; omega, first_good v Q hQ (by omega)⟩

theorem to_first (k v : Nat) (Q : List Nat) (hQ : AllPos Q.reverse)
    (lo : fibB (k+2) + 2 ≤ v) :
    BR 1 (sPoint (k+2) (Q.reverse ++ [v]) 1)
      (turning (oneList v Q) (v-fibB (k+2)) (tailM1_m1 k)) := by
  have h1 := sweep_one (Q.reverse ++ [v]) (k+2)
  have h2 := bounce_S_x1_gt k Q.reverse hQ v (by omega)
  rw [revTotal, Nat.add_comm Q.sum v] at h2
  have h3 := sweep (oneList v Q) (v-fibB (k+2)) (by omega) (tailM1_m1 k)
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem to_second (k v : Nat) (Q : List Nat) (hQ : AllPos Q.reverse)
    (lo : fibB (k+4) + 1 ≤ v) :
    BR 1 (sPoint (k+2) (Q.reverse ++ [v]) 1)
      (turning (twoList k v Q) (v-fibB (k+4)+1) (tailM2_m1 k)) := by
  have he : fibB (k+4) = fibB (k+3) + fibB (k+2) + 2 := rfl
  have h1 := to_first k v Q hQ (by omega)
  have h2 := bounce_M1_gt k (oneList v Q) (first_good v Q hQ (by omega))
    (v-fibB (k+2)) (by omega)
  have hy : (oneList v Q).sum + (v-fibB (k+2)) - 1 = enter2 (k+2) v Q := by
    simp only [oneList,List.sum_cons,revTotal,enter2]
    omega
  have hx : v - fibB (k+2) - fibB (k+3) - 1 = v - fibB (k+4) + 1 := by omega
  rw [hy,hx] at h2
  have h3 := sweep_m2 k (twoList k v Q) (v-fibB (k+4)+1) (by omega)
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem mid_raw (k v : Nat) (Q : List Nat) (hQ : AllPos Q.reverse)
    (lo : fibB (k+2) + 2 ≤ v) (hi : v+2 ≤ fibB (k+4)) :
    BR 1 (sPoint (k+2) (Q.reverse ++ [v]) 1)
      (sPoint (k+2) (exit1 (k+2) v Q :: enter1 v Q :: (Q.reverse ++ [v+1])) 2) := by
  have he : fibB (k+4) = fibB (k+3) + fibB (k+2) + 2 := rfl
  have h1 := to_first k v Q hQ lo
  have h2 := bounce_M1_mid k (oneList v Q) (first_good v Q hQ (by omega))
    (v-fibB (k+2)) (by omega) (by omega)
  have hy : 3*(oneList v Q).sum + fibB (k+3) + (v-fibB (k+2)) - 3 = exit1 (k+2) v Q := by
    simp only [oneList,List.sum_cons,revTotal,exit1,(show k+2+1=k+3 by omega)]
    omega
  have hx : v - fibB (k+2) + fibB (k+2) + 1 = v + 1 := by omega
  rw [hy,hx] at h2
  exact (h1.trans h2).mono (by omega)

theorem large_raw (k v : Nat) (Q : List Nat) (hQ : AllPos Q.reverse)
    (lo : fibB (k+4) + 1 ≤ v) (hi : v+2 ≤ 2*fibB (k+4)) :
    BR 1 (sPoint (k+2) (Q.reverse ++ [v]) 1)
      (sPoint (k+2) (return2 (k+2) v Q :: exit2 (k+2) v Q :: enter2 (k+2) v Q ::
          enter1 v Q :: (Q.reverse ++ [v+1])) 4) := by
  have h1 := to_second k v Q hQ lo
  have hA := second_good k v Q hQ lo
  have h2 := bounce_M2_mid k (twoList k v Q) hA (v-fibB (k+4)+1) (by omega) (by omega)
  have hy : 7*(twoList k v Q).sum + 3*fibB (k+4) + fibB (k+2) +
      3*(v-fibB (k+4)+1) - 9 = exit2 (k+2) v Q := by
    simp only [twoList,oneList,List.sum_cons,revTotal,exit2]
    omega
  have hx : fibB (k+4) + (v - fibB (k+4) + 1) = v + 1 := by omega
  rw [hy,hx] at h2
  let B := exit2 (k+2) v Q :: (twoList k v Q ++ [v+1])
  have hB : AllPos B := by
    have h := fibB_ge_three (k+4) (by omega)
    exact ⟨by unfold exit2; omega, allPos_append hA ⟨by omega, trivial⟩⟩
  have h3 := up_raw (k+1) B (fibB (k+1)+5) (by omega) hB (by omega)
  have hz : B.sum + (fibB (k+1)+5) - 1 = return2 (k+2) v Q := by
    simp only [B,twoList,oneList,List.sum_cons,raw_sum_append,revTotal,List.sum_nil,
      return2, (show k+2-1=k+1 by omega)]
    omega
  have hw : fibB (k+1)+5 - fibB (k+1) - 1 = 4 := by omega
  rw [hz,hw] at h3
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem final_two (L : BaseL) (R : BaseR) :
    ∃ d, ReachesIn tm 2 (baseEncode (.sARA,(0,1)::L,R)) d ∧ d.q = .Z := by
  exact ⟨⟨.Z,false,push true (push true (push false (push true (Rword R)))),Lword L⟩,rfl,rfl⟩

theorem gate_raw (k v : Nat) (Q : List Nat) (hQ : AllPos Q.reverse)
    (lo : 2*fibB (k+4) ≤ v) :
    ∃ d n, 1 ≤ n ∧ ReachesIn tm n (baseEncode (sPoint (k+2) (Q.reverse ++ [v]) 1)) d
      ∧ d.q = .Z := by
  have h := fibB_pos (k+4) (by omega)
  have h1 := to_second k v Q hQ (by omega)
  have h2 := bounce_M2_halt_gt k (twoList k v Q) (second_good k v Q hQ (by omega))
    (v-fibB (k+4)+1) (by omega)
  obtain ⟨n, hn, r⟩ := h1.trans h2
  obtain ⟨d, s, hd⟩ := final_two (repQ (v-fibB (k+4)+1 - fibB (k+4) - 1)
    (revL (twoList k v Q) ((2,0) :: repQ ((twoList k v Q).sum + (v-fibB (k+4)+1) - 2) [])))
    (repP (2*fibB (k+4)) (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k)))
  exact ⟨d,n+2,by omega,r.trans s,hd⟩

end Bell295
