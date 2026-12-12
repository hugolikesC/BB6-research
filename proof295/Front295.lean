import Last295

/-!
The oldest-first queue is represented directly by a raw checkpoint.
Its reverse A lists blocks nearest first. A has no side conditions in the
entry and exit sweeps. Conditions needed by the middle of a row are
carried separately by AllPos.
-/

namespace Bell295
set_option autoImplicit false
set_option maxRecDepth 8192

def checkpoint (A : List Nat) (x : Nat) (T : BaseR) : BaseState :=
  (.sARB, [], encBlocks A (repP x T))

def sPoint (n : Nat) (A : List Nat) (x : Nat) : BaseState :=
  checkpoint A x (.r1 3 :: baseT n)

def queueBase (s : Queue) : BaseState := sPoint s.n s.Q.reverse s.x

def queueEncode (s : Queue) := baseEncode (queueBase s)

def turning (A : List Nat) (x : Nat) (T : BaseR) : BaseState :=
  (.sARA, [], .r1 2 :: encStream (A ++ [x-1]) (.r3 :: T))

/-- From a checkpoint, sweep into the form used by all S and M bounces. -/
theorem sweep (A : List Nat) (x : Nat) (hx : 1 ≤ x) (T : BaseR) :
    BR 1 (checkpoint A x (.r1 3 :: T)) (turning A x T) := by
  cases x with
  | zero => contradiction
  | succ x =>
    have h1 := sARB_sweep_encBlocks A [] (repP (x+1) (.r1 3 :: T))
    have h2 := BR.of_reachesIn (sARB_sweep_P (x+1) (revL A []) (.r1 3 :: T))
    have h3 := BR.of_reachesIn (sARB_01_r13_entry (repQ x (revL A [])) T)
    have h4 := sEL1_10_flush_revL A x [] (.r1 2 :: .r3 :: T)
    let R := encStream A (repCons (.r1 3) x (.r1 2 :: .r3 :: T))
    have h5 := BR.of_reachesIn (sEL1_10_nil_r12_exit R)
    have h6 := BR.of_reachesIn (base_sEL1_nil (.r1 2 :: R))
    unfold turning
    rw [encStream_append]
    exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))).mono (by omega)

/-- The S case x=1 presents a short stream to the bounce. -/
theorem sweep_one (A : List Nat) (n : Nat) :
    BR 1 (sPoint n A 1) (.sARA, [], .r1 2 :: encStream A (.r1 2 :: .r3 :: baseT n)) := by
  have h := sweep A 1 (by omega) (baseT n)
  unfold turning at h
  rw [encStream_append] at h
  exact h

/-- The extra token at the end of a Z list changes the turn. -/
theorem sweep_z (A : List Nat) (x : Nat) (T : BaseR) :
    BR 1 (.sARB, [], encBlocks (A ++ [x]) (.r1 2 :: T))
         (.sARB, (0,1) :: repQ x (revL A []), repP 1 T) := by
  have h1 := sARB_sweep_encBlocks (A ++ [x]) [] (.r1 2 :: T)
  rw [revL_append] at h1
  have h2 := BR.of_reachesIn (turnZ (repQ x (revL A [])) T)
  exact (h1.trans h2).mono (by omega)

theorem sweep_m2 (k : Nat) (A : List Nat) (x : Nat) (hx : 1 ≤ x) :
    BR 1 (checkpoint A x (tailM2 k)) (turning A x (tailM2_m1 k)) := by
  have hm : tailM2 k = .r1 3 :: tailM2_m1 k := by
    have hp := fibB_pos (k+4) (by omega)
    have he : fibB (k+4) = fibB (k+4) - 1 + 1 := by omega
    unfold tailM2
    rw [he]
    rfl
  rw [hm]
  exact sweep A x hx _

/-- A branch from a checkpoint of level at least one. -/
theorem up_raw (n : Nat) (A : List Nat) (x : Nat)
    (hn : 1 ≤ n) (hA : AllPos A) (hx : fibB n + 2 ≤ x) :
    BR 1 (sPoint n A x) (sPoint (n+1) ((A.sum+x-1)::A) (x-fibB n-1)) := by
  have h1 := sweep A x (by omega) (baseT n)
  match n with
  | 0 => omega
  | 1 =>
    have h2 := bounce_S1 A hA x (by simp [fibB] at hx; omega)
    exact (h1.trans h2).mono (by omega)
  | k + 2 => exact (h1.trans (bounce_S_gt k A hA x hx)).mono (by omega)

/-- The last cell of the queue is consumed on an exact hit. -/
theorem hit_raw (k : Nat) (A : List Nat) (v : Nat) (hA : AllPos A) (hv : 1 ≤ v) :
    BR 1 (sPoint (k+2) (A ++ [v]) (fibB (k+2)+1))
      (sPoint (k+2) (((A ++ [v]).sum + fibB (k+4))::A) (v+fibB (k+2)+3)) := by
  let a0 := (A ++ [v]).sum + fibB (k+4) - 1
  let y := v + fibB (k+3) + 1
  have h1 := sweep (A ++ [v]) (fibB (k+2)+1) (by omega) (baseT (k+2))
  have h2 := bounce_S_eq_cons k A hA v hv
  have h3 := sweep_z (a0::A) y (.r3 :: baseT (k+1))
  have h4 : BR 40 (.sARB, (0,1) :: repQ y (revL (a0 :: A) []),
                    repP 1 (.r3 :: baseT (k+1)))
      (sPoint (k+2) ((a0+1)::A) (y - fibB (k+1))) := by
    have he : fibB (k+3) = fibB (k+2)+fibB (k+1)+2 := rfl
    have hy : fibB (k+1) + 1 ≤ y := by unfold y; omega
    cases k with
    | zero => exact bounce_Z1_cons a0 A hA y hy
    | succ k => exact bounce_Z_gt_cons k a0 A hA y hy
  have ha0 : a0 + 1 = (A ++ [v]).sum + fibB (k+4) := by
    have h := fibB_pos (k+4) (by omega)
    unfold a0
    omega
  have hy : y - fibB (k+1) = v + fibB (k+2) + 3 := by
    have he : fibB (k+3) = fibB (k+2)+fibB (k+1)+2 := rfl
    unfold y
    omega
  rw [ha0,hy] at h4
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

end Bell295
