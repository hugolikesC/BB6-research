import reader.Pending295

/-!
Accelerating one permanent take. The target at the lower endpoint selects
the level just entered, whereas the upper endpoint selects a later level.
-/
namespace Bell295
set_option autoImplicit false

theorem height_prev {j : Nat} (hj : 1 ≤ j) : height j = height (j-1) + width j := by
  cases j
  · omega
  · rfl

/-- Backwards induction across the forced upper branches. The identity
for x holds at the entrance to each level. -/
theorem climb {Q : List Nat} {m target : Nat}
    (lower : height (m-1) ≤ target) (upper : target < height m)
    (finish : ∀ x, 2 ≤ x → x ≤ width m+1 →
      x + height (m-1) = target+2 → GhostHalt ⟨m,Q,x⟩)
    (fuel j x : Nat) (hj : 2 ≤ j) (jm : j ≤ m) (f : m ≤ j+fuel)
    (lo : 2 ≤ x) (eq : x + height (j-1) = target + 2) :
    GhostHalt ⟨j,Q,x⟩ := by
  induction fuel generalizing j x with
  | zero =>
    obtain rfl : j=m := by omega
    have hh := height_prev (show 1 ≤ j by omega)
    exact finish x lo (by omega) eq
  | succ fuel ih =>
    by_cases e : j=m
    · subst j
      have hh := height_prev (show 1 ≤ m by omega)
      exact finish x lo (by omega) eq
    · have hh := height_prev (show 1 ≤ j by omega)
      have le := height_monotone (show j ≤ m-1 by omega)
      unfold width at hh
      have step : fibB j + 3 ≤ x := by omega
      refine .prev (.up _ _ _ (by omega) (by omega)) ?_
      apply ih
      · omega
      · omega
      · omega
      · omega
      · rw [Nat.add_sub_cancel]
        omega

theorem delay_zero_iff {m p : Nat} : delay m p = 0 ↔ height m % 2 = p := by
  rw [height_parity]
  unfold delay
  split
  · simp_all
  · split <;> simp_all

theorem cross_finish {m x target : Nat} {Q : List Nat}
    (hm : 2 ≤ m) (lo : 2 ≤ x) (hi : x ≤ width m+1)
    (eq : x + height (m-1) = target+2)
    (halt : GhostHalt (pending (m+delay m (target%2)) (delay m (target%2)) Q)) :
    GhostHalt ⟨m,Q,x⟩ := by
  have hh := height_prev (show 1 ≤ m by omega)
  by_cases e : delay m (target%2) = 0
  · have par := delay_zero_iff.mp e
    rw [e, Nat.add_zero] at halt
    change GhostHalt ⟨m,Q,width m⟩ at halt
    exact count_up hm lo (by omega) (by omega) (by omega) halt
  · have par := mt delay_zero_iff.mpr e
    rw [pending, if_neg e, Nat.add_sub_cancel] at halt
    exact count_up hm lo hi (by omega) (by omega) (go_over (by omega) halt)

/-- At equality, consume v+t. In all cases the first up row is mandatory. -/
theorem take_to_cross {n t v m : Nat} {Q : List Nat}
    (ready : Ready n t) (cross : Cross n t v m)
    (halt : GhostHalt (pending (m+waitFor n t v m) (waitFor n t v m) Q)) :
    GhostHalt ⟨n,(v+t)::Q,width n⟩ := by
  have hn := ready.1
  have ⟨gt,le,lt⟩ := cross
  unfold waitFor at halt
  rw [newBit_eq ready] at halt
  refine .prev (.take n (v+t) Q (by omega)) (.prev (.up _ _ _ (by omega) (by omega)) ?_)
  apply climb le lt (fun _ lo hi eq => cross_finish (by omega) lo hi eq halt) m
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.add_sub_cancel]
    omega

end Bell295
