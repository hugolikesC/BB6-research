import HydraTime

/- A conditional cross-check relating two physical outputs. In particular
   the final score, if it exists, determines a narrow interval for the
   runtime. No prediction of a failure of the balance condition is used. -/
namespace Audit.H
set_option autoImplicit false
set_option maxHeartbeats 800000
open Move

theorem large (n : Nat) (h : Safe n) (f : balance (n+1)<0) : 21 ≤ n := by
  have p := (failure_data n h f).1
  by_cases hn : 21 ≤ n
  · exact hn
  · have candidates : n=0 ∨ n=3 ∨ n=6 ∨ n=9 ∨ n=12 ∨ n=15 ∨ n=18 := by omega
    rcases candidates with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact False.elim ((by decide : ¬ balance _ < 0) f)

theorem linear (n : Nat) (h : 7 ≤ n) : 27 + 13*n ≤ x n := by
  induction h with
  | refl => decide
  | @step n k ih =>
    rw [x]
    omega

theorem xnext (n : Nat) : x (n+1) = x n + x n/2 := rfl

theorem square (n : Nat) (h : 12 ≤ n) : 8*(n*n) ≤ S n := by
  unfold S
  induction h with
  | refl => decide
  | @step n k ih =>
    have kn : 12 ≤ n := k
    have mul := Nat.mul_le_mul_right n k
    rw [xnext (n+1)]
    simp only [Nat.succ_mul, Nat.mul_succ]
    omega

theorem monotone (i j : Nat) (h : i ≤ j) : x i ≤ x j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [x]; omega

theorem early_even (n : Nat) : oddSum n + x (evens n) ≤ x n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := monotone _ _ (even_le n)
    rw [oddSum, evens, xnext n]
    split
    · rw [xnext (evens n)]; omega
    · rw [Nat.add_zero]; omega

theorem ending (n : Nat) (h : Safe n) (f : balance (n+1)<0) :
    38*(S n+3) ≤ 54*oddSum (n+1) := by
  have big := large n h f
  obtain ⟨m,e⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  subst n
  obtain ⟨_,p2,z,_⟩ := failure_data _ h f
  have s0 := h m (by omega)
  have s1 := h (m+1) (by omega)
  have p1 : x (m+1)%2≠0 := by
    rw [next] at z
    split at z <;> omega
  have p0 : x m%2≠0 := by
    rw [next,if_neg p1,next] at z
    split at z <;> omega
  have x1 := xnext m
  have x2 := xnext (m+1)
  change x (m+2) = x (m+1) + x (m+1)/2 at x2
  have x3 := xnext (m+2)
  have x0 := lower m
  unfold S
  rw [oddSum,if_neg p2,oddSum,if_neg p1,oddSum,if_neg p0]
  omega

theorem band (n : Nat) (h : Safe n) (f : balance (n+1)<0) :
    3*(S n*S n) + 13*S n < 5*time (n+1) ∧
    5*time (n+1) < 3*(S n*S n) + 15*S n := by
  obtain ⟨p,odd,z,_⟩ := failure_data n h f
  have big := large n h f
  have eq := stopped n h f
  constructor
  · have v := early_even (n+1)
    rw [evens,if_neg odd,show evens n+0=evens n from rfl] at v
    have u := linear (evens n) (by omega)
    have d : S n=x (n+1)-4 := rfl
    omega
  · have a := ending n h f
    have b := square n (by omega)
    have c := charges_eq n h
    have e : n*n = 9*(evens n*evens n) := by
      exact (congrArg (fun i : Nat => i*i) p).trans (Nat.mul_mul_mul_comm 3 (evens n) 3 (evens n))
    omega

/-- Convert a physical halt into the same bound with either final write. -/
theorem adjusted (w : Bool) (d : Move) (t score : Nat)
    (p : First (hydra w d) t) (sc : Score (run (hydra w d) t blank) score) :
    ∃ s : Nat, score + (1-w.toNat) = s ∧
      3*(s*s)+13*s < 5*t ∧ 5*t < 3*(s*s)+15*s := by
  have find (m : Nat) (bad : balance m < 0) : ∃ n, Safe n ∧ balance (n+1)<0 := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      cases m with
      | zero => exact False.elim ((by decide : ¬ balance 0 < 0) bad)
      | succ m =>
        by_cases h : Safe m
        · exact ⟨m,h,bad⟩
        unfold Safe at h
        simp only [Classical.not_forall,Classical.not_imp,Int.not_le] at h
        obtain ⟨i,le,neg⟩ := h
        exact ih i (by omega) neg
  have ex : ∃ m, balance m < 0 := by
    apply Classical.byContradiction
    intro h
    have a := (criterion w d).mpr (by
      intro n
      have e : ¬balance n<0 := fun he => h ⟨n,he⟩
      unfold balance at e
      omega)
    exact a t p.1
  obtain ⟨m,bad⟩ := ex
  obtain ⟨n,h,f⟩ := find m bad
  have a := first w d n h f
  have z : t = time (n+1) := by
    have u : ¬ t < time (n+1) := fun hu => a.1.2 _ hu p.1
    have v : ¬ time (n+1) < t := fun hv => p.2 _ hv a.1.1
    omega
  rw [z] at sc ⊢
  have k := unique_score sc a.2.2.2.2.2
  have b := lower (n+1)
  refine ⟨S n,?_,band n h f⟩
  unfold S
  cases w <;> simp at k ⊢ <;> omega

/-- All variables below denote the physical first halt and population.
    Applies to either direction when F0 writes 1. -/
theorem physical_band (d : Move) (t score : Nat)
    (p : First (hydra true d) t) (sc : Score (run (hydra true d) t blank) score) :
    3*(score*score)+13*score < 5*t ∧ 5*t < 3*(score*score)+15*score := by
  obtain ⟨s,e,a,b⟩ := adjusted true d t score p sc
  have eq : score = s := by simpa using e
  exact eq.symm ▸ (And.intro a b)

#print axioms physical_band
end Audit.H
