import gtime.Estimates
import score.Prefix295

/-!
A uniform allowance for all the times of Fibonacci climbs and the
small arguments at every row of a successful computation. This depends
on the terminal register and length, without using the live queue sum.
-/
namespace Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem b_increases {i j : Nat} (h : i ≤ j) : fibB i ≤ fibB j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (fibB_succ_gt _))

private theorem index_le (i : Nat) : i ≤ fibB i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.le_trans (Nat.succ_le_succ ih) (fibB_succ_gt i)

private theorem climb_bound (R : Nat) (big : 512 ≤ R) :
    ∀ i, fibB i ≤ R → climb i ≤ (i+1)*(512*(R*R))
  | 0, _ => by
    have h := Nat.mul_le_mul big big
    rw [climb]
    omega
  | 1, _ => by
    have h := Nat.mul_le_mul big big
    rw [climb]
    omega
  | i+2, h => by
    have u := fibB_succ_gt i
    have v : fibB (i+1) < fibB (i+2) := fibB_succ_gt (i+1)
    have ih := climb_bound R big i (by omega)
    have rs : R ≤ R*R := by
      simpa using Nat.mul_le_mul_left R (show 1 ≤ R by omega)
    have rr := Nat.mul_le_mul_left 50 (Nat.mul_le_mul h h)
    rw [climb,Nat.mul_assoc 50,show i+2+1=i+1+2 by omega,Nat.add_mul]
    omega

theorem in_fourth {R : Nat} (large : 512 ≤ R) : 2*R ≤ R^4 := by
  have a : R ≤ R*R := by
    simpa using Nat.mul_le_mul_left R (show 1 ≤ R by omega)
  rw [show R^4 = (R*R)*(R*R) by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]]
  exact Nat.mul_le_mul (by omega) a

theorem Frame.lower {M n j : Nat} (f : Frame M n) (le : j ≤ n) : Frame M j :=
  ⟨f.big,fun i h => f.width i (by omega),fun i h => f.time i (by omega)⟩

structure Fits (R : Nat) (s : Queue) : Prop where
  big : 512 ≤ R
  space : 20*register s + 100 ≤ R
  length : s.Q.length ≤ R

namespace Fits
variable {R : Nat} {s t : Queue} {E : List Nat}

theorem earlier (later : Fits R t) (step : Step s E t) : Fits R s := by
  have rank := step.envelope.1
  have len : s.Q.length ≤ t.Q.length := by
    cases step <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
  exact ⟨later.big,Nat.le_trans (by omega) later.space,Nat.le_trans len later.length⟩

theorem width (h : Fits R s) : fibB (s.n+4) ≤ R := by
  have r := h.space
  unfold register at r
  have a := fibB_succ_gt s.n
  have b : fibB (s.n+2) = fibB (s.n+1) + fibB s.n + 2 := rfl
  have c : fibB (s.n+3) = fibB (s.n+2) + fibB (s.n+1) + 2 := rfl
  have d : fibB (s.n+4) = fibB (s.n+3) + fibB (s.n+2) + 2 := rfl
  omega

theorem frame (h : Fits R s) : Frame (R^4) s.n := by
  have large := h.big
  have le := in_fourth large
  have wide := h.width
  refine ⟨by omega,?_,?_⟩
  · intro i hi
    exact Nat.le_trans (b_increases hi) (by omega)
  · intro i hi
    have small := Nat.le_trans (index_le (s.n+4)) wide
    have hi' : fibB i ≤ R := Nat.le_trans (b_increases (by omega)) wide
    have cap := Nat.mul_le_mul (show i+1 ≤ R by omega)
      (Nat.mul_le_mul_right (R*R) large)
    rw [show R^4 = R*(R*(R*R)) by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]]
    exact Nat.le_trans (climb_bound R large i hi') cap

theorem twice_width (h : Fits R s) : 2*fibB (s.n+2) ≤ R^4 :=
  Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans (b_increases (by omega)) h.width))
    (in_fourth h.big)

theorem input (h : Fits R s) : s.x ≤ R^4 := by
  have a := h.space
  unfold register at a
  have le := in_fourth h.big
  omega

theorem size (h : Fits R s) : s.Q.length ≤ R^4 := by
  have le := in_fourth h.big
  exact Nat.le_trans h.length (by omega)

end Fits

theorem full_list {Q : List Nat} {M : Nat} (h : Q.length ≤ M) :
    ListEstimate Q.sum M 1 0 1 Q := ⟨Estimate.ref _ _, Estimate.one _ h⟩

theorem tail_list {Q : List Nat} {M v : Nat} (h : (v::Q).length ≤ M) (hv : v ≤ M) :
    ListEstimate (v::Q).sum M 1 1 1 Q := by
  refine ⟨?_,Estimate.one _ (by rw [List.length_cons] at h; omega)⟩
  constructor <;> simp only [List.sum_cons,Nat.one_mul] <;> omega

#print axioms Fits.frame
end Bell295.Clock
