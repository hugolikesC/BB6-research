import HydraOrbit

/- One large square suffices to recover any valid checkpoint time. The
   identity also accounts for stopping partway through a failing odd round. -/
namespace Audit.H
set_option autoImplicit false
set_option maxHeartbeats 600000
open Q Move

def oddSum : Nat → Nat
  | 0 => 0
  | n+1 => oddSum n + if x n % 2 = 0 then 0 else x n / 2

def charges : Nat → Nat
  | 0 => 0
  | n+1 => charges n + if x n % 2 = 0 then (balance n).toNat else 0

def indices : Nat → Nat
  | 0 => 0
  | n+1 => indices n + if x n % 2 = 0 then n else 0

theorem even_le (n : Nat) : evens n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [evens]; split <;> omega

theorem charges_eq (n : Nat) (h : Safe n) :
    10*charges n + 10*indices n + 15*evens n = 15*(evens n*evens n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    rw [charges, indices, evens]
    split
    · unfold balance at *
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at k ⊢
      omega
    · simpa using k

def NormalTime (n : Nat) : Prop :=
  5*time n + 137 + 5*evens n + 35*(n-evens n) + 6*oddSum n =
  3*(x n*x n) + 10*charges n

theorem exact_time (n : Nat) (h : Safe n) : NormalTime n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have safe := h (n+1) (by omega)
    have lo := lower n
    have le := even_le n
    unfold NormalTime at prev ⊢
    rw [time,x,evens,charges,oddSum]
    let u := x n/2
    have u2 := Nat.mul_le_mul (show 4 ≤ u by unfold u; omega) (show 4 ≤ u by unfold u; omega)
    by_cases he : x n % 2 = 0
    · have h0 : x n=2*u := by unfold u; omega
      have e : cost (x n) (balance n).toNat=3*(u*u)+2*(balance n).toNat-1 := by
        unfold cost
        simp only [if_pos he]; rfl
      simp only [he,if_true,e]
      rw [show x n/2=u from rfl, h0]
      rw [h0] at prev
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm u 2] at prev ⊢
      omega
    · have h0 : x n=2*u+1 := by unfold u; omega
      rw [next,if_neg he] at safe
      have e : cost (x n) (balance n).toNat=3*(u*u)-7 := by
        unfold cost
        simp only [if_neg he,if_neg (show (balance n).toNat≠0 by omega)]
        rfl
      simp only [he,if_false,e]
      rw [show x n/2=u from rfl, h0]
      rw [h0] at prev
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
        Nat.mul_left_comm u 2] at prev ⊢
      omega

theorem telescope (n : Nat) (h : Safe n) :
    5*time n + 137 + 20*evens n + 10*indices n + 35*(n-evens n) + 6*oddSum n =
      3*(x n*x n) + 15*(evens n*evens n) := by
  have e := charges_eq n h
  have t := exact_time n h
  unfold NormalTime at t
  omega

/-- The score if the final action writes 1. -/
def S (n : Nat) := x (n+1)-4

theorem failure_data (n : Nat) (h : Safe n) (f : balance (n+1) < 0) :
    n = 3*evens n ∧ x n%2 ≠ 0 ∧ balance n = 0 ∧
    3*(x n/2) = S n+3 := by
  have safe := h n (by omega)
  rw [next] at f
  have lo := lower n
  split at f
  · omega
  next odd =>
    unfold S
    rw [x]
    unfold balance at *
    omega

theorem stopped (n : Nat) (h : Safe n) (f : balance (n+1) < 0) :
    5*time (n+1) + 134 + 25*n + 6*oddSum (n+1) =
      3*(S n*S n) + 19*S n + 10*charges n := by
  obtain ⟨div3,odd,z,e⟩ := failure_data n h f
  have t := exact_time n h
  unfold NormalTime at t
  let k := x n / 2 - 3
  have lo := lower n
  have p : x n = 2*k+7 := by unfold k; omega
  have c : cost (x n) (balance n).toNat=3*(k*k)+15*k+12 := by
    rw [z,p]
    exact (costs k 0).2.2
  rw [time,c,oddSum,if_neg odd,show S n=3*k+6 by unfold k; omega]
  rw [p] at t
  rw [show x n / 2 = k+3 by unfold k; omega]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm k 2,
    Nat.mul_left_comm k 3,Nat.mul_left_comm k 6,Nat.mul_left_comm k 7,
    Nat.mul_comm k 2,Nat.mul_comm k 3,Nat.mul_comm k 6,Nat.mul_comm k 7] at t ⊢
  omega

#print axioms telescope
#print axioms stopped
end Audit.H
