import Log295

/-!
Exact integer implementation of a short near-one binomial expansion.
At index j the complete ratio is num d n j / den d n j. We prove its
identity at j=0 without constructing factorials or an infinite series.
-/
namespace Check295.Arith
set_option autoImplicit false
set_option maxHeartbeats 600000

def den (d : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n+1,j => d*(j+1)*den d n (j+1)

def num (d : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,j => den d (n+1) j + (n+1)*num d n (j+1)

theorem den_pos {d : Nat} (hd : 0<d) (n j : Nat) : 0 < den d n j := by
  induction n generalizing j with
  | zero => simp [den]
  | succ n ih =>
    rw [den]
    exact Nat.mul_pos (Nat.mul_pos hd (Nat.succ_pos _)) (ih _)

theorem den_next (d n j : Nat) : den d (n+1) j = d*(j+n+1)*den d n j := by
  induction n generalizing j with
  | zero => simp [den]
  | succ n ih =>
    rw [den.eq_2 d j (n+1), ih (j+1), den.eq_2 d j n]
    rw [show j+1+n+1=j+(n+1)+1 by omega]
    ac_rfl

theorem num_next (d n j : Nat) :
    (d+1)*num d n j = d*den d n j + num d n (j+1) := by
  induction n generalizing j with
  | zero => simp [den,num]
  | succ n ih =>
    rw [num.eq_2 d j n, Nat.mul_add (d+1), Nat.mul_left_comm (d+1) (n+1),
        ih (j+1), Nat.mul_add (n+1) (d*den d n (j+1)), num.eq_2 d (j+1) n,
        den_next d n (j+1), Nat.add_mul d 1]
    rw [show j+1+n+1 = (j+1)+(n+1) by omega,
        Nat.mul_add d (j+1), Nat.add_mul (d*(j+1)), ← den.eq_2 d j n,
        Nat.mul_comm d (n+1), Nat.mul_assoc (n+1) d]
    simp only [Nat.succ_eq_add_one]
    omega

theorem num_first (d n : Nat) :
    num d (n+1) 0 = (n+1)*(d+1)*num d n 0 := by
  rw [Nat.mul_assoc, num_next, Nat.mul_add (n+1), num.eq_2 d 0 n, den_next d n 0]
  simp only [Nat.zero_add,Nat.mul_one]
  ac_rfl

theorem ratio_id (d n : Nat) :
    num d n 0 * d^n = den d n 0 * (d+1)^n := by
  induction n with
  | zero => simp [num,den]
  | succ n ih =>
    rw [num_first,den_next,Nat.zero_add,Nat.pow_succ,Nat.pow_succ]
    calc
      _ = (n+1)*(d+1)*d*(num d n 0*d^n) := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl

theorem num_low (d n j : Nat) : den d n j ≤ num d n j := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => rw [num]; omega

theorem num_high (d n j : Nat) (h : 2*n ≤ d) : num d n j ≤ 2*den d n j := by
  induction n generalizing j with
  | zero => simp [num,den]
  | succ n ih =>
    have h1 := Nat.mul_le_mul_left (n+1) (ih (j+1) (by omega))
    rw [← Nat.mul_assoc, Nat.mul_comm (n+1) 2] at h1
    have h2 := Nat.mul_le_mul_right (den d n (j+1)) (Nat.le_trans h
      (Nat.le_mul_of_pos_right d (Nat.succ_pos j)))
    rw [num, den]
    rw [Nat.succ_eq_add_one j] at h2
    omega

/-- Fixed-point scale u. A truncation contains at most k recursive terms. -/
def binLo (d u : Nat) : Nat → Nat → Nat → Nat
 | 0,_,_ => u
 | k+1,n,j => u + n*binLo d u k (n-1) (j+1)/(d*(j+1))

def binHi (d u : Nat) : Nat → Nat → Nat → Nat
 | 0,_,_ => 2*u
 | k+1,n,j => u + n*binHi d u k (n-1) (j+1)/(d*(j+1)) + 1

theorem bin_lo (d u k n j : Nat) :
    binLo d u k n j * den d n j ≤ u*num d n j := by
  induction k generalizing n j with
  | zero => exact Nat.mul_le_mul_left _ (num_low _ _ _)
  | succ k ih =>
    cases n with
    | zero => simp [binLo,den,num]
    | succ n =>
      rw [binLo,Nat.add_mul,num,Nat.mul_add u,Nat.succ_sub_one]
      apply Nat.add_le_add_left
      rw [den,Nat.mul_left_comm u (n+1),← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (ih _ _)

theorem ceil_ge (x d : Nat) (hd : 0 < d) : x ≤ (x/d+1)*d := by
  exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _))

theorem bin_hi (d u k n j : Nat) (hd : 0<d) (h : 2*n ≤ d) :
    u*num d n j ≤ binHi d u k n j * den d n j := by
  induction k generalizing n j with
  | zero =>
    rw [binHi,Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (num_high _ _ _ h)
  | succ k ih =>
    cases n with
    | zero => simp [binHi,num,den]
    | succ n =>
      rw [binHi,Nat.add_assoc, Nat.add_mul, num,Nat.mul_add,Nat.succ_sub_one]
      apply Nat.add_le_add_left
      rw [den,Nat.mul_left_comm u (n+1)]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (ih n _ (by omega)))
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (ceil_ge _ _ (Nat.mul_pos hd (Nat.succ_pos _)))

end Check295.Arith
