import ChampionCore

/-! Little-endian binary counters, with time accounting for all carries. -/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096
local notation "o" => false
local notation "i" => true

def val : Tape → Nat
  | [] => 0
  | o :: w => 2 * val w
  | i :: w => 2 * val w + 1

def pop : Tape → Nat
  | [] => 0
  | o :: w => pop w
  | i :: w => pop w + 1

def tz : Tape → Nat
  | [] => 0
  | o :: w => tz w + 1
  | i :: _ => 0

def dec : Tape → Tape
  | [] => []
  | o :: w => i :: dec w
  | i :: w => o :: w

def digits : Tape → Tape
  | [] => []
  | o :: w => u ++ digits w
  | i :: w => d ++ digits w

theorem pop_le (w : Tape) : pop w ≤ val w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x w ih => cases x <;> simp [pop, val] <;> omega

theorem dec_info (w : Tape) (pos : 0 < val w) :
    val w = val (dec w) + 1 ∧ (dec w).length = w.length ∧
    pop (dec w) + 1 = pop w + tz w := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    cases x
    · simp only [val] at pos
      obtain ⟨h, k, p⟩ := ih (by omega)
      simp only [dec, val, pop, tz, List.length_cons]
      omega
    · simp [dec, val, pop, tz]

theorem zero_info (w : Tape) (z : val w = 0) :
    digits w = ones (3*w.length) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x
    · simp only [val] at z
      rw [digits, ih (by omega), List.length_cons, show 3*(w.length+1) = 3+3*w.length by omega,
          ones_add]
      rfl
    · simp [val] at z

def G (n : Nat) := 2^n - 1

theorem pow2_pos (n : Nat) : 0 < 2^n := Nat.pow_pos (by decide)

theorem val_ones_aux (n : Nat) (w : Tape) :
    val (ones n ++ w) + 1 = 2^n * (val w + 1) := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones_succ, List.cons_append, val, Nat.pow_succ, Nat.mul_comm (2^n), Nat.mul_assoc, ←ih]
    omega

theorem val_ones (n : Nat) : val (ones n) = G n := by
  have h := val_ones_aux n []
  simp [val] at h
  unfold G
  omega

theorem pop_ones (n : Nat) : pop (ones n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ones_succ, pop, ih]

theorem decrement (w l r : Tape) (pos : 0 < val w) :
    Goes (E0 (digits w ++ l) r) (4 + 12*tz w) (C1 (digits (dec w) ++ l) r) := by
  induction w generalizing r with
  | nil => contradiction
  | cons x w ih =>
    cases x
    · simp only [val] at pos
      have h := (leftSweep (digits w ++ l) r 3).thenRun (ih (u ++ r) (by omega))
      have h := h.thenRun (backOne _ r)
      rw [digits, dec, digits, tz, List.append_assoc, List.append_assoc]
      exact h.time (by omega)
    · rw [digits, dec, digits, tz, List.append_assoc, List.append_assoc]
      exact flipOne _ _

theorem oneCount (w l : Tape) (b : Nat) (pos : 0 < val w) :
    Goes (E0 (digits w ++ l) (rc b)) (48 + 12*tz w + 12*b)
         (E0 (digits (dec w) ++ l) (rc (b+1))) := by
  exact ((decrement w l (rc b) pos).thenRun (rightTail _ (b+1))).time (by omega)

def drainTime (w : Tape) (b : Nat) :=
  (val w * val w)*6 + 54*val w + (val w*b)*12 - 12*pop w

theorem drainTime_succ (w : Tape) (b : Nat) (pos : 0 < val w) :
    (48 + 12*tz w + 12*b) + drainTime (dec w) (b+1) = drainTime w b := by
  obtain ⟨h, _, p⟩ := dec_info w pos
  have h1 := pop_le w
  have h2 := pop_le (dec w)
  unfold drainTime
  simp only [h, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem drain_aux (n : Nat) (w l : Tape) (b : Nat) (hn : val w = n) :
    Goes (E0 (digits w ++ l) (rc b)) (drainTime w b)
      (E0 (ones (3*w.length) ++ l) (rc (b+n))) := by
  induction n generalizing w b with
  | zero =>
    have hp : pop w = 0 := by have := pop_le w; omega
    rw [zero_info w hn, drainTime, hn, hp, Nat.zero_mul b]
    rfl
  | succ n ih =>
    have pos : 0 < val w := by omega
    obtain ⟨h, e, _⟩ := dec_info w pos
    have k := (oneCount w l b pos).thenRun (ih (dec w) (b+1) (by omega))
    rw [e, show b+1+n = b+n.succ by omega] at k
    exact k.time (drainTime_succ w b pos)

def gain (b : Nat) := (G b * G b)*6 + 54*G b - 12*b

theorem fullDrain (l : Tape) (b : Nat) :
    Goes (E0 (digits (ones b) ++ l) (rc 0)) (gain b)
      (E0 (ones (3*b) ++ l) (rc (G b))) := by
  have k := drain_aux (G b) (ones b) l 0 (val_ones b)
  have len : (ones b).length = b := List.length_replicate ..
  rw [len, Nat.zero_add, drainTime, val_ones, pop_ones] at k
  exact k.time (by simp [gain])

theorem triples (l r : Tape) (b : Nat) :
    Goes (C1 l (ones (3*b) ++ r)) (3*b) (C1 (digits (ones b) ++ l) r) := by
  induction b generalizing l with
  | zero => rfl
  | succ b ih =>
    have k := (backOne l (ones (3*b) ++ r)).thenRun (ih (d ++ l))
    have h : digits (ones b) ++ d = d ++ digits (ones b) := by
      clear ih k
      induction b with
      | zero => rfl
      | succ b ih =>
        rw [ones_succ, digits, List.append_assoc, ih]
    rw [ones_succ, digits, show 3*(b+1) = 3+3*b by omega, ones_split, ←h, List.append_assoc]
    exact k

theorem tailDrain (l : Tape) (b : Nat) :
    Goes (C1 l (ones (3*(b+1)))) (3*b+32+gain b)
      (E0 (ones (3*b) ++ l) (rc (G b))) := by
  have t (p : Tape) : Goes (C1 p (ones 3)) 32 (E0 p (rc 0)) := by rfl
  have k := ((triples l (ones 3) b).thenRun (t _)).thenRun (fullDrain l b)
  rw [show 3*(b+1) = 3*b+3 by omega, ones_add]
  exact k
end Champion
