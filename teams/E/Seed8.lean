import Antihydra

/-!
Fixed-seed arithmetic for Team E. The two-sided factor count via the
Subspace Theorem is a separate written proof. This file checks (1),
both signs of the residue test, and the finite one-copy obstruction.
-/
namespace Antihydra.TeamE

def e (i : Nat) : Nat := x i % 2

theorem step_eq (i : Nat) : 2 * x (i+1) + e i = 3 * x i := by
  unfold e
  rw [x, H]
  omega

def numer : Nat → Nat
  | 0 => 0
  | n+1 => 3 * numer n + 2^n * e n

theorem telescoping (n : Nat) : 2^n * x n + numer n = 3^n * 8 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := congrArg (fun k => 2^n * k) (step_eq n)
    dsimp at h
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_left_comm (2^n) 3] at h
    rw [numer, Nat.pow_succ, Nat.pow_succ, Nat.mul_right_comm (3^n) 3]
    omega

theorem digit_bound (n : Nat) : numer n + 2^n ≤ 3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have he : e n ≤ 1 := by unfold e; omega
    have hm := Nat.mul_le_mul_left (2^n) he
    rw [numer, Nat.pow_succ, Nat.pow_succ]
    omega

theorem seed_gap (n : Nat) :
    7 * 3^n < 3^n * 8 - numer n ∧
    3^n * 8 - numer n ≤ 8 * 3^n ∧
    2^n ∣ 3^n * 8 - numer n := by
  have hx := telescoping n
  have hn := digit_bound n
  have hpos : 0 < 2^n := Nat.pow_pos (by decide)
  exact ⟨by omega, by omega, x n, by omega⟩

theorem cancel_three (n d : Nat) : 2^n ∣ 3*d ↔ 2^n ∣ d := by
  constructor
  · induction n generalizing d with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_comm (2^n) 2]
      intro h
      have h2 : 2 ∣ 3*d := Nat.dvd_trans (Nat.dvd_mul_right _ _) h
      have hd : 2 ∣ d := by omega
      obtain ⟨u,rfl⟩ := hd
      rw [Nat.mul_left_comm 3 2] at h
      exact Nat.mul_dvd_mul_left 2 (ih u (Nat.dvd_of_mul_dvd_mul_left (by decide) h))
  · intro h
    exact Nat.dvd_trans h (Nat.dvd_mul_left d 3)

def aligned (flip : Bool) (i j d : Nat) : Prop :=
  if flip then x i + x j = 1+d else x j = x i + d

def agrees (flip : Bool) (i j : Nat) : Prop :=
  if flip then e i + e j = 1 else e i = e j

def bitMatch (flip : Bool) (i j n : Nat) : Prop :=
  ∀ k, k < n → agrees flip (i+k) (j+k)

theorem first_bit (f : Bool) (i j d : Nat) (h : aligned f i j d) :
    agrees f i j ↔ 2 ∣ d := by
  cases f <;> simp [aligned,agrees,e] at * <;> omega

theorem next_pair (f : Bool) (i j d : Nat) (h : aligned f i j (2*d)) :
    aligned f (i+1) (j+1) (3*d) := by
  have ha := step_eq i
  have hb := step_eq j
  have he := (first_bit f i j _ h).mpr (Nat.dvd_mul_right 2 d)
  cases f <;> simp [aligned, agrees] at h he ⊢ <;> omega

theorem split_bits (f : Bool) (i j n : Nat) :
    bitMatch f i j (n+1) ↔ agrees f i j ∧ bitMatch f (i+1) (j+1) n := by
  constructor
  · intro h
    refine ⟨h 0 (by omega), ?_⟩
    intro t ht
    rw [Nat.add_right_comm i 1, Nat.add_right_comm j 1, Nat.add_assoc, Nat.add_assoc]
    exact h (t+1) (by omega)
  · rintro ⟨he, hr⟩ k hk
    cases k with
    | zero => exact he
    | succ t =>
      have h := hr t (by omega)
      rw [Nat.add_right_comm i 1, Nat.add_right_comm j 1, Nat.add_assoc, Nat.add_assoc] at h
      exact h

theorem residue_test (f : Bool) (i j n d : Nat) (ha : aligned f i j d) :
    bitMatch f i j n ↔ 2^n ∣ d := by
  induction n generalizing i j d with
  | zero => simp [bitMatch]
  | succ n ih =>
    rw [split_bits, first_bit f i j d ha, Nat.pow_succ, Nat.mul_comm (2^n) 2]
    constructor
    · rintro ⟨⟨u,rfl⟩,h⟩
      have h3 := (ih _ _ _ (next_pair f i j u ha)).mp h
      exact Nat.mul_dvd_mul_left 2 ((cancel_three n u).mp h3)
    · rintro ⟨v,rfl⟩
      rw [Nat.mul_assoc] at ha ⊢
      exact ⟨Nat.dvd_mul_right _ _, (ih _ _ _ (next_pair f i j (2^n*v) ha)).mpr
        ((cancel_three _ _).mpr (Nat.dvd_mul_right _ _))⟩

theorem grows {i j : Nat} (h : i < j) : x i < x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 : x j < x (j+1) := by
      have hb := x_bound j
      rw [x, H]
      omega
    by_cases hi : i = j
    · subst i; exact h1
    · exact Nat.lt_trans (ih (by omega)) h1

theorem one_copy (f : Bool) {i j n : Nat} (h : i < j)
    (hm : bitMatch f i j n) :
    2^(j+n) < (if f then 16 else 8) * 3^j := by
  have hlt := grows h
  have hi := x_bound i
  have hx := telescoping j
  let d := if f then x i + x j - 1 else x j - x i
  have hd : aligned f i j d ∧ 0 < d := by
    cases f <;> simp [d,aligned] <;> omega
  have hdiv := (residue_test f i j n d hd.1).mp hm
  have hle := Nat.le_of_dvd hd.2 hdiv
  rw [Nat.pow_add]
  cases f with
  | false =>
    have h1 : 2^n < x j := by simp [d] at hle; omega
    have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide : 0 < 2) (n := j))
    simp only [Bool.false_eq_true, if_false]
    omega
  | true =>
    have h1 : 2^n < 2 * x j := by simp [d] at hle; omega
    have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide : 0 < 2) (n := j))
    rw [Nat.mul_left_comm (2^j) 2] at h2
    simp only [if_true]
    omega

#print axioms seed_gap
#print axioms residue_test
#print axioms one_copy

end Antihydra.TeamE
