import Std

/-!
A pure natural-number logarithm certificate. No Real data type, trusted numerical
library or native code is needed. A log bound L for a/b at precision t means
2^L b^(2^t) ≤ a^(2^t). The checker uses only t rounds of downward squaring.
-/
namespace Check295.Arith

def lower : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, e => e
  | t+1, d, x, e =>
    let y := x*x/d
    if 2*d ≤ y then lower t d (y/2) (e*2+1)
    else lower t d y (e*2)

def approx (t d a b e : Nat) : Nat :=
  lower t d (a*d/(2^e*b)) e

theorem square_lower (d x e : Nat) (hp : 0 < d) (hb : d ≤ x) :
    d ≤ x*x/d ∧ (2^(e*2)*(x*x/d))*d ≤ (2^e*x)^2 := by
  constructor
  · exact (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_le_mul hb hb)
  · rw [Nat.mul_assoc, Nat.mul_pow, Nat.pow_mul, Nat.pow_two x]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem carry_lower (d v e : Nat) (hv : 2*d ≤ v) :
    d ≤ v/2 ∧ 2^(e*2+1)*(v/2) ≤ 2^(e*2)*v := by
  constructor
  · omega
  · rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem lower_bound (t d x e : Nat) (hp : 0 < d) (hb : d ≤ x) :
    2^(lower t d x e)*d^(2^t) ≤ (2^e*x)^(2^t) := by
  induction t generalizing x e with
  | zero =>
    simp only [lower, Nat.pow_zero, Nat.pow_one]
    exact Nat.mul_le_mul_left _ hb
  | succ t ih =>
    have step (l j : Nat) (hl : d ≤ l) (hj : (2^j*l)*d ≤ (2^e*x)^2) :
        2^(lower t d l j)*d^(2^(t+1)) ≤ (2^e*x)^(2^(t+1)) := by
      rw [show 2^(t+1) = 2^t+2^t by rw [Nat.pow_succ]; omega,
          Nat.pow_add, ← Nat.mul_assoc]
      have h := Nat.mul_le_mul_right (d^(2^t)) (ih l j hl)
      apply Nat.le_trans h
      rw [← Nat.mul_pow, ← Nat.two_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left hj _
    obtain ⟨ha,hv⟩ := square_lower d x e hp hb
    rw [lower]
    split
    next h =>
      obtain ⟨hc,hd⟩ := carry_lower d _ e h
      exact step _ _ hc (Nat.le_trans (Nat.mul_le_mul_right d hd) hv)
    next => exact step _ _ ha hv

theorem approx_lb (t d a b e : Nat) (hp : 0 < d) (hb : 0 < b) (ha : 2^e*b ≤ a) :
    2^(approx t d a b e)*b^(2^t) ≤ a^(2^t) := by
  have hm : d ≤ a*d/(2^e*b) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.two_pow_pos _) hb)).mpr
    rw [Nat.mul_comm d]
    exact Nat.mul_le_mul_right _ ha
  have h := lower_bound t d _ e hp hm
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2^t) hp)
  rw [Nat.mul_right_comm, approx]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  rw [Nat.mul_right_comm (2^e), Nat.mul_comm _ (a*d/(2^e*b))]
  exact Nat.div_mul_le_self _ _

def Fits (x y p l u : Nat) : Prop :=
  2^l*y^p ≤ x^p ∧ x^p ≤ 2^u*y^p

theorem certify (t d a b e s l u : Nat) (hp : 0 < d) (hb : 0 < b)
    (ha : 2^e*b ≤ a) (hs : a ≤ 2^s*b)
    (hl : l ≤ approx t d a b e)
    (hu : s*2^t ≤ approx t d (2^s*b) a 0 + u) :
    Fits a b (2^t) l u := by
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.two_pow_pos 1) hl))
      (approx_lb t d a b e hp hb ha)
  · have ha' := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos e) hb) ha
    have hv := approx_lb t d (2^s*b) a 0 hp ha' (by simpa)
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (approx t d (2^s*b) a 0))
    apply Nat.le_trans hv
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.two_pow_pos 1) hu)

end Check295.Arith
