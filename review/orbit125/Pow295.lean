import Binom295

/-! Lift a short expansion by repeated squaring and compare powers in
the common base (d+1)/d. -/
namespace Check295.Arith
set_option autoImplicit false
set_option maxHeartbeats 600000

def sqLo (u : Nat) : Nat → Nat → Nat
 | 0,x => x
 | j+1,x => sqLo u j (x*x/u)

def sqHi (u : Nat) : Nat → Nat → Nat
 | 0,x => x
 | j+1,x => sqHi u j (x*x/u+1)

theorem bin_lo0 (d u k n : Nat) (hd : 0<d) :
    binLo d u k n 0*d^n ≤ u*(d+1)^n := by
  apply Nat.le_of_mul_le_mul_right _ (den_pos hd n 0)
  rw [Nat.mul_right_comm, Nat.mul_right_comm u, Nat.mul_assoc u _ ((d+1)^n),
    ← ratio_id, ← Nat.mul_assoc u]
  exact Nat.mul_le_mul_right _ (bin_lo d u k n 0)

theorem bin_hi0 (d u k n : Nat) (hd : 0<d) (h : 2*n ≤ d) :
    u*(d+1)^n ≤ binHi d u k n 0*d^n := by
  apply Nat.le_of_mul_le_mul_right _ (den_pos hd n 0)
  rw [Nat.mul_right_comm u, Nat.mul_assoc u _ ((d+1)^n), ← ratio_id,
      ← Nat.mul_assoc u, Nat.mul_right_comm (binHi d u k n 0)]
  exact Nat.mul_le_mul_right _ (bin_hi d u k n 0 hd h)

theorem lo_square {x d n u : Nat} (hu : 0<u) (h : x*d^n ≤ u*(d+1)^n) :
    (x*x/u)*d^(n*2) ≤ u*(d+1)^(n*2) := by
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [Nat.mul_right_comm, Nat.mul_right_comm u]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
  rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_two, Nat.pow_two,
      Nat.mul_mul_mul_comm x, Nat.mul_mul_mul_comm u]
  exact Nat.mul_le_mul h h

theorem hi_square {x d n u : Nat} (hu : 0<u) (h : u*(d+1)^n ≤ x*d^n) :
    u*(d+1)^(n*2) ≤ (x*x/u+1)*d^(n*2) := by
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [Nat.mul_right_comm u, Nat.mul_right_comm (x*x/u+1)]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (ceil_ge (x*x) u hu))
  rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_two, Nat.pow_two,
      Nat.mul_mul_mul_comm x, Nat.mul_mul_mul_comm u]
  exact Nat.mul_le_mul h h

theorem sq_lo {u d : Nat} (hu : 0<u) (r x n : Nat) (h : x*d^n ≤ u*(d+1)^n) :
    sqLo u r x*d^(n*2^r) ≤ u*(d+1)^(n*2^r) := by
  induction r generalizing x n with
  | zero => simpa [sqLo]
  | succ r ih =>
    rw [sqLo,Nat.pow_succ, Nat.mul_comm (2^r), ← Nat.mul_assoc]
    exact ih _ _ (lo_square hu h)

theorem sq_hi {u d : Nat} (hu : 0<u) (r x n : Nat) (h : u*(d+1)^n ≤ x*d^n) :
    u*(d+1)^(n*2^r) ≤ sqHi u r x*d^(n*2^r) := by
  induction r generalizing x n with
  | zero => simpa [sqHi]
  | succ r ih =>
    rw [sqHi,Nat.pow_succ, Nat.mul_comm (2^r), ← Nat.mul_assoc]
    exact ih _ _ (hi_square hu h)

def Encloses (d r a b l h : Nat) :=
  (d+1)^(l*2^r)*b ≤ a*d^(l*2^r) ∧
  a*d^(h*2^r) ≤ (d+1)^(h*2^r)*b

theorem enclose (d u k r a b l h : Nat)
    (hd : 0<d) (hu : 0<u) (hl : 2*l ≤ d)
    (h1 : sqHi u r (binHi d u k l 0)*b ≤ a*u)
    (h2 : a*u ≤ sqLo u r (binLo d u k h 0)*b) :
    Encloses d r a b l h := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hu
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm u a]
    apply Nat.le_trans (Nat.mul_le_mul_right b (sq_hi hu r _ _ (bin_hi0 d u k l hd hl)))
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ h1
  · apply Nat.le_of_mul_le_mul_left _ hu
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm u a]
    apply Nat.le_trans (Nat.mul_le_mul_right _ h2)
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (sq_lo hu r _ _ (bin_lo0 d u k h hd))

theorem merge_ratio (d m n x y a b : Nat)
    (hd : 0 < d) (hm : m ≤ n)
    (hx : x*d^m ≤ (d+1)^m*y) (ha : (d+1)^n*b ≤ a*d^n) :
    x*b ≤ a*y := by
  have hx' : x*d^n ≤ (d+1)^n*y := by
    obtain ⟨j,hj⟩ := Nat.le.dest hm
    rw [← hj, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm _ _ y]
    exact Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.le_succ _) _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=n) hd)
  rw [Nat.mul_right_comm, Nat.mul_right_comm a y]
  apply Nat.le_trans (Nat.mul_le_mul_right b hx')
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ ha

theorem enclose_fits {d r a b j k lo hi p l h : Nat}
    (hd : 0<d) (h2 : Encloses d r 2 1 j k) (ha : Encloses d r a b lo hi)
    (hl : k*l ≤ lo*p) (hh : hi*p ≤ j*h) :
    Fits a b p l h := by
  have lower := Nat.pow_le_pow_left ha.1 p
  have upper := Nat.pow_le_pow_left ha.2 p
  have twoLo := Nat.pow_le_pow_left h2.1 h
  have twoHi := Nat.pow_le_pow_left h2.2 l
  simp only [Nat.mul_pow, Nat.one_pow, ← Nat.pow_mul] at lower upper twoLo twoHi
  rw [Nat.mul_right_comm lo (2^r) p] at lower
  rw [Nat.mul_right_comm hi (2^r) p] at upper
  rw [Nat.mul_right_comm j (2^r) h] at twoLo
  rw [Nat.mul_right_comm k (2^r) l] at twoHi
  constructor
  · simpa only [Nat.mul_one] using
      merge_ratio d _ _ _ _ _ _ hd (Nat.mul_le_mul_right (2^r) hl) twoHi lower
  · simpa only [Nat.mul_one] using
      merge_ratio d _ _ _ _ _ _ hd (Nat.mul_le_mul_right (2^r) hh) upper twoLo

end Check295.Arith
