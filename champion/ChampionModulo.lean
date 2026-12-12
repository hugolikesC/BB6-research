import ChampionTime

/-! Modulo 2^(2^63-1), every W term from W_3 onwards becomes minus one.
    The arithmetic below stays in Nat throughout. -/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def Cong (m x y : Nat) : Prop := x%m = y%m

namespace Cong
variable {m x y u v z : Nat}

theorem same (m x : Nat) : Cong m x x := rfl

theorem ofEq (m : Nat) (h : x = y) : Cong m x y := h ▸ same m x

theorem chain (h : Cong m x y) (k : Cong m y z) : Cong m x z := Eq.trans h k

theorem flip (h : Cong m x y) : Cong m y x := Eq.symm h

theorem plus (h : Cong m x y) (k : Cong m u v) : Cong m (x+u) (y+v) := by
  unfold Cong at *
  rw [Nat.add_mod, Nat.add_mod y, h, k]

theorem times (h : Cong m x y) (k : Cong m u v) : Cong m (x*u) (y*v) := by
  unfold Cong at *
  rw [Nat.mul_mod, Nat.mul_mod y, h, k]

theorem scale (h : Cong m x y) (a : Nat) : Cong m (a*x) (a*y) := (same m a).times h

theorem cancel (h : Cong m (x+z) (y+z)) : Cong m x y := by
  cases m with
  | zero =>
    simp only [Cong, Nat.mod_zero] at h ⊢
    omega
  | succ m =>
    have k := h.plus (same (m+1) (z*m))
    rw [Nat.add_assoc, Nat.add_assoc y, Nat.add_comm z (z*m), ←Nat.mul_succ] at k
    unfold Cong at *
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at k
    exact k

theorem minusSquare (h : Cong m (x+1) 0) : Cong m (x*x) 1 := by
  have q := h.times (same m x)
  rw [Nat.add_mul, Nat.one_mul, Nat.zero_mul] at q
  have t := q.chain h.flip
  rw [Nat.add_comm x 1] at t
  exact t.cancel

theorem existsDiv (h : m ∣ x) : Cong m x 0 := by
  unfold Cong
  rw [Nat.mod_eq_zero_of_dvd h, Nat.zero_mod]
end Cong

theorem W_mono (r s : Nat) (hs : r ≤ s) : W r ≤ W s := by
  induction hs with
  | refl => exact Nat.le_refl _
  | @step s e ih => exact Nat.le_trans ih (G_ge _)

theorem P_high (i r : Nat) (h : i+1 ≤ r) : W i ≤ P r := by
  induction h with
  | refl => rw [P]; omega
  | @step r e ih => rw [P]; omega

theorem W_low (q m j : Nat) (seed : q = W 2) (modulus : m = 2^q) (h : 3 ≤ j) :
    Cong m (W j + 1) 0 := by
  cases j with
  | zero => contradiction
  | succ j =>
    rw [W, G, Nat.sub_add_cancel (pow2_pos _), modulus]
    apply Cong.existsDiv
    apply Nat.pow_dvd_pow
    rw [seed]
    exact W_mono 2 j (by omega)

theorem lowMoments (q m j : Nat) (seed : q = W 2) (modulus : m = 2^q) (h : 3 ≤ j) :
    Cong m (P j + j) (q+72) ∧ Cong m (Q j) (q*q+4002+j) ∧
    Cong m (12*V j + (6*(j*j) + 36*q + 1656)) (12*(j*q)+870*j) := by
  induction h with
  | refl =>
    have p : P 3 = 69+q := by rw [seed]; rfl
    have e : Q 3 = 4005+q*q := by rw [seed]; rfl
    have v : V 3 = 75 := rfl
    exact ⟨Cong.ofEq _ (by omega), Cong.ofEq _ (by omega), Cong.ofEq _ (by omega)⟩
  | @step j hj ih =>
    obtain ⟨p,e,v⟩ := ih
    have l := W_low q m j seed modulus hj
    refine ⟨?_,?_,?_⟩
    · rw [P, show P j + W j + j.succ = (P j + j) + (W j+1) by omega]
      exact p.plus l
    · rw [Q]
      exact e.plus l.minusSquare
    · have x := (v.plus (p.scale 12)).plus (Cong.same m 6)
      rw [V]
      apply Cong.chain _ x |>.chain
      · apply Cong.ofEq
        simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
      · apply Cong.ofEq
        simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega

theorem lowAtEight (q m j : Nat) (seed : q = W 2) (modulus : m = 2^q)
    (h : 3 ≤ j) (r : Cong m j 8) :
    Cong m (P j) (q+64) ∧ Cong m (P (j+1)) (q+63) ∧
    Cong m (Q (j+1)) (q*q+4011) ∧ Cong m (12*V j) (60*q+4920) := by
  obtain ⟨p,_,v⟩ := lowMoments q m j seed modulus h
  obtain ⟨p1,e1,_⟩ := lowMoments q m (j+1) seed modulus (by omega)
  have r1 : Cong m (j+1) 9 := r.plus (Cong.same _ 1)
  refine ⟨?_,?_,?_,?_⟩
  · exact ((Cong.same m (P j)).plus r.flip |>.chain p).cancel
  · exact ((Cong.same m (P (j+1))).plus r1.flip |>.chain p1).cancel
  · exact e1.chain ((Cong.same _ (q*q+4002)).plus r1)
  · have d := (((r.times r).scale 6).plus (Cong.same _ (36*q))).plus (Cong.same _ 1656)
    have g := ((r.times (Cong.same m q)).scale 12).plus (r.scale 870)
    have k := (((Cong.same _ (12*V j)).plus d.flip).chain v).chain g
    exact (k.chain (Cong.ofEq m (show 12*(8*q)+870*8 =
      (60*q+4920)+(6*(8*8)+36*q+1656) by omega))).cancel
end Champion
