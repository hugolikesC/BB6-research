import Bounds295

/-!
Map the six separation checks to the two families of thresholds.
The reader crosses at a Fibonacci difference. A special test needs
single Fibonacci numbers, one of them doubled.
-/
namespace Check295.Arith
open Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 600000

theorem correction : C = L+A-5*M := by decide +kernel
theorem positiveM : 0 ≤ M := by decide +kernel
theorem positiveP : 0 ≤ P := by decide +kernel

theorem sep_digits (b : Nat) (hb : 1 ≤ b ∧ b ≤ 3) :
    Sep (C+D b) ∧ Sep (C+D b-A) := by
  have ha : b=1 ∨ b=2 ∨ b=3 := by omega
  rcases ha with rfl|rfl|rfl
  · simp only [D, if_true, Int.add_zero]
    exact ⟨sep1,sep1'⟩
  · exact ⟨sep2,sep2'⟩
  · exact ⟨sep3,sep3'⟩

theorem far_simple (b e : Nat) (u a : Int) (hb : 1 ≤ b ∧ b ≤ 3)
    (hu : 5 ≤ u) (hv : u ≤ H+5) : Far (u*M-A+a*P-target b e) := by
  rw [show u*M-A+a*P-target b e = (u-5)*M-(C+D b)-((e:Int)-a)*P by
    unfold target
    rw [correction,Int.sub_mul,Int.sub_mul]
    omega]
  exact separated (sep_digits b hb).1 _ _ (by omega) (by omega)

theorem far_shifted (b e : Nat) (u : Int) (hb : 1 ≤ b ∧ b ≤ 3)
    (hu : 5 ≤ u) (hv : u ≤ H+5) : Far (u*M-target b e) := by
  rw [show u*M-target b e = (u-5)*M-(C+D b-A)-(e:Int)*P by
    unfold target
    rw [correction,Int.sub_mul]
    omega]
  exact separated (sep_digits b hb).2 _ _ (by omega) (by omega)

theorem near_general (i j : Nat) (hi : 20000 ≤ i) (hh : i ≤ H) (hj : j ≤ 5) :
    Near (if j=0 then fib i else fib (i+j) - fib i) ((i:Int)*M+shift j) := by
  have hx := near_series j (i-20000) hj (by omega)
  unfold series at hx
  rw [Nat.add_sub_of_le hi] at hx
  exact hx

theorem dir_fib {e margin v : Nat} {m : Mark}
    (hb : 1 ≤ m.bits ∧ m.bits ≤ 3) (hm : margin ≤ H)
    (hc : Covers q margin e m v) (i a : Nat) (hi : 20000 ≤ i) (hh : i ≤ H) :
    Dir v (fib i*2^a) ((i:Int)*M-A+(a:Int)*P-target m.bits e) := by
  have hx : Near (fib i) ((i:Int)*M-A) := by
    have hv := near_general i 0 hi hh (by decide)
    simpa only [if_true,shift,Int.sub_eq_add_neg] using hv
  exact directional hb hm hc (hx.scale a)
    (far_simple m.bits e i a hb (by omega) (by omega))

theorem center_eq (n j b e : Nat) :
    ((n+5:Nat):Int)*M+shift j-target b e = phase n e + A + shift j - D b := by
  unfold target phase
  rw [correction,Int.ofNat_add,Int.add_mul]
  omega

theorem far_last (n b e : Nat) (hb : 1 ≤ b ∧ b ≤ 3) (hy : 0 ≤ phase n e) :
    Far (((n+5:Nat):Int)*M+shift 5-target b e) := by
  rw [center_eq]
  have hk : G ≤ A+last-D b := by
    have ha : b=1 ∨ b=2 ∨ b=3 := by omega
    rcases ha with rfl|rfl|rfl <;> decide +kernel
  right
  rw [show shift 5 = last by rfl]
  omega

theorem far_diff (n j b e : Nat) (hb : 1 ≤ b ∧ b ≤ 3)
    (hn : 48000 ≤ n) (hn' : n+100 ≤ H) (hj : 1 ≤ j ∧ j ≤ 5)
    (hy : 0 ≤ phase n e) :
    Far (((n+5:Nat):Int)*M+shift j-target b e) := by
  have ha : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · have hg := far_simple b e (((n+5:Nat):Int)-1) 0 hb (by omega) (by omega)
    rw [Int.sub_mul,Int.one_mul,Int.zero_mul] at hg
    rw [shift]
    unfold Far at *
    omega
  · have hg := far_simple b e (((n+5:Nat):Int)+1) 0 hb (by omega) (by omega)
    rw [Int.add_mul,Int.one_mul,Int.zero_mul] at hg
    rw [shift]
    unfold Far at *
    omega
  · have hg := far_simple b e (((n+5:Nat):Int)+1) 1 hb (by omega) (by omega)
    rw [Int.add_mul,Int.one_mul,Int.one_mul] at hg
    rw [shift]
    unfold Far at *
    omega
  · have hg := far_shifted b e (((n+5:Nat):Int)+2) hb (by omega) (by omega)
    rw [Int.add_mul] at hg
    rw [shift]
    exact hg
  · exact far_last n b e hb hy

theorem dir_diff {n e margin v : Nat} {m : Mark}
    (hn : 48000 ≤ n) (hn' : n+100 ≤ H)
    (hb : 1 ≤ m.bits ∧ m.bits ≤ 3) (hm : margin ≤ H)
    (hc : Covers q margin e m v) (hy : 0 ≤ phase n e)
    (j : Nat) (hj : 1 ≤ j ∧ j ≤ 5) :
    Dir v (fib (n+5+j) - fib (n+5)) (phase n e + A + shift j - D m.bits) := by
  have hg := far_diff n j m.bits e hb hn hn' hj hy
  have hx := near_general (n+5) j (by omega) (by omega) hj.2
  rw [if_neg (by omega : j ≠ 0)] at hx
  rw [← center_eq]
  exact directional hb hm hc hx hg

end Check295.Arith
