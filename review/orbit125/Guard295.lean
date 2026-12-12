import Threshold295

/-!
Comparison at the queued zero tests. Apart from the terminal condition,
the two strict inequalities at each boundary exclude the three exceptional
strips that have no transition in the underlying queue.
-/
namespace Check295.Arith
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 600000

theorem fib_eq (i : Nat) : Check295.Arith.fib i = Bell295.fib i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases i with _|_|k
    · rfl
    · rfl
    · rw [recur, Bell295.fib, ih k (by omega), ih (k+1) (by omega), Nat.add_comm]

theorem width_eq (i : Nat) : fibB i+2 = Check295.Arith.fib (i+3) := by
  rw [fib_eq]
  exact B_fib i

theorem level_eq (i : Nat) : height i+i = Check295.Arith.fib (i+5) := by
  exact (height_B i).trans (width_eq (i+2))

theorem hit_iff {t b : Nat} {y : Int} (ht : 0 < t)
    (hb : 1 ≤ b ∧ b ≤ 3) (hy : (t:Int)*M ≤ y) :
    hit b t y ↔ y-(t:Int)*M+M+P-D b < 0 := by
  have hp : 0 ≤ M+P := by decide +kernel
  have hd : D3 ≤ M+P := by decide +kernel
  have ha : b=1 ∨ b=2 ∨ b=3 := by omega
  rcases ha with rfl|rfl|rfl
  · rw [show D 1=0 by decide +kernel]
    unfold hit
    omega
  · rw [show D 2=D3 by decide +kernel]
    unfold hit
    omega
  · rw [show D 3=D7 by decide +kernel]
    unfold hit
    omega

theorem special_eq (n e t j b : Nat) (ht : t ≤ n) :
    ((n-t+1+j+5:Nat):Int)*M-A+(1:Int)*P-target b e =
      phase n e-(t:Int)*M+M+P-D b+(j:Int)*M := by
  unfold target phase
  rw [correction,Int.ofNat_add,Int.ofNat_add,Int.ofNat_add,Int.ofNat_sub ht]
  simp only [Int.add_mul,Int.sub_mul,Int.ofNat_one,Int.one_mul]
  omega

theorem guards {n t e margin v : Nat} {m : Mark}
    (hn : 48000 ≤ n) (hn' : n+100 ≤ H) (ht : t ≤ 2)
    (hb : 1 ≤ m.bits ∧ m.bits ≤ 3) (hm : margin ≤ H)
    (hc : Covers q margin e m v) (hy : (t:Int)*M ≤ phase n e) :
    (hit m.bits t (phase n e) → 2*fibB (n-t+1+2) ≤ v) ∧
    (¬hit m.bits t (phase n e) → ∀ j, j<t → Clear (n-t+1+j) (v+j)) := by
  have aux (j : Nat) (hj : j<t) :
      (hit m.bits t (phase n e) → j=0 → 2*fibB (n-t+1+j+2) ≤ v) ∧
      (¬hit m.bits t (phase n e) → Clear (n-t+1+j) (v+j)) := by
    let r := n-t+1+j
    have h1 : 20000 ≤ r+3 := by unfold r; omega
    have h2 : r+5 ≤ H := by unfold r; omega
    have b0 : fibB r + 2 = Check295.Arith.fib (r+3) := width_eq r
    have b1 : fibB (r+2) + 2 = Check295.Arith.fib (r+5) := width_eq (r+2)
    have hG := dir_fib hb hm hc (r+5) 1 (by omega) h2
    rw [Nat.pow_one,Int.ofNat_one,special_eq n e t j m.bits (by omega)] at hG
    have hi := hit_iff (by omega : 0<t) hb hy
    constructor
    · intro hk hj0
      have hk' := hi.mp hk
      have hu : (j:Int)*M = 0 := by rw [hj0,Int.ofNat_zero,Int.zero_mul]
      have h := hG.1 (by omega)
      change 2*fibB (r+2) ≤ v
      omega
    · intro hk
      have hj' := Int.mul_nonneg (Int.ofNat_nonneg j) positiveM
      have hk' := mt hi.mpr hk
      have h := hG.2 (by omega)
      have a := (dir_fib hb hm hc (r+3) 0 h1 (by omega)).split
      have b := (dir_fib hb hm hc (r+5) 0 (by omega) h2).split
      simp only [Nat.pow_zero,Nat.mul_one] at a b
      change Clear r (v+j)
      unfold Clear
      omega
  constructor
  · intro h
    exact (aux 0 h.2.1).1 h rfl
  · intro h j hj
    exact (aux j hj).2 h

end Check295.Arith
