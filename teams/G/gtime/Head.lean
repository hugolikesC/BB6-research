import gtime.Balance
import gscore.Leading

/-! The first 3,048 bits of the duration by exact integer rounding. -/
namespace Bell295.Clock
open Writer Aging
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
set_option exponentiation.threshold 16384

def leadingTime := terminal baseSum / (3 * 2^6170)
def TimeTop (T b : Nat) :=
  IsLength T b ∧ 3048 ≤ b ∧
    2^(b-3048)*leadingTime ≤ T ∧ T < 2^(b-3048)*(leadingTime+1)

private theorem rounding :
    baseSum+radius+1 ≤ 2^4606 ∧
    3*2^9217+1 ≤ terminal (baseSum-radius) ∧
    terminal (baseSum+radius)+1 < 3*2^9218 ∧
    3*(2^6170*leadingTime)+1 ≤ terminal (baseSum-radius) ∧
    terminal (baseSum+radius)+1 < 3*(2^6170*(leadingTime+1)) := by
  decide +kernel

theorem leading_time_size : IsLength leadingTime 3048 := by
  unfold IsLength
  decide +kernel

private theorem terminal_mono {x y : Nat} (h : x ≤ y) : terminal x ≤ terminal y :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)

private theorem terminal_scale (P y : Nat) : P*P*terminal y = terminal (P*y) := by
  unfold terminal
  ac_rfl

private theorem cut {P X T u v a b : Nat} (pos : 0 < P)
    (gap : Gap (P*P) (3*T) (terminal X)) (lo : P*u ≤ X) (hi : X ≤ P*v)
    (left : 3*a+1 ≤ terminal u) (right : terminal v+1 < 3*b) :
    P*P*a ≤ T ∧ T < P*P*b := by
  have small := Nat.mul_le_mul_left (P*P) left
  have large := Nat.mul_lt_mul_of_pos_left right (Nat.mul_pos pos pos)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 3,terminal_scale] at small large
  have l := Nat.le_trans small (terminal_mono lo)
  have h := Nat.lt_of_le_of_lt (Nat.add_le_add_right (terminal_mono hi) (P*P)) large
  unfold Gap at gap
  omega

private theorem small_remainder {P X M : Nat} (tight : M^3*2^4606 ≤ P)
    (h : M ≤ P) (hi : X ≤ P*(baseSum+radius)) : M^3*(X+M) ≤ P*P := by
  have scale := Nat.mul_le_mul_left P rounding.1
  rw [Nat.mul_add P, Nat.mul_one] at scale
  calc
    _ ≤ M^3*(P*2^4606) := Nat.mul_le_mul_left _ (by omega)
    _ = (M^3*2^4606)*P := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right P tight

theorem top_time {p T X M : Nat} (tight : M^3*2^4606 ≤ 2^p)
    (h : M ≤ 2^p) (g : Gap (M^3*(X+M)) (3*T) (terminal X))
    (lo : 2^p*(baseSum-radius) ≤ X) (hi : X ≤ 2^p*(baseSum+radius)) :
    TimeTop T (2*(4598+p)+22) := by
  have small := g.widen (small_remainder tight h hi)
  obtain ⟨_,a,b,c,d⟩ := rounding
  have pos : 0 < (2:Nat)^p := Nat.pow_pos (by decide)
  obtain ⟨bl,bu⟩ := cut pos small lo hi a b
  obtain ⟨xl,xu⟩ := cut pos small lo hi c d
  refine ⟨⟨by omega,?_,?_⟩,by omega,?_,?_⟩
  · rw [show 2*(4598+p)+22-1=p+p+9217 by omega,Nat.pow_add,Nat.pow_add]
    exact bl
  · rw [show 2*(4598+p)+22=p+p+9218 by omega,Nat.pow_add,Nat.pow_add]
    exact bu
  · rw [show 2*(4598+p)+22-3048=p+p+6170 by omega,Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
    exact xl
  · rw [show 2*(4598+p)+22-3048=p+p+6170 by omega,Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
    exact xu

#print axioms top_time
end Bell295.Clock
