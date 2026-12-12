import score.Magnitude295
import gtime.Balance

/-!
Compare the duration and terminal population directly by eliminating
the terminal queue sum. Here K is the exponent in an upper bound on
the modest terminal parameters, not a bound on the live sum itself.
-/
namespace Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Equivalent over the integers to |6T - 25 z^2| ≤ 2^(12 K) z. -/
def Quadratic (K T z : Nat) :=
  Gap (2^(12*K)*z) (6*T) (25*(z*z))

theorem Gap.scaled {a x y : Nat} (g : Gap a x y) (c : Nat) :
    Gap (c*a) (c*x) (c*y) := by
  have l := Nat.mul_le_mul_left c g.1
  have h := Nat.mul_le_mul_left c g.2
  rw [Nat.mul_add] at l h
  exact ⟨l,h⟩

private theorem squared {a x y : Nat} (h : x ≤ y+a) :
    x*x ≤ y*y + a*(x+y) := by
  have z := Nat.mul_le_mul_right (x+y) h
  rw [Nat.add_mul,Nat.mul_add x,Nat.mul_add y,Nat.mul_comm y x] at z
  omega

private theorem square {a x y : Nat} (g : Gap a x y) :
    Gap (a*(x+y)) (x*x) (y*y) := by
  have b := squared g.2
  rw [Nat.add_comm y x] at b
  exact ⟨squared g.1,b⟩

private theorem tape_gap {s : Queue} {R : Nat}
    (g : Gate s) (space : 20*fib (s.n+4)+100 ≤ R) (len : s.Q.length ≤ fib (s.n+4)) :
    Gap R (16*s.Q.sum) (queueScore s) := by
  have score := g.score_balance
  have f : fibB (s.n+1)+2=fib (s.n+4) := B_fib (s.n+1)
  have lo := B_lower s.n
  have hi := fibB_succ_gt s.n
  have eq := tailOnes_eq s.n
  unfold Gap
  omega

private theorem absorb {M R X z : Nat} (mass : M ≤ X)
    (cost : 850*R ≤ M^3) (lo : 14*X ≤ z) (hi : z ≤ 18*X) :
    2*(M^3*(X+M)) + 25*(R*(16*X+z)) ≤ M^3*z := by
  have h := Nat.mul_le_mul_left (M^3) mass
  have a : 2*(M^3*(X+M)) ≤ 4*(M^3*X) := by
    rw [Nat.mul_add]
    omega
  have b : 25*(R*(16*X+z)) ≤ M^3*X := by
    calc
      _ ≤ 25*(R*(34*X)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (25*34*R)*X := by ac_rfl
      _ ≤ M^3*X := Nat.mul_le_mul_right X cost
  have c := Nat.mul_le_mul_left (M^3) lo
  rw [Nat.mul_left_comm _ 14] at c
  omega

theorem quadratic {s : Queue} {K T : Nat}
    (g : Gate s) (valid : Valid s) (big : 100 ≤ K)
    (space : 20*fib (s.n+4)+100 ≤ 2^K) (len : s.Q.length ≤ fib (s.n+4))
    (mass : (2^K)^4 ≤ s.Q.sum)
    (fee : Gap (((2^K)^4)^3*(s.Q.sum+(2^K)^4)) (3*T) (terminal s.Q.sum)) :
    Quadratic K T (queueScore s) := by
  have scale : 850*2^K ≤ ((2^K)^4:Nat)^3 := by
    calc
      _ ≤ 2^10*2^K := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := by
        rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have weight := (square (tape_gap g space len)).scaled 25
  have two := fee.scaled 2
  have eq : 2*terminal s.Q.sum = 25*(16*s.Q.sum*(16*s.Q.sum)) := by
    simp only [terminal, Nat.mul_assoc, Nat.mul_left_comm s.Q.sum 16]
    omega
  rw [eq,← Nat.mul_assoc 2 3] at two
  have limit := absorb mass scale (by have := g.score_lower; omega) (g.score_upper valid)
  unfold Quadratic
  rw [show 12*K=K*4*3 by omega,Nat.pow_mul,Nat.pow_mul]
  exact (two.join weight).widen limit

/-- At least p fractional bits in the comparison of 6T/z^2 with 25. -/
theorem Quadratic.precision {K T z p : Nat}
    (h : Quadratic K T z) (size : 2^(p+12*K) ≤ z) :
    Gap (z*z) (2^p*(6*T)) (2^p*(25*(z*z))) := by
  have f := Nat.mul_le_mul_right z size
  rw [Nat.pow_add,Nat.mul_assoc] at f
  exact (Gap.scaled h (2^p)).widen f

#print axioms quadratic
#print axioms Quadratic.precision
end Bell295.Clock
