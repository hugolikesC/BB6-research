import gtime.Estimates

/-! The leading time charge cancels the change of 50 times the squared
queue sum, after multiplying time by three. Every arithmetic row uses
one of the nominal queue multipliers 2, 8 and 64. The final gate has
nominal charge 1,050 without a successor. -/
namespace Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 1700000

def Gap (e x y : Nat) := x ≤ y+e ∧ y ≤ x+e

namespace Gap
variable {a b c x y z : Nat}

theorem widen (g : Gap a x y) (le : a ≤ b) : Gap b x y := by
  unfold Gap at *
  omega

theorem join (g : Gap a x y) (h : Gap b y z) : Gap (a+b) x z := by
  unfold Gap at *
  omega

theorem shift (g : Gap a x y) (u : Nat) : Gap a (u+x) (u+y) := by
  unfold Gap at *
  omega

theorem estimates {q M k : Nat} (r : Estimate q M k a x) (s : Estimate q M k b y) :
    Gap ((a+b)*M) x y := by
  obtain ⟨r₁,r₂⟩ := r
  obtain ⟨s₁,s₂⟩ := s
  unfold Gap
  rw [Nat.add_mul]
  omega

end Gap

def err (M q : Nat) := 2^100 * (M * (q+M))
def potential (q : Nat) := 50*(q*q)
def terminal (q : Nat) := 3200*(q*q)

theorem err_mono {q X : Nat} (M : Nat) (h : q ≤ X) : err M q ≤ err M X :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))

theorem balance {q M k m C r : Nat}
    (price : Square q M k (2^40) C) (mass : Estimate q M m (2^20) r)
    (eq : 3*k+50=50*(m*m)) (le : m ≤ 64) :
    Gap (err M q) (3*C+potential q) (potential r) := by
  have a := (price.scale 3).add ((Estimate.ref (q*q) (M*(q+M))).scale 50)
  have b := (mass.times mass).scale 50
  rw [Nat.mul_one,eq] at a
  apply (Gap.estimates a b).widen
  apply Nat.mul_le_mul_right
  have u := Nat.mul_le_mul_right (2^20) le
  have v := Nat.mul_le_mul_left (2^20) le
  omega

theorem last_balance {q M C : Nat} (price : Square q M 1050 (2^40) C) :
    Gap (err M q) (3*C+potential q) (terminal q) := by
  have a := (price.scale 3).add ((Estimate.ref (q*q) (M*(q+M))).scale 50)
  have b := (Estimate.ref (q*q) (M*(q+M))).scale 3200
  rw [Nat.mul_one,show 3*1050+50=3200 by decide] at a
  rw [Nat.mul_one] at b
  exact (Gap.estimates a b).widen (Nat.mul_le_mul_right _ (by decide +kernel))

/-- One more row of error absorbs the fixed seed cost and potential. -/
theorem startup {M X t : Nat} (h : 1 ≤ M) :
    Gap (err M X) (3*(53561+t)) (3*t+potential 46) := by
  have big : 1 ≤ M*(X+M) := Nat.mul_pos h (by omega)
  have a := Nat.mul_le_mul_left (2^100) big
  unfold Gap err potential
  omega

theorem cap {M X D : Nat} (rows : D+2 ≤ M) (wide : 2^100 ≤ M) :
    (D+2)*err M X ≤ M^3*(X+M) := by
  have l := Nat.mul_le_mul rows wide
  have b := Nat.mul_le_mul_right (M*(X+M)) l
  unfold err
  rw [Nat.mul_assoc] at b
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using b

#print axioms balance
#print axioms last_balance
end Bell295.Clock
