import ChampionBounds

/-! Exact sums for the growth coordinate and the number of 1s. -/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def W : Nat → Nat
  | 0 => 6
  | j+1 => G (W j)

/-- Sum of W_i for i < j. -/
def P : Nat → Nat
  | 0 => 0
  | j+1 => P j + W j

def Q : Nat → Nat
  | 0 => 0
  | j+1 => Q j + W j * W j

def V : Nat → Nat
  | 0 => 0
  | j+1 => V j + P j

theorem crunch_growth (n h r : Nat) :
    (crunch n h (W r)).b = W (r+n) ∧
    (crunch n h (W r)).h + 3*P r = h + 3*P (r+n) + 5*n := by
  induction n generalizing h r with
  | zero => simp [crunch, Nat.add_comm]
  | succ n ih =>
    have e := ih (h+3*W r+5) (r+1)
    rw [P, W, show r+1+n = r+(n+1) by omega] at e
    simp only [crunch]
    omega

theorem G_ge (x : Nat) : x ≤ G x := by
  have : x < 2^x := Nat.lt_two_pow_self
  unfold G
  omega

theorem gain_spec (x : Nat) : gain x + 12*x = G x * G x * 6 + 54*G x := by
  have := G_ge x
  unfold gain
  omega

/-- The weighted-sum identity prior to the popcount correction. -/
theorem crunch_weight (n h r : Nat) :
    (crunch n h (W r)).t + 12*V r + (n*P r)*12 + 9*P (r+n) +
      6*Q (r+1) + 54*P (r+1) =
    65*n + (n*h)*4 + 12*V (r+n) + (n*n)*10 + 9*P r +
      6*Q (r+n+1) + 54*P (r+n+1) := by
  induction n generalizing h r with
  | zero => simp [crunch]
  | succ n ih =>
    have eq := ih (h+3*W r+5) (r+1)
    rw [show r+1+n = r+(n+1) by omega, V, Q.eq_2 (r+1), P.eq_2 (r+1), P.eq_2 r, W] at eq
    have g := gain_spec (W r)
    rw [P.eq_2 r]
    simp only [crunch, Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
      Nat.mul_left_comm n 3] at eq ⊢
    omega

theorem phase_growth (w : Tape) (s r : Nat) (seed : s = W r) :
    (phase w s).b = W (r+1+val w) ∧
    (phase w s).h + 3*P r = 3*P (r+1+val w) + 2 + 5*val w := by
  have e := crunch_growth (val w) (3*s+2) (r+1)
  rw [P, W, ←seed] at e
  unfold phase
  omega

theorem indexHelper (n x : Nat) (h : n+1 = x*31) : 11+n = 31*x+10 := by omega

theorem firstIndex (w : Tape) (s : Nat) (seed : s = W 0)
    (count : val w = 7) (width : w.length = 3) :
    11 + val (next w s) = 31 * 2^(P 8 + 12) + 10 := by
  have d := phase_growth w s 0 seed
  rw [count, show 0+1+7=8 from rfl, P] at d
  have a0 : a w s = P 8 + 12 := by unfold a; omega
  obtain ⟨v,_,_⟩ := resetWord_info w.length (a w s)
  rw [width, a0, show 2^(3+2)-1=31 from rfl] at v
  unfold next
  rw [width, a0]
  exact indexHelper _ _ v

theorem indexFormula : firstIndex6 = 31 * 2^(P 8 + 12) + 10 :=
  firstIndex w₀ s₀ rfl rfl rfl

theorem sumFormula (w x z : Tape) (s y f : Nat)
    (seed : s = W 0)
    (count : val w = 7) (width : w.length = 3)
    (res1 : val x % 3 = 1) (res2 : val z % 3 = 2)
    (bs1 : y = (phase w s).b) (bs2 : f = (phase x y).b)
    (l1 : x.length = w.length + a w s + 2)
    (l2 : z.length = x.length + a x y + 2) :
    let J := 8 + 1 + val x + 1 + val z
    (phase z f).b = W J ∧
    3*(z.length + a z f + 3*(phase z f).b + 16) = 3*P J + 9*W J + 5*J + 58 := by
  have d0 := phase_growth w s 0 seed
  rw [count, show 0+1+7=8 from rfl, P] at d0
  have d1 := phase_growth x y 8 (bs1.trans d0.1)
  have d2 := phase_growth z f (8+1+val x) (bs2.trans d1.1)
  have e0 := phase_mod1 w s (by omega)
  have e1 := phase_mod1 x y res1
  have e2 := phase_mod2 z f res2
  dsimp only
  omega

scoped notation "J6" =>
  (8 + 1 + val (next w₀ s₀) + 1 + val (next (next w₀ s₀) (Phase.b (phase w₀ s₀))))

theorem next_length (w : Tape) (s : Nat) : (next w s).length = w.length + a w s + 2 :=
  (resetWord_info w.length (a w s)).2.1

theorem scoreSums : 3*ones6 = 3*P J6 + 9*W J6 + 5*J6 + 58 :=
  (sumFormula w₀ (next w₀ s₀) (next (next w₀ s₀) (phase w₀ s₀).b)
    s₀ (phase w₀ s₀).b (phase (next w₀ s₀) (phase w₀ s₀).b).b
    rfl rfl rfl r₁.1 r₂ rfl rfl (next_length _ _) (next_length _ _)).2

#print axioms indexFormula
#print axioms scoreSums
#print axioms crunch_weight
end Champion
