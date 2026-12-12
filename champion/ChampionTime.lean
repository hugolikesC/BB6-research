import ChampionSums

/-! Sum the time over three phases in a form free of tape words. -/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def U (n s : Nat) := (crunch n (3*s+2) (G s)).t

theorem phase_weight (n s j : Nat) (seed : s = W j) :
    U n s + 12*V (j+1) + (n*P j)*12 + 9*P (j+1+n) + 6*Q (j+1+1) + 54*P (j+1+1) =
    73*n + 12*V (j+1+n) + (n*n)*10 + 9*P (j+1) + 6*Q (j+1+n+1) + 54*P (j+1+n+1) := by
  have h := crunch_weight n (3*s+2) (j+1)
  rw [W, ←seed, P.eq_2 j, ←seed] at h
  rw [P.eq_2 j, ←seed]
  unfold U
  simp only [Nat.mul_add, Nat.mul_left_comm n 3] at h
  omega

theorem crunch_more (n h b : Nat) :
    (crunch (n+1) h b).t = (crunch n h b).t +
      (75 + 4*(crunch n h b).h + 3*(crunch n h b).b + gain (crunch n h b).b) := by
  induction n generalizing h b with
  | zero => simp [crunch]
  | succ n ih =>
    have q := ih (h+3*b+5) (G b)
    rw [crunch] at q
    simp only [crunch] at q ⊢
    omega

theorem period_spec (w : Tape) (s : Nat) : period w s + 12*pop w = U (val w) s := by
  have := pop_le w
  have := crunch_t (val w) (3*s+2) (G s)
  unfold period phase U
  omega

theorem bridge_spec (w : Tape) (s : Nat) (r : val w % 3 = 1) :
    period w s + bridge w s + 12*pop w = U (val w+1) s + 12*w.length + 18 := by
  have q := crunch_more (val w) (3*s+2) (G s)
  have e := period_spec w s
  have f := phase_mod1 w s r
  unfold bridge resetTime phase U at *
  omega

theorem next_pop (w : Tape) (s : Nat) : pop (next w s)+1 = (next w s).length := by
  have h := resetWord_info w.length (a w s)
  unfold next
  omega

theorem assemble (w x z : Tape) (s y f : Nat)
    (count : val w = 7) (p0 : pop w = w.length)
    (rx : val x % 3 = 1) (rz : val z % 3 = 2)
    (p1 : pop x + 1 = x.length) (p2 : pop z + 1 = z.length) :
    27965 + (period w s + bridge w s) + (period x y + bridge x y) +
      (period z f + haltTime z.length (a z f)) =
    28085 + U 8 s + U (val x+1) y + U (val z) f + 4*(phase z f).h := by
  have b0 := bridge_spec w s (by omega)
  have b1 := bridge_spec x y rx
  have b2 := period_spec z f
  have r2 := phase_mod2 z f rz
  rw [count, show 7+1=8 from rfl] at b0
  unfold haltTime
  omega

/-- The final natural-number identity, with all subtractions moved left. -/
def Timed (T n l : Nat) : Prop :=
  let J := 8+1+n+1+l
  T + ((n+1)*P 8 + (l+1)*P (8+1+n))*12 =
    73*J + 318 + 20*l + 12*V J + (64+(n+1)*(n+1)+l*l)*10 +
      3*P J + 6*Q (J+1) + 54*P (J+1)

theorem telescope (T n l h s y f : Nat)
    (hs : s = W 0) (hy : y = W 8) (hf : f = W (8+1+n))
    (ht : T = 28085 + U 8 s + U (n+1) y + U l f + 4*h)
    (hh : h + 3*P (8+1+n) = 3*P (8+1+n+1+l) + 2 + 5*l) :
    Timed T n l := by
  have r0 := phase_weight 8 s 0 hs
  have r1 := phase_weight (n+1) y 8 hy
  have r2 := phase_weight l f (8+1+n) hf
  rw [show 0+1=1 from rfl, show 1+8=8+1 from rfl, show 1+1=2 from rfl,
    show V 1=0 from rfl, show P 0=0 from rfl, show Q 2=4005 from rfl,
    show P 2=69 from rfl, show P 1=6 from rfl] at r0
  rw [show 8+1+(n+1) = 8+1+n+1 by omega] at r1
  unfold Timed
  dsimp only
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at r0 r1 r2 ⊢
  omega

theorem timeFormula (w x z : Tape) (s y f : Nat)
    (count : val w = 7) (p0 : pop w = w.length)
    (rx : val x % 3 = 1) (rz : val z % 3 = 2)
    (p1 : pop x + 1 = x.length) (p2 : pop z + 1 = z.length)
    (seed : s = W 0) (bs1 : y = (phase w s).b) (bs2 : f = (phase x y).b) :
    Timed (27965 + (period w s + bridge w s) + (period x y + bridge x y) +
      (period z f + haltTime z.length (a z f))) (val x) (val z) := by
  have d0 := phase_growth w s 0 seed
  rw [count, show 0+1+7=8 from rfl] at d0
  have e1 := bs1.trans d0.1
  have e2 := bs2.trans (phase_growth x y 8 e1).1
  exact telescope _ _ _ _ _ _ _ seed e1 e2 (assemble w x z s y f count p0 rx rz p1 p2)
    (phase_growth z f (8+1+val x) e2).2

theorem timeSums :
    Timed runtime6 (val (next w₀ s₀)) (val (next (next w₀ s₀) (phase w₀ s₀).b)) :=
  timeFormula w₀ (next w₀ s₀) (next (next w₀ s₀) (phase w₀ s₀).b)
    s₀ (phase w₀ s₀).b (phase (next w₀ s₀) (phase w₀ s₀).b).b
    rfl rfl r₁.1 r₂ (next_pop _ _) (next_pop _ _) rfl rfl rfl

#print axioms timeSums
end Champion
