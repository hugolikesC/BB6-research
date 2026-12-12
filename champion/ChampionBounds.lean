import ChampionHeight

/-!
The exact consecutive binary-tower bracket and the base-10 lower bound.
No float, asymptotic estimate, or unbounded simulation is used.
-/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem decimalStep (n b : Nat) (h : 4*D10 n + 3 ≤ b) :
    4*D10 (n+1) + 3 ≤ G b := by
  have q : 10^(D10 n) ≤ (2^4)^(D10 n) := Nat.pow_le_pow_left (by decide) _
  have p := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [Nat.pow_add, Nat.pow_mul] at p
  have g : 0 < 10^(D10 n) := Nat.pow_pos (by decide)
  rw [G, D10]
  omega

theorem decimalB (n : Nat) : 4*D10 n + 3 ≤ B (n+3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have p := decimalStep n _ ih
    rw [show n.succ+3 = n+3+1 by omega, B]
    exact Nat.le_trans p (Nat.sub_le _ _)

theorem decimalCrunch (n h b j : Nat) (e : 4*D10 j + 3 ≤ b) :
    4*D10 (j+n) + 3 ≤ (crunch n h b).b := by
  induction n generalizing h b j with
  | zero => exact e
  | succ n ih =>
    rw [show j+n.succ = j+1+n by omega]
    exact ih _ _ _ (decimalStep j _ e)

theorem decimalPhase (w : Tape) (s : Nat) (e : val w = 7) (a0 : G s = 63) :
    D10 8 < (phase w s).b := by
  have grow (h b : Nat) (g : 4*D10 2 + 3 ≤ G b) :
      D10 8 < (crunch 7 h b).b := by
    rw [crunch]
    have t := decimalCrunch 6 (h+3*b+5) (G b) 2 g
    exact Nat.lt_of_lt_of_le (show D10 (2+6) < 4*D10 (2+6) + 3 by omega) t
  rw [phase,e,a0]
  exact grow _ _ (by decide)

theorem decimalInitial : D10 8 < (phase w₀ s₀).b := decimalPhase _ _ rfl rfl

theorem initialGood : AtStart w₀ s₀ 3 27965 := by
  unfold AtStart
  constructor <;> decide

theorem resetBounds (w : Tape) (s k t : Nat) (g : AtStart w s k t) :
    B (k+val w) < val (next w s) ∧ (phase w s).b < val (next w s) ∧
    val (next w s) + (k+val w) + 1 < B (k+val w+1) := by
  have e := goodPhase w s k t g
  exact ⟨Nat.lt_trans e.lower e.resetLower, e.resetLower, e.resetUpper⟩

/-- Strict comparison to the standard base ten estimate. -/
theorem decimalCompare (m : Nat) (h : D10 8 < m) :
    D10 (D10 (D10 8)) < B (B (11+m)) := by
  have c := decimalB (D10 (D10 8))
  have d := decimalB (D10 8)
  have v := B_le (show D10 8 + 3 ≤ 11+m by omega)
  have u := B_le (show D10 (D10 8)+3 ≤ B (11+m) by omega)
  omega

/-- All indices are symbolic, even if the first phase input is a concrete numeral. -/
theorem nested (w : Tape) (s : Nat) (g : AtStart w s 3 27965) (e : val w = 7)
    (dc : D10 8 < (phase w s).b) :
    let x := next w s
    let y := (phase w s).b
    let z := next x y
    let f := (phase x y).b
    let I := 11 + val x
    let H := I + 1 + val z
    let T := 27965 + (period w s + bridge w s) + (period x y + bridge x y) +
      (period z f + haltTime z.length (a z f))
    let N := z.length + a z f + 3*(phase z f).b + 16
    (B (B (B 10)) < B (B I) ∧ D10 (D10 (D10 8)) < B (B I)) ∧
    B (B I) < B H ∧ B H < N ∧ N < T ∧ T < B (H+1) ∧
    B (H+1) ≤ B (B (I+1)) ∧ B (B (I+1)) ≤ B (B (B 11)) := by
  let x := next w s
  let y := (phase w s).b
  let z := next x y
  let f := (phase x y).b
  let I := 11 + val x
  let H := I + 1 + val z
  have r := resetBounds _ _ _ _ g
  have g1 := afterBridge _ _ _ _ g
  rw [e, show 3+7=10 from rfl, show 10+1=11 from rfl] at r g1
  have r1 := resetBounds _ _ _ _ g1
  have g2 := afterBridge _ _ _ _ g1
  have q := finishBand _ _ _ _ g2
  have i1 : B 10 < I := by unfold I x; omega
  have i2 : I+1 ≤ B 11 := by unfold I x; omega
  have h1 : B I < H := by unfold H I z x y; omega
  have h2 : H+1 ≤ B (I+1) := by unfold H I z x y; omega
  exact ⟨⟨B_lt (B_lt i1), decimalCompare (val x) (Nat.lt_trans dc r.2.1)⟩,
    B_lt h1, q.1, q.2.1, q.2.2, B_le h2, B_le (B_le i2)⟩

scoped notation "firstIndex6" => (11 + val (next w₀ s₀))
scoped notation "height6" =>
  (firstIndex6 + 1 + val (next (next w₀ s₀) (Phase.b (phase w₀ s₀))))

/-- A precise height for this machine. Each pair of inequalities adjacent to
the exact runtime or score has consecutive tower indices. -/
theorem towerBounds :
    (B (B (B 10)) < B (B firstIndex6) ∧ D10 (D10 (D10 8)) < B (B firstIndex6)) ∧
    B (B firstIndex6) < B height6 ∧ B height6 < ones6 ∧ ones6 < runtime6 ∧
    runtime6 < B (height6+1) ∧ B (height6+1) ≤ B (B (firstIndex6+1)) ∧
    B (B (firstIndex6+1)) ≤ B (B (B 11)) :=
  nested w₀ s₀ initialGood rfl decimalInitial

#print axioms towerBounds
end Champion
