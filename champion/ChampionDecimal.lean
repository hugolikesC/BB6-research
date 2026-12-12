import ChampionSums

/-! Consecutive decimal tetration thresholds at all three nested scales. -/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem pow10_strict {i j : Nat} (h : i < j) : 10^i < 10^j := by
  have p : 10^(i+1) ≤ 10^j := Nat.pow_le_pow_right (by decide) h
  rw [Nat.pow_succ] at p
  have v : 0 < 10^i := Nat.pow_pos (by decide)
  omega

theorem decimalStrict {i j : Nat} (h : i < j) : D10 i < D10 j := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero =>
      have p : 1 ≤ D10 j := by
        cases j with
        | zero => exact Nat.le_refl _
        | succ j => exact Nat.pow_pos (by decide)
      have g := Nat.pow_le_pow_right (n := 10) (by decide) p
      change 1 < 10^(D10 j)
      omega
    | succ i =>
      have g := ih (show i < j by omega)
      rw [D10,D10]
      exact pow10_strict g

theorem decimalUpper (k : Nat) (hk : 1 ≤ k) :
    B (k+3) < D10 (k+1) := by
  induction hk with
  | refl => decide
  | @step k _ ih =>
    rw [show k.succ+3 = k+3+1 by omega, B, D10]
    have l : 2^(B (k+3)) ≤ 10^(B (k+3)) := Nat.pow_le_pow_left (by decide) _
    exact Nat.lt_of_le_of_lt l (pow10_strict ih)

theorem decimalLower (k : Nat) (hk : 1 ≤ k) :
    4*D10 k + 3 ≤ W k := by
  induction hk with
  | refl => decide
  | @step k _ ih => exact decimalStep k _ ih

theorem decimalNests (w : Tape) (s : Nat) (g : AtStart w s 3 27965)
    (e : val w = 7) (hs : s = W 0) :
    let x := next w s
    let y := (phase w s).b
    let z := next x y
    let f := (phase x y).b
    let K := 8+1+val x
    let J := K+1+val z
    let T := 27965 + (period w s + bridge w s) + (period x y + bridge x y) +
      (period z f + haltTime z.length (a z f))
    let N := z.length + a z f + 3*(phase z f).b + 16
    4*D10 8 < K ∧ K+1 < D10 9 ∧
    4*D10 K < J ∧ J+1 < D10 (K+1) ∧
    D10 (D10 (D10 8)) < D10 (D10 K) ∧ D10 (D10 K) < D10 J ∧
    D10 J < N ∧ N < T ∧ T < D10 (J+1) ∧
    D10 (J+1) < D10 (D10 (K+1)) ∧ D10 (D10 (K+1)) < D10 (D10 (D10 9)) := by
  let x := next w s
  let y := (phase w s).b
  let z := next x y
  let f := (phase x y).b
  let K := 8+1+val x
  let J := K+1+val z
  have g1 := afterBridge _ _ _ _ g
  have r := resetBounds _ _ _ _ g
  rw [e, show 3+7=10 by rfl, show 10+1=11 by rfl] at g1 r
  have r1 := resetBounds _ _ _ _ g1
  have g2 := afterBridge _ _ _ _ g1
  have q := finishBand _ _ _ _ g2
  have dy := (phase_growth w s 0 hs).1
  rw [e, show 0+1+7=8 from rfl] at dy
  have df : f = W K := (phase_growth x y 8 dy).1
  have db : (phase z f).b = W J := (phase_growth z f K df).1
  have lk : 4*D10 8 < K := by
    have lo := decimalLower 8 (by decide)
    unfold K x
    omega
  have uk : K+1 < D10 9 := by
    have hi : B 11 < D10 9 := decimalUpper 8 (by decide)
    unfold K x
    omega
  have lk' : 1 ≤ K := by omega
  have lj : 4*D10 K < J := by
    have lo := decimalLower K lk'
    rw [←df] at lo
    unfold J z x y
    unfold f x y at lo
    omega
  have uj : J+1 < D10 (K+1) := by
    have hi := decimalUpper K lk'
    have upper : val z + (11 + val x) + 1 < B (K+3) := by
      rw [show K+3 = 11 + val x + 1 by unfold K; omega]
      exact r1.2.2
    have short : J+1 < B (K+3) := by
      refine Nat.lt_of_le_of_lt ?_ upper
      unfold J K
      omega
    exact Nat.lt_trans short hi
  have l : D10 J < z.length + a z f + 3*(phase z f).b + 16 := by
    have lo := decimalLower J (by omega)
    rw [←db] at lo
    omega
  have u := decimalUpper J (by omega)
  have eq : 11 + val (next w s) + 1 +
    val (next (next w s) (phase w s).b) + 1 = J+3 := by
    unfold J K z x y; omega
  dsimp only at q
  rw [eq] at q
  have lk2 : D10 8 < K := by omega
  have lj2 : D10 K < J := by omega
  exact ⟨lk,uk,lj,uj,decimalStrict (decimalStrict lk2),decimalStrict lj2,
    l,q.2.1,Nat.lt_trans q.2.2 u,decimalStrict uj,decimalStrict (decimalStrict uk)⟩

scoped notation "K6" => (8 + 1 + val (next w₀ s₀))

theorem decimalBounds :
    4*D10 8 < K6 ∧ K6+1 < D10 9 ∧
    4*D10 K6 < J6 ∧ J6+1 < D10 (K6+1) ∧
    D10 (D10 (D10 8)) < D10 (D10 K6) ∧ D10 (D10 K6) < D10 J6 ∧
    D10 J6 < ones6 ∧ ones6 < runtime6 ∧ runtime6 < D10 (J6+1) ∧
    D10 (J6+1) < D10 (D10 (K6+1)) ∧ D10 (D10 (K6+1)) < D10 (D10 (D10 9)) :=
  decimalNests w₀ s₀ initialGood rfl rfl

#print axioms decimalBounds
end Champion
