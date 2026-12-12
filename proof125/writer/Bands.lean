import writer.Definitions

/-! The sum remains in a band with a spare margin at each end.
This makes each transition a linear inequality even at unbounded e. -/
namespace Bell295.Writer
set_option autoImplicit false

def Band (q e y : Nat) : Prop :=
  (q-margin)*2^e + margin ≤ y ∧ y+margin ≤ (q+margin)*2^e

theorem initialBand {q : Nat} (h : margin ≤ q) : Band q 0 q := by
  simp only [Band,Nat.pow_zero,Nat.mul_one]
  omega

def Close (center y : Nat) := center ≤ y+margin ∧ y ≤ center+margin

theorem signal1 {q e y v p y' : Nat}
    (h : Band q e y) (hp : v%2=p) (hv : Close y v) (hy : Close (2*y) y') :
    Covers q margin e ⟨1,p⟩ v ∧ Band q (e+1) y' := by
  unfold Close at *
  unfold Band at *
  rw [Nat.pow_add, ← Nat.mul_assoc (q-margin), ← Nat.mul_assoc (q+margin)]
  unfold Covers
  dsimp only
  omega

theorem signal3 {q e y v p y' : Nat}
    (h : Band q e y) (hp : v%2=p) (hv : Close (3*y) v) (hy : Close (4*y) y') :
    Covers q margin e ⟨2,p⟩ v ∧ Band q (e+2) y' := by
  unfold Close at *
  unfold Band at *
  rw [Nat.pow_add, ← Nat.mul_assoc (q-margin), ← Nat.mul_assoc (q+margin)]
  unfold Covers
  dsimp only
  omega

theorem signal7 {q e y v p y' : Nat}
    (h : Band q e y) (hp : v%2=p) (hv : Close (7*y) v) (hy : Close (8*y) y') :
    Covers q margin e ⟨3,p⟩ v ∧ Band q (e+3) y' := by
  unfold Close at *
  unfold Band at *
  rw [Nat.pow_add, ← Nat.mul_assoc (q-margin), ← Nat.mul_assoc (q+margin)]
  unfold Covers
  dsimp only
  omega

theorem chain {q M a b c : Nat} {ms ns : List Mark} {vs ws : List Nat}
    (l : Matches q M a ms vs b) (r : Matches q M b ns ws c) :
    Matches q M a (ms++ns) (vs++ws) c := by
  induction l with
  | nil => exact r
  | cons cov _ ih => exact .cons cov (ih r)

theorem expand_cat (l r : List Batch) : expand (l++r) = expand l ++ expand r := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [expand,ih]

end Bell295.Writer
