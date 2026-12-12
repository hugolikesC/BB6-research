import Guard295

/-! Integer decision rule for the post-anchor reader, including signs at
all exceptional cases. The proof works for arbitrary represented entries.
-/
namespace Check295.Arith
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 900000

def Cell (b : Nat) (y : Int) (k : Nat) : Prop :=
  (1 ≤ k ∧ k ≤ 5) ∧ y + (k:Int)*M ≥ (b:Int)*P ∧
  0 ≤ y + A + shift k - D b ∧
  (k=1 ∨ y + A + shift (k-1) - D b < 0)

theorem geometry (b : Nat) (y : Int) (hb : 1 ≤ b ∧ b ≤ 3)
    (hy : 0 ≤ y) : Cell b y (cuts b y) := by
  have h0 : 0 ≤ M := positiveM
  have h1 : P ≤ 2*M := by decide +kernel
  have h2 : 2*P ≤ D3+M := by decide +kernel
  have h3 : 2*P ≤ 3*M := by decide +kernel
  have h4 : 3*P ≤ D7+M := by decide +kernel
  have h5 : 4*P ≤ D7+2*M := by decide +kernel
  have h6 : 3*P ≤ D7+2*M-A := by decide +kernel
  have h7 : 3*P ≤ 5*M := by decide +kernel
  have h8 : D3 ≤ M+P := by decide +kernel
  have h9 : D7 ≤ A+last := by decide +kernel
  have ha : b=1 ∨ b=2 ∨ b=3 := by omega
  rcases ha with rfl|rfl|rfl
  all_goals simp [cuts]
  all_goals repeat' split
  all_goals simp [Cell,shift,D] <;> omega

theorem crossed {n e t margin v : Nat} {m : Mark}
    (hn : 48000 ≤ n) (hn' : n+100 ≤ H) (ht : t ≤ 2)
    (hb : 1 ≤ m.bits ∧ m.bits ≤ 3) (hm : margin ≤ H)
    (hc : Covers q margin e m v) (hy : 0 ≤ phase n e)
    (k : Nat) (hk : Cell m.bits (phase n e) k) :
    Cross n t v (n+k) := by
  obtain ⟨h1,_,h2,h3⟩ := hk
  have u := level_eq n
  refine ⟨by omega,?_,?_⟩
  · by_cases hpos : k = 1
    · rw [hpos, Nat.add_sub_cancel]
      omega
    · have h := h3.resolve_left hpos
      have l := level_eq (n+k-1)
      rw [show n+k-1+5 = n+5+(k-1) by omega] at l
      have cmp := (dir_diff hn hn' hb hm hc hy (k-1) (by omega)).1 h
      omega
  · have l := level_eq (n+k)
    rw [show n+k+5 = n+5+k by omega] at l
    have cmp := (dir_diff hn hn' hb hm hc hy k h1).2 h2
    omega

end Check295.Arith

namespace Check295
open Check295.Arith Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

theorem classify {n t e margin v : Nat} {m : Mark}
    (hn : 48000 ≤ n) (hn' : n+100 ≤ H) (ht : t ≤ 2)
    (hb : 1 ≤ m.bits ∧ m.bits ≤ 3) (hm : margin ≤ H)
    (hc : Covers q margin e m v) (hy : (t : Int)*M ≤ phase n e) :
    Classified n t e m.bits v := by
  have h0 := Int.le_trans (Int.mul_nonneg (Int.ofNat_nonneg t) positiveM) hy
  have hg := geometry _ _ hb h0
  exact ⟨hg.1, hg.2.1, crossed hn hn' ht hb hm hc h0 _ hg,
    guards hn hn' ht hb hm hc hy⟩

theorem comparison : Comparison := @classify

#print axioms comparison

end Check295
