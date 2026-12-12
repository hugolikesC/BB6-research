import ChampionStages

/-!
  The halt time and final score of one particular 6-state machine.
  None of these theorems assumes or asserts its optimality.
-/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096

local notation "w₁" => (next w₀ s₀)
local notation "s₁" => (Phase.b (phase w₀ s₀))
local notation "w₂" => (next w₁ s₁)
local notation "s₂" => (Phase.b (phase w₁ s₁))

/-- Exact symbolic runtime including the transition to Z. -/
scoped notation "runtime6" => (27965 +
   (period w₀ s₀ + bridge w₀ s₀) +
   (period w₁ s₁ + bridge w₁ s₁) +
   (period w₂ s₂ + haltTime (List.length w₂) (a w₂ s₂)))

def finalTape := terminal (w₂).length (a w₂ s₂) (phase w₂ s₂).b

/-- Exact number of 1s on that final tape. -/
scoped notation "ones6" => (List.length w₂ + a w₂ s₂ + 3*(Phase.b (phase w₂ s₂)) + 16)

theorem pow3 (n : Nat) : (2^n)%3 = if n%2 = 0 then 1 else 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ]
    split at ih <;> split <;> omega

theorem oddFirst (w : Tape) (s : Nat) (r : val w % 3 = 1)
    (es : s%2 = 0) (ps : 0 < s) : a w s % 2 = 1 := by
  have k := phase_mod1 w s r
  have e := crunch_parity (val w) (3*s+2) (G s) (G_odd s ps)
  unfold phase at k
  omega

theorem oddReset (w : Tape) (s : Nat) (ol : w.length % 2 = 1)
    (oa : a w s % 2 = 1) : val (next w s) % 3 = 1 ∧ (next w s).length % 2 = 0 := by
  obtain ⟨e,l,_⟩ := resetWord_info w.length (a w s)
  have p := pow3 (a w s)
  have q := pow3 (w.length+2)
  have pos := pow2_pos (w.length+2)
  rw [if_neg (by omega)] at p q
  have m := congrArg (fun n : Nat => n%3) e
  dsimp at m
  rw [Nat.mul_mod, p, show (2^(w.length+2)-1)%3 = 1 by omega] at m
  unfold next
  omega

theorem evenReset (w : Tape) (s : Nat) (el : w.length % 2 = 0) : val (next w s) % 3 = 2 := by
  obtain ⟨e,_,_⟩ := resetWord_info w.length (a w s)
  have q := pow3 (w.length+2)
  have pos := pow2_pos (w.length+2)
  rw [if_pos (by omega)] at q
  have m := congrArg (fun n : Nat => n%3) e
  dsimp at m
  rw [Nat.mul_mod, show (2^(w.length+2)-1)%3 = 0 by omega, Nat.mul_zero] at m
  unfold next
  omega

theorem r₀ : val w₀ % 3 = 1 := rfl

theorem r₁ : val w₁ % 3 = 1 ∧ (w₁).length % 2 = 0 :=
  oddReset w₀ s₀ rfl (oddFirst w₀ s₀ r₀ rfl (by decide))

theorem r₂ : val w₂ % 3 = 2 := evenReset w₁ s₁ r₁.2

theorem fullRun : Goes blank runtime6 finalTape :=
  ((init.thenRun (firstCase w₀ s₀ r₀)).thenRun (firstCase w₁ s₁ r₁.1)).thenRun
    (secondCase w₂ s₂ r₂)

theorem exactResult :
    run runtime6 blank = some finalTape ∧ finalTape.state = State.Z ∧ score finalTape = ones6 ∧
    ∀ m : Nat, m < runtime6 → ∀ c : Conf, run m blank = some c → c.state ≠ State.Z :=
  ⟨fullRun, rfl, score_terminal (w₂).length (a w₂ s₂) (phase w₂ s₂).b, fullRun.exact⟩

#print axioms exactResult
end Champion
