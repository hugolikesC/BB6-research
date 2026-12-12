import ChampionMacros

/-! Aggregate the work of a whole counter. No huge number is evaluated. -/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096

def zeros (n : Nat) : Tape := List.replicate n false

theorem len_zero (n : Nat) : (zeros n).length = n := List.length_replicate ..

theorem val_zero (n : Nat) : val (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold zeros at ih ⊢
    rw [List.replicate_succ, val, ih]

theorem sameZeros (w : Tape) (h b : Nat) (z : val w = 0) :
    S w h b = S (zeros w.length) h b := by
  unfold S base outer
  rw [zero_info w z, zero_info _ (val_zero _), len_zero]

structure Phase where
  h : Nat
  b : Nat
  t : Nat

/-- Provisional time includes 12 per increment in place of weighted carries.
    Subtracting 12 times the initial population count accounts for this. -/
def crunch : Nat → Nat → Nat → Phase
  | 0, h, b => ⟨h,b,0⟩
  | n+1, h, b =>
    let rest := crunch n (h+3*b+5) (G b)
    ⟨rest.h, rest.b, 75+4*h+3*b+gain b+rest.t⟩

theorem crunch_t (n h b : Nat) : 12*n ≤ (crunch n h b).t := by
  induction n generalizing h b with
  | zero => simp
  | succ n ih =>
    rw [crunch]
    have := ih (h+3*b+5) (G b)
    dsimp
    omega

theorem crunch_mod (n h b : Nat) :
    (crunch n h b).h % 3 = (h + 2*n) % 3 := by
  induction n generalizing h b with
  | zero => simp [crunch]
  | succ n ih =>
    simp only [crunch, ih]
    omega

theorem G_odd (b : Nat) (pos : b > 0) : G b % 2 = 1 := by
  cases b with
  | zero => contradiction
  | succ b =>
    have := pow2_pos b
    rw [G, Nat.pow_succ]
    omega

theorem crunch_parity (n h b : Nat) (odd : b % 2 = 1) :
    (crunch n h b).h % 2 = h % 2 := by
  induction n generalizing h b with
  | zero => rfl
  | succ n ih =>
    have o1 := G_odd b (by omega)
    simp only [crunch, ih _ _ o1]
    omega

theorem crunch_runs (n h b : Nat) (w : Tape) (wn : val w = n) :
    Goes (S w h b) ((crunch n h b).t - 12*pop w)
      (S (zeros w.length) (crunch n h b).h (crunch n h b).b) := by
  induction n generalizing h b w with
  | zero =>
    rw [sameZeros w h b wn, crunch]
    simp only [Nat.zero_sub]
    rfl
  | succ n ih =>
    have pos : val w > 0 := by omega
    obtain ⟨e, l, p⟩ := dec_info w pos
    have k := (inc w h b pos).thenRun (ih (h+3*b+5) (G b) (dec w) (by omega))
    rw [l] at k
    simp only [crunch]
    apply k.time
    unfold incTime
    have := pop_le (dec w)
    have := crunch_t n (h+3*b+5) (G b)
    omega

def start (w : Tape) (s : Nat) := S w (3*s+2) (G s)
def phase (w : Tape) (s : Nat) := crunch (val w) (3*s+2) (G s)
def a (w : Tape) (s : Nat) := (phase w s).h / 3
def period (w : Tape) (s : Nat) := (phase w s).t - 12*pop w
def next (w : Tape) (s : Nat) := resetWord w.length (a w s)
def bridge (w : Tape) (s : Nat) := resetTime w.length (a w s) (phase w s).b

theorem phase_mod1 (w : Tape) (s : Nat) (r : val w % 3 = 1) :
    (phase w s).h = 3*a w s + 1 := by
  unfold a phase
  have := crunch_mod (val w) (3*s+2) (G s)
  omega

theorem phase_mod2 (w : Tape) (s : Nat) (r : val w % 3 = 2) :
    (phase w s).h = 3*a w s := by
  unfold a phase
  have := crunch_mod (val w) (3*s+2) (G s)
  omega

theorem firstCase (w : Tape) (s : Nat) (r : val w % 3 = 1) :
    Goes (start w s) (period w s + bridge w s)
      (start (next w s) (phase w s).b) := by
  have k : Goes (start w s) (period w s)
      (S (zeros w.length) (phase w s).h (phase w s).b) :=
    crunch_runs _ _ _ w rfl
  rw [phase_mod1 w s r] at k
  have t := reset (zeros w.length) (a w s) (phase w s).b (val_zero _)
  rw [len_zero] at t
  exact k.thenRun t

theorem secondCase (w : Tape) (s : Nat) (r : val w % 3 = 2) :
    Goes (start w s) (period w s + haltTime w.length (a w s))
      (terminal w.length (a w s) (phase w s).b) := by
  have k : Goes (start w s) (period w s)
      (S (zeros w.length) (phase w s).h (phase w s).b) :=
    crunch_runs _ _ _ w rfl
  rw [phase_mod2 w s r] at k
  have t := halt (zeros w.length) (a w s) (phase w s).b (val_zero _)
  rw [len_zero] at t
  exact k.thenRun t

def w₀ := ones 3
def s₀ := 6

set_option maxHeartbeats 3000000 in
theorem initPrefix :
    Goes blank 821 (E0 (digits (ones 6) ++ (ones 2 ++ base w₀)) (rc 0)) := by rfl

theorem init : Goes blank 27965 (start w₀ s₀) := by
  have k := initPrefix.thenRun (fullDrain (ones 2 ++ base w₀) 6)
  unfold start S s₀
  rw [ones_split (3*6) 2]
  exact k
end Champion
