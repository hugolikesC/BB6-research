import Champion

/-!
Control the scale at every macro. The binary tower bounds here concern
the exhibited witness, not all six-state Turing machines.
-/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def B : Nat → Nat
  | 0 => 1
  | n+1 => 2^(B n)

def D10 : Nat → Nat
  | 0 => 1
  | n+1 => 10^(D10 n)

theorem B_gt (k : Nat) : k < B k := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih =>
    have p : B k < 2^(B k) := Nat.lt_two_pow_self
    rw [B]
    omega

theorem B_le {k l : Nat} (e : k ≤ l) : B k ≤ B l := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step l h ih =>
    rw [B]
    exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

theorem B_lt {k l : Nat} (e : k < l) : B k < B l := by
  have h := B_le (show k+1 ≤ l by omega)
  rw [B] at h
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self h

theorem bigGrowth (b : Nat) (h : 63 ≤ b) : 64*b ≤ G b := by
  induction h with
  | refl => decide
  | @step b hb ih =>
    have hb0 : 63 ≤ b := hb
    rw [G, Nat.pow_succ]
    unfold G at ih
    omega

theorem stepLower (k b : Nat) (h : B k < b) : B (k+1) < G b := by
  have p := Nat.pow_le_pow_right (n := 2) (by decide) (show B k + 1 ≤ b by omega)
  rw [Nat.pow_succ] at p
  have p1 := B_gt k
  have p2 : 2^1 ≤ 2^(B k) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [B, G]
  omega

theorem stepUpper (k b : Nat) (h : 9*(b*b) < B (k+1)) (lo : 63 ≤ b) :
    9*(G b * G b) < B (k+1+1) := by
  have q := Nat.mul_le_mul_right b lo
  have p := Nat.pow_le_pow_right (n := 2) (by decide) (show b+b+4 ≤ B (k+1) by omega)
  rw [Nat.pow_add, Nat.pow_add] at p
  have r := Nat.mul_le_mul (show G b ≤ 2^b from Nat.sub_le _ _) (show G b ≤ 2^b from Nat.sub_le _ _)
  have s := Nat.mul_pos (pow2_pos b) (pow2_pos b)
  rw [B]
  omega

theorem resetBand (L h b k : Nat) (hl : L ≤ 2*b+2)
    (hh : 3*b ≤ h) (hh' : h ≤ 4*b+5) (lo : 63 ≤ b)
    (low : B k < b) (high : 9*(b*b) < B (k+1)) :
    G b < val (resetWord L (h/3)) ∧
    val (resetWord L (h/3)) + (k+1) + 1 < B (k+1+1) := by
  obtain ⟨e,_,_⟩ := resetWord_info L (h/3)
  have hA : b ≤ h/3 := by omega
  have hC : 2^2 ≤ 2^(L+2) := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · have p := Nat.pow_le_pow_right (n := 2) (by decide) hA
    have s := Nat.mul_le_mul p (show 3 ≤ 2^(L+2)-1 by omega)
    have t := pow2_pos b
    rw [G]
    omega
  · have u := Nat.mul_le_mul_left (2^(h/3)) (show 2^(L+2)-1 ≤ 2^(L+2) by omega)
    rw [←Nat.pow_add] at u
    have x := Nat.pow_le_pow_right (n := 2) (by decide)
      (show h/3 + (L+2) ≤ 4*b+4 by omega)
    have q := Nat.mul_le_mul_right b lo
    have y := Nat.pow_le_pow_right (n := 2) (by decide)
      (show 4*b+4+1 ≤ B (k+1) by omega)
    rw [Nat.pow_succ] at y
    have p := B_gt k
    have v : 4*b+4 < 2^(4*b+4) := Nat.lt_two_pow_self
    rw [B]
    omega

structure Good (L h b k t : Nat) : Prop where
  big : 63 ≤ b
  len : L ≤ b
  head : h ≤ b
  fromBelow : 6*(b*b) ≤ t
  fromAbove : t ≤ 8*(b*b)
  lower : B k < b
  upper : 9*(b*b) < B (k+1)
  resetLower : b < val (resetWord L (h/3))
  resetUpper : val (resetWord L (h/3)) + k + 1 < B (k+1)

theorem Good.advance {L h b k t : Nat} (g : Good L h b k t)
    (L' h' cost : Nat) (hl : L' ≤ 2*b+2) (hh : 3*b ≤ h')
    (hh' : h' ≤ 4*b+5) (hc : cost ≤ 30*b) :
    Good L' h' (G b) (k+1) (t+(cost+gain b)) := by
  have g1 := g.big
  have g2 := bigGrowth b g1
  have g3 := g.fromAbove
  have g4 := Nat.mul_le_mul (show 8*b ≤ G b by omega) (show b ≤ G b by omega)
  rw [Nat.mul_assoc] at g4
  have g5 := Nat.mul_le_mul_right (G b) (show 55 ≤ G b by omega)
  have hB := resetBand L' h' b k hl hh hh' g1 g.lower g.upper
  refine ⟨by omega, by omega, by omega, ?_, ?_, stepLower k b g.lower,
          stepUpper k b g.upper g1, hB.1, hB.2⟩ <;> unfold gain <;> omega

theorem tz_le (w : Tape) : tz w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x w ih => cases x <;> simp [tz, ih]

theorem goodCrunch (n h b k t : Nat) (w : Tape) (wn : val w = n)
    (g : Good w.length h b k t) :
    Good w.length (crunch n h b).h (crunch n h b).b (k+n)
      (t+((crunch n h b).t-12*pop w)) := by
  induction n generalizing h b k t w with
  | zero =>
    simp only [crunch, Nat.zero_sub, Nat.add_zero]
    exact g
  | succ n ih =>
    have p : 0 < val w := by omega
    obtain ⟨e,l,popdec⟩ := dec_info w p
    have gb := g.big
    have gl := g.len
    have gh := g.head
    have tz0 := tz_le w
    have adv := g.advance (dec w).length (h+3*b+5) (63+4*h+3*b+12*tz w)
      (by omega) (by omega) (by omega) (by omega)
    have gn := ih _ _ _ _ (dec w) (by omega) adv
    rw [l, show k+1+n = k+n.succ by omega] at gn
    simp only [crunch]
    have := pop_le (dec w)
    have := crunch_t n (h+3*b+5) (G b)
    rw [show t + (75 + 4*h + 3*b + gain b + (crunch n (h+3*b+5) (G b)).t - 12*pop w) =
      t + (63+4*h+3*b+12*tz w+gain b) +
      ((crunch n (h+3*b+5) (G b)).t - 12*pop (dec w)) by omega]
    exact gn

def AtStart (w : Tape) (s k t : Nat) := Good w.length (3*s+2) (G s) k t

theorem goodPhase (w : Tape) (s k t : Nat) (g : AtStart w s k t) :
    Good w.length (phase w s).h (phase w s).b (k+val w) (t+period w s) :=
  goodCrunch _ _ _ _ _ w rfl g

theorem afterBridge (w : Tape) (s k t : Nat) (g : AtStart w s k t) :
    AtStart (next w s) (phase w s).b (k+val w+1) (t+(period w s + bridge w s)) := by
  have q := goodPhase w s k t g
  have qb := q.big
  have ql := q.len
  have qh := q.head
  have qa : a w s ≤ (phase w s).b := by unfold a; omega
  obtain ⟨_, l,_⟩ := resetWord_info w.length (a w s)
  have adv := q.advance (next w s).length (3*(phase w s).b+2)
    (12*w.length + 12*a w s + 3*(phase w s).b + 97)
    (by unfold next; omega) (by omega) (by omega) (by omega)
  rw [←Nat.add_assoc t]
  exact adv

theorem finishBand (w : Tape) (s k t : Nat) (g : AtStart w s k t) :
    let k' := k+val w
    let M := w.length+a w s+3*(phase w s).b+16
    let T := t+(period w s+haltTime w.length (a w s))
    B k' < M ∧ M < T ∧ T < B (k'+1) := by
  have q := goodPhase w s k t g
  obtain ⟨qb,ql,qh,lo,hi,b0,b1,_,_⟩ := q
  have qq := Nat.mul_le_mul_right (phase w s).b qb
  dsimp only [a,haltTime]
  omega
end Champion
