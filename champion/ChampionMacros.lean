import ChampionCounters

/-! A time-weighted macro calculus for the mxdys June 2025 table. -/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096
local notation "o" => false
local notation "i" => true

def outer (w : Tape) : Tape := digits w ++ header
def base (w : Tape) : Tape := mark ++ outer w
def S (w : Tape) (h b : Nat) := E0 (ones h ++ base w) (rc b)
def more (b : Nat) := o :: o :: ones (3*(b+1))
def ready (h b : Nat) := i :: i :: i :: i :: o :: (ones (h+3) ++ more b)

theorem toReady (w : Tape) (h b : Nat) :
    Goes (S w h b) (3*h+17) (E0 (outer w) (ready h b)) := by
  have k := (leftSweep (base w) (rc b) h).thenRun (cut (outer w) _)
  unfold ready
  rw [ones_split]
  exact k

theorem incReturn (w : Tape) (h b : Nat) :
    Goes (C1 (outer w) (ready h b)) (42+h+3*b+gain b)
      (S w (h+3*b+5) (G b)) := by
  have t := scanSweep (i :: base w) (more b) (h+3)
  have k := (openRight (outer w) _).thenRun t
  have k := k.thenRun (closeRight _ (ones (3*(b+1))))
  have k := k.thenRun (tailDrain _ b)
  unfold S
  rw [show h+3*b+5 = 3*b+(1+((h+3)+1)) by omega,
      ones_split, ones_split 1, ones_split (h+3)]
  exact k.time (by omega)

def incTime (w : Tape) (h b : Nat) := 63 + 4*h + 3*b + 12*tz w + gain b

theorem inc (w : Tape) (h b : Nat) (pos : 0 < val w) :
    Goes (S w h b) (incTime w h b) (S (dec w) (h+3*b+5) (G b)) := by
  have k := (toReady w h b).thenRun (decrement w header _ pos)
  exact (k.thenRun (incReturn (dec w) h b)).time (by unfold incTime; omega)

theorem digits_append (x y : Tape) : digits (x ++ y) = digits x ++ digits y := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simp only [List.cons_append, digits, ih, List.append_assoc]

def resetWord (L a : Nat) := ones a ++ (o :: ones (L+1))
def changed (L : Nat) : Tape := u ++ outer (ones (L+1))

theorem resetWord_info (L a : Nat) :
    val (resetWord L a) + 1 = 2^a * (2^(L+2)-1) ∧
    (resetWord L a).length = L+a+2 ∧
    pop (resetWord L a) = L+a+1 := by
  unfold resetWord
  constructor
  · rw [val_ones_aux, val, val_ones, G, Nat.pow_succ 2 (L+1), Nat.mul_comm (2^(L+1))]
    have := pow2_pos (L+1)
    congr 1
    omega
  constructor
  · simp [ones]; omega
  · induction a with
    | zero => rw [show ones 0 = [] from rfl, List.nil_append, pop, pop_ones, Nat.add_zero]
    | succ a ih => rw [ones_succ, List.cons_append, pop, ih]; omega

theorem readyZero (w : Tape) (h b : Nat) (z : val w = 0) :
    Goes (S w h b) (3*h+12*w.length+53)
      (C1 (changed w.length) (ones (h+4) ++ more b)) := by
  have k := toReady w h b
  rw [outer, zero_info w z] at k
  have k := k.thenRun (leftSweep header _ (3*w.length))
  have k := k.thenRun (leftEnd _)
  have r : i :: i :: (ones (3*w.length) ++ ready h b) =
      ones (3*(w.length+2)) ++ (o :: (ones (h+3) ++ more b)) := by
    rw [show 3*(w.length+2) = 2+(3*w.length+4) by omega,
        ones_split 2, ones_split (3*w.length) 4]
    rfl
  rw [r] at k
  have k := k.thenRun (triples header _ (w.length+2))
  rw [ones_succ (w.length+1), digits, List.append_assoc] at k
  have k := k.thenRun (shortZero _ _)
  rw [ones_succ (h+3), List.cons_append]
  exact k.time (by omega)

theorem zeroCase (w : Tape) (a m b : Nat) (z : val w = 0) :
    Goes (S w (3*a+m) b) (12*w.length+12*a+3*m+53)
      (C1 (outer (resetWord w.length a)) (ones (m+4) ++ more b)) := by
  have k := readyZero w (3*a+m) b z
  rw [Nat.add_assoc (3*a) m 4, ones_split] at k
  have k := k.thenRun (triples _ _ a)
  rw [outer, resetWord, digits_append, digits, List.append_assoc, List.append_assoc]
  exact k.time (by omega)

theorem startAgain (w : Tape) (r : Tape) :
    Goes (C1 (outer w) (ones 5 ++ o :: o :: r)) 9 (C1 (ones 2 ++ base w) r) := by rfl

def resetTime (L a b : Nat) := 12*L + 12*a + 3*b + 97 + gain b

theorem reset (w : Tape) (a b : Nat) (z : val w = 0) :
    Goes (S w (3*a+1) b) (resetTime w.length a b)
      (S (resetWord w.length a) (3*b+2) (G b)) := by
  have k := (zeroCase w a 1 b z).thenRun (startAgain _ (ones (3*(b+1))))
  have k := k.thenRun (tailDrain _ b)
  unfold S
  rw [ones_split (3*b) 2]
  exact k.time (by unfold resetTime; omega)

def terminal (L a b : Nat) : Conf :=
  ⟨[i,i,i,o,i,o,o,i] ++ outer (resetWord L a), Dir.R, State.Z, ones (3*b+2)⟩

theorem finish (L a b : Nat) :
    Goes (C1 (outer (resetWord L a)) (ones 4 ++ more b)) 7 (terminal L a b) := by
  rw [more, show 3*(b+1) = 3*b+2+1 by omega, ones_succ]
  rfl

def haltTime (L a : Nat) := 12*L+12*a+60

theorem halt (w : Tape) (a b : Nat) (z : val w = 0) :
    Goes (S w (3*a) b) (haltTime w.length a) (terminal w.length a b) := by
  have k := (zeroCase w a 0 b z).thenRun (finish _ _ _)
  exact k.time (by unfold haltTime; omega)

def score (c : Conf) : Nat := pop c.left + pop c.right

theorem pop_append (x y : Tape) : pop (x ++ y) = pop x + pop y := by
  induction x with
  | nil => simp [pop]
  | cons b x ih => cases b <;> simp only [List.cons_append, pop, ih] <;> omega

theorem pop_digits (x : Tape) : pop (digits x) + 2*pop x = 3*x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simp only [digits, pop_append, d, u, pop, List.length_cons] <;> omega

theorem score_terminal (L a b : Nat) :
    score (terminal L a b) = L + a + 3*b + 16 := by
  obtain ⟨_, len, p⟩ := resetWord_info L a
  have d0 := pop_digits (resetWord L a)
  simp only [score, terminal, outer, header, pop_append, pop_ones, pop]
  omega
end Champion
