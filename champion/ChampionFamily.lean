import ChampionC

/-! Relative runtimes of the other choices of initial state.
This module specializes the two reset rules to a two-bit left header.
The ordinary decrement and tail work use the same proofs as in the main run. -/
namespace Champion.Short
set_option autoImplicit false
set_option maxRecDepth 4096
local notation "o" => false
local notation "i" => true

def checkpoint (w : Tape) (h b : Nat) := E0 (ones h ++ body w) (rc b)

theorem toMark (w : Tape) (h b : Nat) :
    Goes (checkpoint w h b) (3*h+17) (E0 (out w) (ready h b)) := by
  have k := (leftSweep (body w) (rc b) h).thenRun (cut (out w) _)
  unfold ready
  rw [ones_split]
  exact k

theorem backToMark (w : Tape) (h b : Nat) :
    Goes (C1 (out w) (ready h b)) (42+h+3*b+gain b)
      (checkpoint w (h+3*b+5) (G b)) := by
  have t := scanSweep (i :: body w) (more b) (h+3)
  have k := (openRight (out w) _).thenRun t
  have k := k.thenRun (closeRight _ (ones (3*(b+1))))
  have k := k.thenRun (tailDrain _ b)
  unfold checkpoint
  rw [show h+3*b+5 = 3*b+(1+((h+3)+1)) by omega,
      ones_split, ones_split 1, ones_split (h+3)]
  exact k.time (by omega)

theorem increment (w : Tape) (h b : Nat) (pos : 0 < val w) :
    Goes (checkpoint w h b) (incTime w h b) (checkpoint (dec w) (h+3*b+5) (G b)) := by
  have k := (toMark w h b).thenRun (decrement w shortHead _ pos)
  exact (k.thenRun (backToMark (dec w) h b)).time (by unfold incTime; omega)

def updated (L : Nat) : Tape := u ++ out (ones (L+1))

theorem zeroReady (w : Tape) (h b : Nat) (z : val w = 0) :
    Goes (checkpoint w h b) (3*h+12*w.length+39)
      (C1 (updated w.length) (ones (h+4) ++ more b)) := by
  have k := toMark w h b
  rw [out, zero_info w z] at k
  have k := k.thenRun (leftSweep shortHead _ (3*w.length))
  have k := k.thenRun (shortEnd _)
  have r : i :: i :: (ones (3*w.length) ++ ready h b) =
      ones (3*(w.length+2)) ++ (o :: (ones (h+3) ++ more b)) := by
    rw [show 3*(w.length+2) = 2+(3*w.length+4) by omega,
        ones_split 2, ones_split (3*w.length) 4]
    rfl
  rw [r] at k
  have k := k.thenRun (triples shortHead _ (w.length+2))
  rw [ones_succ (w.length+1), digits, List.append_assoc] at k
  have k := k.thenRun (shortZero _ _)
  rw [ones_succ (h+3), List.cons_append]
  exact k.time (by omega)

theorem zeroOut (w : Tape) (a m b : Nat) (z : val w = 0) :
    Goes (checkpoint w (3*a+m) b) (12*w.length+12*a+3*m+39)
      (C1 (out (resetWord w.length a)) (ones (m+4) ++ more b)) := by
  have k := zeroReady w (3*a+m) b z
  rw [Nat.add_assoc (3*a) m 4, ones_split] at k
  have k := k.thenRun (triples _ _ a)
  rw [out, resetWord, digits_append, digits, List.append_assoc, List.append_assoc]
  exact k.time (by omega)

theorem rebuild (w : Tape) (r : Tape) :
    Goes (C1 (out w) (ones 5 ++ o :: o :: r)) 9 (C1 (ones 2 ++ body w) r) := by rfl

def resetCost (L a b : Nat) := 12*L + 12*a + 3*b + 83 + gain b

theorem reenter (w : Tape) (a b : Nat) (z : val w = 0) :
    Goes (checkpoint w (3*a+1) b) (resetCost w.length a b)
      (checkpoint (resetWord w.length a) (3*b+2) (G b)) := by
  have k := (zeroOut w a 1 b z).thenRun (rebuild _ (ones (3*(b+1))))
  have k := k.thenRun (tailDrain _ b)
  unfold checkpoint
  rw [ones_split (3*b) 2]
  exact k.time (by unfold resetCost; omega)

def ending (L a b : Nat) : Conf :=
  ⟨[i,i,i,o,i,o,o,i] ++ out (resetWord L a), Dir.R, State.Z, ones (3*b+2)⟩

theorem finishShort (L a b : Nat) :
    Goes (C1 (out (resetWord L a)) (ones 4 ++ more b)) 7 (ending L a b) := by
  rw [more, show 3*(b+1) = 3*b+2+1 by omega, ones_succ]
  rfl

def haltCost (L a : Nat) := 12*L+12*a+46

theorem stop (w : Tape) (a b : Nat) (z : val w = 0) :
    Goes (checkpoint w (3*a) b) (haltCost w.length a) (ending w.length a b) := by
  have k := (zeroOut w a 0 b z).thenRun (finishShort _ _ _)
  exact k.time (by unfold haltCost; omega)

theorem scoreEnding (L a b : Nat) :
    score (ending L a b) = L + a + 3*b + 13 := by
  obtain ⟨_, len, p⟩ := resetWord_info L a
  have d0 := pop_digits (resetWord L a)
  simp only [score, ending, out, shortHead, pop_append, pop_ones, pop]
  omega

theorem zeroRep (w : Tape) (h b : Nat) (z : val w = 0) :
    checkpoint w h b = checkpoint (zeros w.length) h b := by
  unfold checkpoint body out
  rw [zero_info w z, zero_info _ (val_zero _), len_zero]

theorem drain (n h b : Nat) (w : Tape) (wn : val w = n) :
    Goes (checkpoint w h b) ((crunch n h b).t - 12*pop w)
      (checkpoint (zeros w.length) (crunch n h b).h (crunch n h b).b) := by
  induction n generalizing h b w with
  | zero =>
    rw [zeroRep w h b wn, crunch]
    simp only [Nat.zero_sub]
    rfl
  | succ n ih =>
    have pos : val w > 0 := by omega
    obtain ⟨e, l, p⟩ := dec_info w pos
    have k := (increment w h b pos).thenRun (ih (h+3*b+5) (G b) (dec w) (by omega))
    rw [l] at k
    simp only [crunch]
    apply k.time
    unfold incTime
    have := pop_le (dec w)
    have := crunch_t n (h+3*b+5) (G b)
    omega

def entry (w : Tape) (s : Nat) := checkpoint w (3*s+2) (G s)

def cross (w : Tape) (s : Nat) := resetCost w.length (a w s) (phase w s).b

theorem again (w : Tape) (s : Nat) (r : val w % 3 = 1) :
    Goes (entry w s) (period w s + cross w s)
      (entry (next w s) (phase w s).b) := by
  have k : Goes (entry w s) (period w s)
      (checkpoint (zeros w.length) (phase w s).h (phase w s).b) :=
    drain _ _ _ w rfl
  rw [phase_mod1 w s r] at k
  have t := reenter (zeros w.length) (a w s) (phase w s).b (val_zero _)
  rw [len_zero] at t
  exact k.thenRun t

theorem last (w : Tape) (s : Nat) (r : val w % 3 = 2) :
    Goes (entry w s) (period w s + haltCost w.length (a w s))
      (ending w.length (a w s) (phase w s).b) := by
  have k : Goes (entry w s) (period w s)
      (checkpoint (zeros w.length) (phase w s).h (phase w s).b) :=
    drain _ _ _ w rfl
  rw [phase_mod2 w s r] at k
  have t := stop (zeros w.length) (a w s) (phase w s).b (val_zero _)
  rw [len_zero] at t
  exact k.thenRun t

local notation "x₁" => (next w₀ s₀)
local notation "y₁" => (Phase.b (phase w₀ s₀))
local notation "x₂" => (next x₁ y₁)
local notation "y₂" => (Phase.b (phase x₁ y₁))

set_option maxHeartbeats 3000000


theorem bInit : Goes (fromState .B) 27959 (start w₀ s₀) := by
  have h : Goes (fromState .B) 815
      (E0 (digits (ones 6) ++ (ones 2 ++ base w₀)) (rc 0)) := by rfl
  have k := h.thenRun (fullDrain (ones 2 ++ base w₀) 6)
  unfold start S s₀
  rw [ones_split (3*6) 2]
  exact k

def afterShort := E0 (digits (ones 6) ++ (ones 2 ++ body w₀)) (rc 0)

theorem shortDrain : Goes afterShort 27144 (entry w₀ s₀) := by
  have k := fullDrain (ones 2 ++ body w₀) 6
  unfold entry checkpoint s₀
  rw [ones_split (3*6) 2]
  exact k

private def firstTurn := E0 [i,i,i,i,i,i,o,o,i,i,i] (rc 2)
private def nextTurn := E0 (ones 9 ++ [o,i,i,i,i,o,o] ++ ones 9) (ones 9)

private theorem finishPrefix : Goes firstTurn 501 afterShort := by
  have h : Goes firstTurn 250 nextTurn := by rfl
  have k : Goes nextTurn 251 afterShort := by rfl
  exact h.thenRun k

theorem dInit : Goes (fromState .D) 27895 (entry w₀ s₀) := by
  have p : Goes (fromState .D) 250 firstTurn := by rfl
  have h := (p.thenRun finishPrefix).thenRun shortDrain
  exact h.time (m:=27895) (by decide)

theorem eInit : Goes (fromState .E) 27896 (entry w₀ s₀) := by
  have p : Goes (fromState .E) 251 firstTurn := by rfl
  have h := (p.thenRun finishPrefix).thenRun shortDrain
  exact h.time (m:=27896) (by decide)

theorem fInit : Goes (fromState .F) 27895 (entry w₀ s₀) := by
  have p : Goes (fromState .F) 250 firstTurn := by rfl
  have h := (p.thenRun finishPrefix).thenRun shortDrain
  exact h.time (m:=27895) (by decide)

def Savings (q : State) (steps marked : Nat) : Prop :=
  ∃ n d, Goes (fromState q) n d ∧ d.state = .Z ∧ n+steps = runtime6 ∧
    score d + marked = ones6 ∧
    ∀ m : Nat, m < n → ∀ e, Goes (fromState q) m e → e.state ≠ .Z

private theorem bTime (a b c : Nat) :
    27959+a+b+c+6 = 27965+a+b+c := by omega

private theorem bScore (L a b : Nat) :
    score (terminal L a b) + 0 = L + a + 3*b + 16 := score_terminal L a b

theorem bResult : Savings .B 6 0 := by
  have g := ((bInit.thenRun (firstCase w₀ s₀ r₀)).thenRun (firstCase x₁ y₁ r₁.1)).thenRun
    (secondCase x₂ y₂ r₂)
  exact ⟨_,_,g,rfl,bTime _ _ _,bScore (List.length x₂) (a x₂ y₂) (phase x₂ y₂).b,g.exact⟩

private theorem crossing (w : Tape) (s : Nat) :
    cross w s + 14 = bridge w s := by unfold cross bridge resetCost resetTime; omega

private theorem endingTime (w : Tape) (s : Nat) :
    haltCost w.length (a w s) + 14 = haltTime w.length (a w s) := by
  unfold haltCost haltTime
  omega

private theorem totalTime (t dt p q r a b c x y z : Nat)
    (h : t+dt = 27965+42) (e : a+14=x) (f : b+14=y) (g : c+14=z) :
    t+(p+a)+(q+b)+(r+c)+dt = 27965+(p+x)+(q+y)+(r+z) := by omega

private theorem endingScore (L a b : Nat) :
    score (ending L a b) + 3 = L+a+3*b+16 := by rw [scoreEnding]

theorem shortResult (q : State) (t dt : Nat)
    (p : Goes (fromState q) t (entry w₀ s₀)) (offset : t+dt = 27965+42) :
    Savings q dt 3 := by
  have g := ((p.thenRun (again w₀ s₀ r₀)).thenRun (again x₁ y₁ r₁.1)).thenRun
    (last x₂ y₂ r₂)
  exact ⟨_,_,g,rfl,totalTime _ _ _ _ _ _ _ _ _ _ _ offset
    (crossing w₀ s₀) (crossing x₁ y₁) (endingTime x₂ y₂), endingScore _ _ _,g.exact⟩

theorem otherStarts :
    Savings .B 6 0 ∧ (∀ n d, Goes (fromState .C) n d → d.state ≠ .Z) ∧
    Savings .D 112 3 ∧ Savings .E 111 3 ∧ Savings .F 112 3 :=
  ⟨bResult, cNonhalt, shortResult .D _ _ dInit rfl, shortResult .E _ _ eInit rfl,
    shortResult .F _ _ fInit rfl⟩

#print axioms otherStarts
end Champion.Short
