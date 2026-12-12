import Champion

/-!
The same transition table started in C has a closed family of strictly
positive returns. This proof treats that separate pointed machine.
-/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096

def fromState (q : State) : Conf := ⟨[], .R, q, []⟩

namespace Short
local notation "o" => false
local notation "i" => true

def shortHead : Tape := [i,i]
def out (w : Tape) := digits w ++ shortHead
def body (w : Tape) := mark ++ out w

theorem shortEnd (r : Tape) :
    Goes (E0 shortHead r) 10 (C1 shortHead (i :: i :: r)) := by rfl

/-- A C head reading the blank immediately after a run of 3(b+1) ones. -/
def K (w : Tape) (b : Nat) : Conf := ⟨ones (3*(b+1)) ++ body w, .R, .C, []⟩

def exposed (b : Nat) : Tape := i :: i :: i :: i :: o :: ones (3*(b+1))

theorem cInit : Goes (fromState .C) 27 (K [] 0) := by rfl

theorem prepare (w : Tape) (b : Nat) :
    Goes (K w b) (25+9*b) (E0 (out w) (exposed b)) := by
  have h : Goes (K w b) 2 (E0 (ones (3*b+2) ++ body w) [i]) := by
    unfold K
    rw [show 3*(b+1) = 3*b+2+1 by omega, ones_succ]
    rfl
  have k := h.thenRun (leftSweep _ _ (3*b+2))
  have eq : ones (3*b+2) ++ [i] = ones (3*(b+1)) := by
    rw [show [i] = ones 1 from rfl, ←ones_add, show 3*b+2+1 = 3*(b+1) by omega]
  rw [eq] at k
  exact (k.thenRun (cut (out w) _)).time (by omega)

theorem turn (w : Tape) (b : Nat) :
    Goes (C1 (out w) (exposed b)) (10+3*b) (K w (b+1)) := by
  have s := scanSweep (i :: body w) [] (3*(b+1))
  rw [List.append_nil] at s
  have t := (openRight (out w) (ones (3*(b+1)))).thenRun s
  have u : Goes (scan (ones (3*(b+1)) ++ i :: body w) []) 2 (K w (b+1)) := by
    unfold K
    rw [show 3*(b+1+1) = 2+(3*(b+1)+1) by omega, ones_split,
      ones_split (3*(b+1)) 1]
    rfl
  exact (t.thenRun u).time (by omega)

theorem cPositive (w : Tape) (b : Nat) (hv : 0 < val w) :
    Goes (K w b) (39+12*b+12*tz w) (K (dec w) (b+1)) := by
  have t := (prepare w b).thenRun (decrement w shortHead _ hv)
  exact (t.thenRun (turn (dec w) b)).time (by omega)

theorem cEnd (w : Tape) : Goes (C1 (out w) (ones 4)) 7 (K w 0) := by rfl

theorem cZero (w : Tape) (b : Nat) (hv : val w = 0) :
    Goes (K w b) (54+12*b+12*w.length) (K (resetWord w.length b) 0) := by
  have t := prepare w b
  rw [out, zero_info w hv] at t
  have t := t.thenRun (leftSweep shortHead _ (3*w.length))
  have t := t.thenRun (shortEnd _)
  have eq : i :: i :: (ones (3*w.length) ++ exposed b) =
      ones (3*(w.length+2)) ++ (o :: ones (3*(b+1))) := by
    rw [show 3*(w.length+2) = 2+(3*w.length+4) by omega,
      ones_split 2, ones_split (3*w.length) 4]
    rfl
  rw [eq] at t
  have t := t.thenRun (triples shortHead _ (w.length+2))
  rw [ones_succ (w.length+1), digits, List.append_assoc] at t
  have t := t.thenRun (shortZero _ _)
  rw [←ones_succ, show 3*(b+1)+1 = 3*b+4 by omega, ones_add (3*b) 4] at t
  have t := t.thenRun (triples _ _ b)
  have e := cEnd (resetWord w.length b)
  rw [out,resetWord,digits_append,digits,List.append_assoc,List.append_assoc] at e
  exact (t.thenRun e).time (by omega)

theorem unbounded (m : Nat) (w : Tape) (b : Nat) :
    ∃ c n, m < n ∧ Goes (K w b) n c := by
  induction m generalizing w b with
  | zero =>
    by_cases e : val w = 0
    · exact ⟨_,_,by omega,cZero w b e⟩
    · exact ⟨_,_,by omega,cPositive w b (by omega)⟩
  | succ m ih =>
    by_cases e : val w = 0
    · obtain ⟨c,n,h,g⟩ := ih (resetWord w.length b) 0
      exact ⟨c,_,by omega,(cZero w b e).thenRun g⟩
    · obtain ⟨c,n,h,g⟩ := ih (dec w) (b+1)
      exact ⟨c,_,by omega,(cPositive w b (by omega)).thenRun g⟩

theorem cNonhalt (m : Nat) (d : Conf) (run : Goes (fromState .C) m d) :
    d.state ≠ .Z := by
  obtain ⟨c,n,h,g⟩ := unbounded m [] 0
  exact (cInit.thenRun g).exact m (by omega) d run

#print axioms cNonhalt
end Short
end Champion
