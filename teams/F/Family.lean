import Champion
/-!
  The exact effect of changing the initial state of the June 2025 table.
  Uses the coordinator's Champion calculus. The notation here is for the
  alternate 11 header. The counter widths, counter values and seed sequence
  are shared, so we can compare the times without any tower evaluations.
-/
namespace Family
open Champion
open Champion.State
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
local notation "i" => true
local notation "o" => false

def entry (q : State) : Conf := ⟨[],Dir.R,q,[]⟩
def short (w : Tape) := digits w ++ ones 2
def stem (w : Tape) := mark ++ short w
def P (w : Tape) (h b : Nat) := E0 (ones h ++ stem w) (rc b)
def beginAt (w : Tape) (s : Nat) := P w (3*s+2) (G s)

theorem mergeAt (q : State) (n : Nat)
    (k : Goes (entry q) n (E0 (digits (ones 6) ++ (ones 2 ++ stem w₀)) (rc 0))) :
    Goes (entry q) (n+27144) (beginAt w₀ s₀) := by
  have a := k.thenRun (fullDrain (ones 2 ++ stem w₀) 6)
  unfold beginAt P s₀
  rw [ones_split (3*6) 2]
  exact a

theorem fromD : Goes (entry D) 27895 (beginAt w₀ s₀) :=
  mergeAt D 751 (by rfl)
theorem fromE : Goes (entry E) 27896 (beginAt w₀ s₀) :=
  mergeAt E 752 (by rfl)
theorem fromF : Goes (entry F) 27895 (beginAt w₀ s₀) :=
  mergeAt F 751 (by rfl)
theorem fromB : Goes (entry B) 27959 (start w₀ s₀) := by
  have t : Goes (entry B) 815 (E0 (digits (ones 6) ++ (ones 2 ++ base w₀)) (rc 0)) := by rfl
  have a := t.thenRun (fullDrain (ones 2 ++ base w₀) 6)
  unfold start S s₀
  rw [ones_split (3*6) 2]
  exact a

/-- The only local identity in the counter phases with a different cost. -/
theorem shortEnd (r : Tape) :
    Goes (E0 (ones 2) r) 10 (C1 (ones 2) (i :: i :: r)) := by rfl

theorem prep (w : Tape) (h b : Nat) :
    Goes (P w h b) (3*h+17) (E0 (short w) (ready h b)) := by
  have k := (leftSweep (stem w) (rc b) h).thenRun (cut (short w) _)
  unfold ready
  rw [ones_split]
  exact k

theorem restored (w : Tape) (h b : Nat) :
    Goes (C1 (short w) (ready h b)) (42+h+3*b+gain b)
      (P w (h+3*b+5) (G b)) := by
  have t := scanSweep (i :: stem w) (more b) (h+3)
  have k := (openRight (short w) _).thenRun t
  have k := k.thenRun (closeRight _ (ones (3*(b+1))))
  have k := k.thenRun (tailDrain _ b)
  unfold P
  rw [show h+3*b+5 = 3*b+(1+((h+3)+1)) by omega,
      ones_split, ones_split 1, ones_split (h+3)]
  exact k.time (by omega)

theorem one (w : Tape) (h b : Nat) (pos : 0 < val w) :
    Goes (P w h b) (incTime w h b) (P (Champion.dec w) (h+3*b+5) (G b)) := by
  have k := (prep w h b).thenRun (decrement w (ones 2) _ pos)
  exact (k.thenRun (restored _ h b)).time (by unfold incTime; omega)

theorem whole (n h b : Nat) (w : Tape) (v : val w = n) :
    Goes (P w h b) ((crunch n h b).t - 12*pop w)
      (P (zeros w.length) (crunch n h b).h (crunch n h b).b) := by
  induction n generalizing h b w with
  | zero =>
    unfold P stem short
    rw [zero_info w v,zero_info _ (val_zero _),len_zero,crunch]
    simp only [Nat.zero_sub]
    rfl
  | succ n ih =>
    have pos : val w > 0 := by omega
    obtain ⟨e,l,p⟩ := dec_info w pos
    have k := (one w h b pos).thenRun (ih (h+3*b+5) (G b) (Champion.dec w) (by omega))
    rw [l] at k
    simp only [crunch]
    apply k.time
    unfold incTime
    have := pop_le (Champion.dec w)
    have := crunch_t n (h+3*b+5) (G b)
    omega

theorem prezero (w : Tape) (h b : Nat) (z : val w = 0) :
    Goes (P w h b) (3*h+12*w.length+39)
      (C1 (u ++ short (ones (w.length+1))) (ones (h+4) ++ more b)) := by
  have k := prep w h b
  rw [short,zero_info w z] at k
  have k := k.thenRun (leftSweep (ones 2) _ (3*w.length))
  have k := k.thenRun (shortEnd _)
  have r : i :: i :: (ones (3*w.length) ++ ready h b) =
      ones (3*(w.length+2)) ++ (o :: (ones (h+3) ++ more b)) := by
    rw [show 3*(w.length+2) = 2+(3*w.length+4) by omega,
        ones_split 2,ones_split (3*w.length) 4]
    rfl
  rw [r] at k
  have k := k.thenRun (triples (ones 2) _ (w.length+2))
  rw [ones_succ (w.length+1),digits,List.append_assoc] at k
  have k := k.thenRun (shortZero _ _)
  rw [ones_succ (h+3), List.cons_append]
  exact k.time (by omega)

theorem zero (w : Tape) (a m b : Nat) (z : val w = 0) :
    Goes (P w (3*a+m) b) (12*w.length+12*a+3*m+39)
      (C1 (short (resetWord w.length a)) (ones (m+4) ++ more b)) := by
  have k := prezero w (3*a+m) b z
  rw [Nat.add_assoc (3*a) m 4,ones_split] at k
  have k := k.thenRun (triples _ _ a)
  rw [short,resetWord,digits_append,digits,List.append_assoc,List.append_assoc]
  exact k.time (by omega)

def bridge2 (w : Tape) (s : Nat) :=
  12*w.length+12*a w s+3*(phase w s).b+83+gain (phase w s).b

theorem first (w : Tape) (s : Nat) (r : val w % 3 = 1) :
    Goes (beginAt w s) (period w s + bridge2 w s)
      (beginAt (next w s) (phase w s).b) := by
  have k : Goes (beginAt w s) (period w s)
      (P (zeros w.length) (phase w s).h (phase w s).b) := whole _ _ _ w rfl
  rw [phase_mod1 w s r] at k
  have p := zero (zeros w.length) (a w s) 1 (phase w s).b (val_zero _)
  rw [len_zero] at p
  let y := next w s
  have h : Goes (C1 (short y) (ones 5 ++ more (phase w s).b)) 9
      (C1 (ones 2 ++ stem y) (ones (3*((phase w s).b+1)))) := by rfl
  have v := (p.thenRun h).thenRun (tailDrain _ _)
  unfold beginAt P
  rw [ones_split (3*(phase w s).b) 2]
  exact k.thenRun (v.time (by unfold bridge2; omega))

def last (w : Tape) (s : Nat) : Conf :=
  ⟨[i,i,i,o,i,o,o,i] ++ short (next w s),Dir.R,Z,ones (3*(phase w s).b+2)⟩

theorem second (w : Tape) (s : Nat) (r : val w % 3 = 2) :
    Goes (beginAt w s) (period w s + (12*w.length+12*a w s+46)) (last w s) := by
  have k : Goes (beginAt w s) (period w s)
      (P (zeros w.length) (phase w s).h (phase w s).b) := whole _ _ _ w rfl
  rw [phase_mod2 w s r] at k
  have p := zero (zeros w.length) (a w s) 0 (phase w s).b (val_zero _)
  rw [len_zero] at p
  have h : Goes (C1 (short (next w s)) (ones 4 ++ more (phase w s).b)) 7 (last w s) := by
    rw [more,show 3*((phase w s).b+1) = 3*(phase w s).b+2+1 by omega,ones_succ]
    rfl
  exact k.thenRun ((p.thenRun h).time (by omega))

theorem lastScore (w : Tape) (s : Nat) :
    score (last w s) + 3 = w.length + a w s + 3*(phase w s).b + 16 := by
  have d0 := pop_digits (next w s)
  obtain ⟨_,len,p⟩ := resetWord_info w.length (a w s)
  unfold next at *
  simp only [score,last,short,next,pop_append,pop_ones,pop]
  omega

end Family

namespace Family
open Champion
open Champion.State
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

local notation "w₁" => (next w₀ s₀)
local notation "s₁" => (Phase.b (phase w₀ s₀))
local notation "w₂" => (next w₁ s₁)
local notation "s₂" => (Phase.b (phase w₁ s₁))

theorem bridgeDiff (w : Tape) (s : Nat) : bridge2 w s + 14 = bridge w s := by
  unfold bridge2 bridge resetTime
  omega

theorem diff (n k : Nat) (x : Tape) (b : Nat) (y : Tape) (c : Nat) (z : Tape) (d : Nat) :
    (n + (period x b + bridge2 x b) + (period y c + bridge2 y c) +
    (period z d + (12*z.length+12*a z d+46))) + (k+42) = (n+k + (period x b + bridge x b) + (period y c + bridge y c) +
    (period z d + haltTime z.length (a z d))) := by
  have := bridgeDiff x b
  have := bridgeDiff y c
  unfold haltTime
  omega

/-- Matching prefixes imply an exact time offset, even when the length of
the common suffix is too large to evaluate. -/
theorem coalesce {x y z f : Conf} {n k t : Nat}
    (p : Goes x (n+k) z) (q : Goes y n z) (r : Goes x t f) (h : f.state = State.Z) :
    ∃ u, Goes y u f ∧ u+k = t := by
  have hs : n+k ≤ t := Nat.le_of_not_lt (fun lt => p.exact t lt f r h)
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hs
  have b : Goes z m f := by
    unfold Goes at r p
    rw [e,run_add,p] at r
    exact r
  exact ⟨_,q.thenRun b,by omega⟩

def reached (q : State) (minus fewer : Nat) :=
  ∃ t c, Goes (entry q) t c ∧ c.state = State.Z ∧ t + minus = runtime6 ∧
    score c + fewer = ones6 ∧
    ∀ j : Nat, j < t → ∀ v, run j (entry q) = some v → v.state ≠ State.Z

theorem lastZ (w : Tape) (s : Nat) : (last w s).state = State.Z := rfl

theorem shortRun (q : State) (n k : Nat) (nk : n + k = 27965)
    (p : Goes (entry q) n (beginAt w₀ s₀)) : reached q (k+42) 3 := by
  have t := ((p.thenRun (first w₀ s₀ r₀)).thenRun (first w₁ s₁ r₁.1)).thenRun (second w₂ s₂ r₂)
  have dt := diff n k w₀ s₀ w₁ s₁ w₂ s₂
  rw [nk] at dt
  exact ⟨_,_,t,lastZ w₂ s₂,dt,lastScore w₂ s₂,t.exact⟩

theorem bExact : reached B 6 0 := by
  have firstRun : Goes blank (27959+6) (start w₀ s₀) := init
  obtain ⟨u,r,e⟩ := coalesce firstRun fromB fullRun exactResult.2.1
  exact ⟨u,finalTape,r,exactResult.2.1,e,(Nat.add_zero _).trans exactResult.2.2.1,r.exact⟩

theorem familyOffsets :
    reached B 6 0 ∧ reached D 112 3 ∧ reached E 111 3 ∧ reached F 112 3 :=
  ⟨bExact,shortRun D 27895 70 rfl fromD,shortRun E 27896 69 rfl fromE,
    shortRun F 27895 70 rfl fromF⟩

#print axioms familyOffsets
end Family
