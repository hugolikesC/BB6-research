import ChampionBits

/-!
The two-stack tape with an integer head. A move left has displacement
-1 and a move right has displacement +1. A scanned cell is a cell on
which the machine took a transition. We separately count the cells
read for the first time beyond the left end of the stored interval.
-/
namespace Champion.Survey
set_option autoImplicit false
set_option maxRecDepth 8192

def delta : Dir → Int
  | .L => -1
  | .R => 1

def motion : Nat → Conf → Int
  | 0, _ => 0
  | t+1, c => match step c with
    | none => 0
    | some d => delta d.dir + motion t d

def scanned : Nat → Conf → Int → Int → Prop
  | 0, _, _, _ => False
  | t+1, c, p, i => match step c with
    | none => False
    | some d => i = p ∨ scanned t d (p+delta d.dir) i

def extendsLeft (c : Conf) : Nat :=
  match c.dir, c.left with
  | .L, [] => 1
  | _, _ => 0

def leftCount : Nat → Conf → Nat
  | 0, _ => 0
  | t+1, c => match step c with
    | none => 0
    | some d => extendsLeft c + leftCount t d

def coord (c : Conf) (k : Nat) : Int :=
  (c.left.length : Int) - k - (match c.dir with | .L => 1 | .R => 0)

def stored (c : Conf) (k : Nat) (i : Int) : Prop :=
  -(k : Int) ≤ i ∧ i < (c.left.length : Int) + c.right.length - k

def pad (c : Conf) (k : Nat) : Conf :=
  { c with left := c.left ++ zeros k }

private theorem oneMove (c d : Conf) (h : step c = some d) (k : Nat) (i : Int) :
    coord c k + delta d.dir = coord d (k + extendsLeft c) ∧
    ((stored c k i ∨ i = coord c k) ↔ stored d (k + extendsLeft c) i) := by
  rcases c with ⟨l,o,q,r⟩
  cases o
  · cases l <;> simp only [step] at h <;> split at h <;> cases h <;>
      simp [coord,delta,stored,extendsLeft] <;> omega
  · cases r <;> simp only [step] at h <;> split at h <;> cases h <;>
      simp [coord,delta,stored,extendsLeft] <;> omega

theorem track {t : Nat} {c d : Conf} (h : Goes c t d) (k : Nat) (i : Int) :
    coord c k + motion t c = coord d (k + leftCount t c) ∧
    ((stored c k i ∨ scanned t c (coord c k) i) ↔ stored d (k + leftCount t c) i) := by
  induction t generalizing c k with
  | zero =>
    simp [Goes,run] at h
    subst d
    simp [motion,leftCount,scanned]
  | succ t ih =>
    cases hs : step c with
    | none => simp [Goes,run,hs] at h
    | some e =>
      have ht : Goes e t d := by simpa [Goes,run,hs] using h
      obtain ⟨pos,interval⟩ := oneMove c e hs k i
      obtain ⟨p,s⟩ := ih ht (k+extendsLeft c)
      simp only [motion,scanned,leftCount,hs]
      rw [← Nat.add_assoc, ← Int.add_assoc,pos,← or_assoc, interval]
      exact ⟨p,s⟩

private theorem padStep {c d : Conf} (h : step c = some d) (k : Nat) :
    step (pad c k) = some (pad d (k-extendsLeft c)) := by
  rcases c with ⟨l,o,q,r⟩
  cases o
  · cases l with
    | nil =>
      cases k <;> cases q <;> simp [step,head,table] at h <;>
        subst d <;> rfl
    | cons a l =>
      simp only [step] at h
      split at h <;> cases h <;> simp_all [pad,step,extendsLeft,head]
  · simp only [step] at h
    split at h <;> cases h <;> simp_all [pad,step,extendsLeft]

theorem pads {t : Nat} {c d : Conf} (h : Goes c t d) (k : Nat) :
    Goes (pad c k) t (pad d (k-leftCount t c)) := by
  induction t generalizing c k with
  | zero =>
    simp [Goes,run] at h
    subst d
    rfl
  | succ t ih =>
    cases hs : step c with
    | none => simp [Goes,run,hs] at h
    | some e =>
      have ht : Goes e t d := by simpa [Goes,run,hs] using h
      have p := ih ht (k-extendsLeft c)
      unfold Goes
      rw [run,padStep hs,leftCount,hs]
      simpa [Goes,Nat.sub_sub] using p

#print axioms track
#print axioms pads
end Champion.Survey

/-!
The whole run with explicit blank padding on the left. The counter
updates are independent of that padding. Exactly two cells are used
at each left-end turn. One explicit cell remains after the final turn.
-/
namespace Champion.Survey
set_option autoImplicit false
set_option maxRecDepth 8192
local notation "o" => false
local notation "i" => true

private def headerP (j : Nat) := header ++ zeros j
private def outerP (j : Nat) (w : Tape) := digits w ++ headerP j
private def baseP (j : Nat) (w : Tape) := mark ++ outerP j w
private def S' (j : Nat) (w : Tape) (h b : Nat) := E0 (ones h ++ baseP j w) (rc b)
private def entry (j : Nat) (w : Tape) (s : Nat) := S' j w (3*s+2) (G s)

private theorem readyP (j : Nat) (w : Tape) (h b : Nat) :
    Goes (S' j w h b) (3*h+17) (E0 (outerP j w) (ready h b)) := by
  have k := (leftSweep (baseP j w) (rc b) h).thenRun (cut (outerP j w) _)
  unfold ready
  rw [ones_split]
  exact k

private theorem incP (j : Nat) (w : Tape) (h b : Nat) (pos : 0 < val w) :
    Goes (S' j w h b) (incTime w h b) (S' j (dec w) (h+3*b+5) (G b)) := by
  have k := (readyP j w h b).thenRun (decrement w (headerP j) _ pos)
  have t := scanSweep (i :: baseP j (dec w)) (more b) (h+3)
  have k := k.thenRun ((openRight (outerP j (dec w)) _).thenRun t)
  have k := k.thenRun (closeRight _ (ones (3*(b+1))))
  have k := k.thenRun (tailDrain _ b)
  unfold S'
  rw [show h+3*b+5 = 3*b+(1+((h+3)+1)) by omega,
      ones_split, ones_split 1, ones_split (h+3)]
  exact k.time (by unfold incTime; omega)

private theorem leftP (j : Nat) (r : Tape) :
    Goes (E0 (headerP (j+2)) r) 24 (C1 (headerP j) (i :: i :: r)) := by rfl

private theorem zeroP (j : Nat) (w : Tape) (a m b : Nat) (z : val w = 0) :
    Goes (S' (j+2) w (3*a+m) b) (12*w.length+12*a+3*m+53)
      (C1 (outerP j (resetWord w.length a)) (ones (m+4) ++ more b)) := by
  have k := readyP (j+2) w (3*a+m) b
  rw [outerP, zero_info w z] at k
  have k := k.thenRun (leftSweep (headerP (j+2)) _ (3*w.length))
  have k := k.thenRun (leftP j _)
  have r : i :: i :: (ones (3*w.length) ++ ready (3*a+m) b) =
      ones (3*(w.length+2)) ++ (o :: (ones (3*a+m+3) ++ more b)) := by
    rw [show 3*(w.length+2) = 2+(3*w.length+4) by omega,
        ones_split 2, ones_split (3*w.length) 4]
    rfl
  rw [r] at k
  have k := k.thenRun (triples (headerP j) _ (w.length+2))
  rw [ones_succ (w.length+1), digits, List.append_assoc] at k
  have k := k.thenRun (shortZero _ _)
  have r : i :: (ones (3*a+m+3) ++ more b) = ones (3*a) ++ (ones (m+4) ++ more b) := by
    rw [← List.cons_append,← ones_succ, show 3*a+m+3+1=3*a+(m+4) by omega, ones_split]
  rw [r] at k
  have k := k.thenRun (triples _ _ a)
  rw [outerP, resetWord, digits_append, digits, List.append_assoc, List.append_assoc]
  exact k.time (by omega)

private theorem turnP (j : Nat) (w : Tape) (r : Tape) :
    Goes (C1 (outerP j w) (ones 5 ++ o :: o :: r)) 9
      (C1 (ones 2 ++ baseP j w) r) := by rfl

private theorem resetP (j : Nat) (w : Tape) (a b : Nat) (z : val w = 0) :
    Goes (S' (j+2) w (3*a+1) b) (resetTime w.length a b)
      (S' j (resetWord w.length a) (3*b+2) (G b)) := by
  have k := (zeroP j w a 1 b z).thenRun (turnP _ _ (ones (3*(b+1))))
  have k := k.thenRun (tailDrain _ b)
  unfold S'
  rw [ones_split (3*b) 2]
  exact k.time (by unfold resetTime; omega)

private theorem finishP (j L a b : Nat) :
    Goes (C1 (outerP j (resetWord L a)) (ones 4 ++ more b)) 7
      (pad (terminal L a b) j) := by
  rw [more, show 3*(b+1) = 3*b+2+1 by omega, ones_succ]
  simp only [pad, terminal, outer, List.append_assoc]
  rfl

private theorem drainP (j n h b : Nat) (w : Tape) (wn : val w = n) :
    Goes (S' j w h b) ((crunch n h b).t - 12*pop w)
      (S' j (zeros w.length) (crunch n h b).h (crunch n h b).b) := by
  induction n generalizing h b w with
  | zero =>
    have z : S' j w h b = S' j (zeros w.length) h b := by
      unfold S' baseP outerP
      rw [zero_info w wn, zero_info _ (val_zero _), len_zero]
    rw [z, crunch]
    simp only [Nat.zero_sub]
    rfl
  | succ n ih =>
    have pos : val w > 0 := by omega
    obtain ⟨e, l, p⟩ := dec_info w pos
    have k := (incP j w h b pos).thenRun (ih (h+3*b+5) (G b) (dec w) (by omega))
    rw [l] at k
    simp only [crunch]
    apply k.time
    unfold incTime
    have := pop_le (dec w)
    have := crunch_t n (h+3*b+5) (G b)
    omega

private theorem firstP (j : Nat) (w : Tape) (s : Nat) (r : val w % 3 = 1) :
    Goes (entry (j+2) w s) (period w s + bridge w s)
      (entry j (next w s) (phase w s).b) := by
  have k : Goes (entry (j+2) w s) (period w s)
      (S' (j+2) (zeros w.length) (phase w s).h (phase w s).b) :=
    drainP _ _ _ _ w rfl
  rw [phase_mod1 w s r] at k
  have t := resetP j (zeros w.length) (a w s) (phase w s).b (val_zero _)
  rw [len_zero] at t
  exact k.thenRun t

private theorem secondP (j : Nat) (w : Tape) (s : Nat) (r : val w % 3 = 2) :
    Goes (entry (j+2) w s) (period w s + haltTime w.length (a w s))
      (pad (terminal w.length (a w s) (phase w s).b) j) := by
  have k : Goes (entry (j+2) w s) (period w s)
      (S' (j+2) (zeros w.length) (phase w s).h (phase w s).b) :=
    drainP _ _ _ _ w rfl
  rw [phase_mod2 w s r] at k
  have t := (zeroP j (zeros w.length) (a w s) 0 (phase w s).b (val_zero _)).thenRun
    (finishP j _ _ _)
  rw [len_zero] at t
  exact k.thenRun (t.time (by unfold haltTime; omega))

set_option maxHeartbeats 3000000 in
private theorem startP :
    Goes (pad blank 17) 821
      (E0 (digits (ones 6) ++ (ones 2 ++ baseP 7 w₀)) (rc 0)) := by rfl

private theorem initP : Goes (pad blank 17) 27965 (entry 7 w₀ s₀) := by
  have k := startP.thenRun (fullDrain (ones 2 ++ baseP 7 w₀) 6)
  unfold entry S' s₀
  rw [ones_split (3*6) 2]
  exact k

local notation "w₁" => (next w₀ s₀)
local notation "s₁" => (Phase.b (phase w₀ s₀))
local notation "w₂" => (next w₁ s₁)
local notation "s₂" => (Phase.b (phase w₁ s₁))

theorem padded : Goes (pad blank 17) runtime6 (pad finalTape 1) :=
  ((initP.thenRun (firstP 5 w₀ s₀ r₀)).thenRun (firstP 3 w₁ s₁ r₁.1)).thenRun
    (secondP 1 w₂ s₂ r₂)

#print axioms padded
end Champion.Survey

/-!
Absolute head position and the complete interval of scanned cells.
There is no simulation with a finite tape bound. Padded blanks are
only used to recover the exact number of left extensions.
-/
namespace Champion.Survey
set_option autoImplicit false
set_option maxRecDepth 8192

def leftMoves : Nat → Conf → Nat
  | 0, _ => 0
  | t+1, c => match step c with
    | none => 0
    | some d =>
      (match d.dir with | .L => 1 | .R => 0) + leftMoves t d

theorem directions {t : Nat} {c d : Conf} (h : Goes c t d) :
    motion t c + 2*(leftMoves t c : Int) = t := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    cases hs : step c with
    | none => simp [Goes,run,hs] at h
    | some e =>
      have ht : Goes e t d := by simpa [Goes,run,hs] using h
      have h0 := ih ht
      cases he : e.dir <;> simp only [motion,leftMoves,hs,he,delta] <;> omega

theorem recover {c d : Conf} {t k j : Nat} (h : Goes c t d)
    (hp : Goes (pad c k) t (pad d (j+1))) :
    leftCount t c + j + 1 = k := by
  have h0 := pads h k
  unfold Goes at h0 hp
  have eq : pad d (k-leftCount t c) = pad d (j+1) :=
    Option.some.inj (h0.symm.trans hp)
  have sizes := congrArg (fun u : Conf => u.left.length) eq
  simp only [pad,List.length_append,len_zero] at sizes
  omega

theorem digitsLength (w : Tape) : (digits w).length = 3*w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp only [digits,List.length_append,d,u,List.length_cons,List.length_nil,ih] <;>
      omega

def footprint (c : Conf) : Nat := c.left.length + c.right.length

private theorem finalSizes (L a b : Nat) :
    (terminal L a b).left.length = 3*(L+a)+20 ∧
    (terminal L a b).right.length = 3*b+2 := by
  obtain ⟨_,len,_⟩ := resetWord_info L a
  constructor
  · unfold terminal
    dsimp only
    rw [List.length_append,outer,List.length_append,digitsLength,len]
    change 8+(3*(L+a+2)+6)=_
    omega
  · exact List.length_replicate ..

theorem survey {t L a b : Nat} (h : Goes blank t (terminal L a b))
    (hp : Goes (pad blank 17) t (pad (terminal L a b) 1)) :
    leftCount t blank = 16 ∧
    motion t blank = 3*((L+a : Nat) : Int)+4 ∧
    2*leftMoves t blank + (3*(L+a)+4) = t ∧
    footprint (terminal L a b) = score (terminal L a b) + 2*(L+a)+6 ∧
    ∀ i : Int, scanned t blank 0 i ↔
      -16 ≤ i ∧ i ≤ 3*((L+a : Nat) : Int)+3*(b : Int)+5 := by
  have used : leftCount t blank = 16 := by
    have := recover (j:=0) h hp
    omega
  obtain ⟨hl,hr⟩ := finalSizes L a b
  have hz : (terminal L a b).dir = .R := rfl
  have origin : coord blank 0 = 0 := rfl
  have pos := (track h 0 0).1
  rw [origin,used] at pos
  simp only [coord,hl,hz] at pos
  have u : motion t blank = 3*((L+a : Nat) : Int)+4 := by omega
  refine ⟨used,u,?_,?_,?_⟩
  · have := directions h
    omega
  · rw [footprint,hl,hr,score_terminal]
    omega
  · intro i
    have hist := (track h 0 i).2
    have initial : ¬ stored blank 0 i := by simp [stored,blank]
    rw [origin,used,or_iff_right initial] at hist
    rw [hist,stored,hl,hr]
    omega

local notation "w₁" => (next w₀ s₀)
local notation "s₁" => (Phase.b (phase w₀ s₀))
local notation "w₂" => (next w₁ s₁)
local notation "s₂" => (Phase.b (phase w₁ s₁))
local notation "finalCounter" => (List.length w₂ + a w₂ s₂)
local notation "finalBlock" => (Phase.b (phase w₂ s₂))

/-- A complete description of the run geometry, parameterised to keep
    enormous counter terms opaque at the final application. -/
def Geometry (t : Nat) (z : Conf) (x b : Nat) : Prop :=
    leftCount t blank = 16 ∧
    motion t blank = 3*(x : Int)+4 ∧
    2*leftMoves t blank + (3*x+4) = t ∧
    footprint z = score z + 2*x+6 ∧
    ∀ i : Int, scanned t blank 0 i ↔
      -16 ≤ i ∧ i ≤ 3*(x : Int)+3*(b : Int)+5

private theorem geometryOf (t L a b : Nat) (z : Conf) (hz : z = terminal L a b)
    (h : Goes blank t z) (hp : Goes (pad blank 17) t (pad z 1)) :
    Geometry t z (L+a) b := by
  subst z
  exact survey h hp

theorem absolutePosition :
    Geometry runtime6 finalTape finalCounter finalBlock :=
  geometryOf runtime6 (List.length w₂) (a w₂ s₂) finalBlock finalTape
    (Eq.refl _) fullRun padded

#print axioms absolutePosition
end Champion.Survey

namespace Champion.Survey
set_option autoImplicit false
set_option maxRecDepth 8192
local notation "w₁" => (next w₀ s₀)
local notation "s₁" => (Phase.b (phase w₀ s₀))
local notation "w₂" => (next w₁ s₁)
local notation "s₂" => (Phase.b (phase w₁ s₁))
local notation "finalCounter" => (List.length w₂ + a w₂ s₂)
local notation "finalBlock" => (Phase.b (phase w₂ s₂))

theorem lastBlock : finalBlock = W J6 :=
  (sumFormula w₀ w₁ w₂ s₀ s₁ s₂
    rfl rfl rfl r₁.1 r₂ rfl rfl (next_length _ _) (next_length _ _)).1

private theorem lastSmall (m j b : Nat) (hm : m=2^Qbit)
    (hj : 3 ≤ j) (hb : b = W j) : Cong m (b+1) 0 :=
  hb.symm ▸ W_low Qbit m j rfl hm hj

private theorem enough (n l : Nat) : 3 ≤ 8+1+n+1+l := by omega

private theorem shape (q m N X b : Nat) (hs : N = X + 3*b + 16)
    (sn : Cong m (3*N) (3*q+281)) (bm : Cong m (b+1) 0) :
    Cong m (3*X+4) (3*q+246) ∧ Cong m (N+2*X+6) (3*q+261) := by
  constructor
  · have k := (Cong.same m (3*X+4+35)).plus (bm.scale 9).flip
    rw [Nat.mul_zero,Nat.add_zero,show 3*X+4+35+9*(b+1)=3*N by omega] at k
    exact Cong.cancel (x:=3*X+4) (y:=3*q+246) (z:=35)
      ((k.chain sn).chain (Cong.ofEq m (show 3*q+281=3*q+246+35 by omega)))
  · have k := (Cong.same m (N+2*X+6+20)).plus (bm.scale 6).flip
    rw [Nat.mul_zero,Nat.add_zero,show N+2*X+6+20+6*(b+1)=3*N by omega] at k
    exact Cong.cancel (x:=N+2*X+6) (y:=3*q+261) (z:=20)
      ((k.chain sn).chain (Cong.ofEq m (show 3*q+281=3*q+261+20 by omega)))

private theorem shapeAt (m N X b width : Nat) (hm : 2^129 ≤ m)
    (hs : N = X+3*b+16) (hw : width=N+2*X+6)
    (sn : Cong m (3*N) (3*Qbit+281)) (bm : Cong m (b+1) 0) :
    (3*X+4)%m = 27670116110564327667 ∧ width%m = 27670116110564327682 := by
  obtain ⟨p,f⟩ := shape Qbit m N X b hs sn bm
  have a : 3*Qbit+246<2^129 := by decide
  have c : 3*Qbit+261<2^129 := by decide
  unfold Cong at p f
  rw [hw,p,f,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a hm),Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le c hm)]
  exact ⟨rfl,rfl⟩

private theorem smallShape (m t N X b : Nat) (z : Conf)
    (hm : 2^129 ≤ m) (hs : N = X+3*b+16)
    (g : Geometry t z X b) (hz : score z = N)
    (sn : Cong m (3*N) (3*Qbit+281)) (bm : Cong m (b+1) 0) :
    (3*X+4)%m = 27670116110564327667 ∧ footprint z % m = 27670116110564327682 :=
  shapeAt m N X b (footprint z) hm hs
    (g.2.2.2.1.trans (congrArg (fun u => u+2*X+6) hz)) sn bm

theorem positionResidues :
    (3*finalCounter+4)%Mbit = 27670116110564327667 ∧
    footprint finalTape % Mbit = 27670116110564327682 :=
  smallShape Mbit runtime6 ones6 finalCounter finalBlock finalTape
    (Nat.pow_le_pow_right (n := 2) (by decide) (show 129 ≤ Qbit by decide))
    (Eq.refl _) absolutePosition exactResult.2.2.1
    bitCongruences.2 (lastSmall Mbit J6 finalBlock (Eq.refl _)
      (enough (val w₁) (val w₂)) lastBlock)

#print axioms positionResidues
end Champion.Survey
