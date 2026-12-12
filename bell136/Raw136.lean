import Raw295
/-!
A new literal table and prefix calculation for snapshot line 136.
Only the elementary two-sided tape types and generic run from Raw295 are used.
L and R point outwards. See README.md for the mode conventions.
-/
namespace Bell136
open Bell295
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def tab : State → Bool → Option (Bool × Dir × State)
 | .A, false => some (true,.R,.B)
 | .A, true  => some (false,.R,.F)
 | .B, false => some (false,.L,.C)
 | .B, true  => some (true,.L,.B)
 | .C, false => some (true,.R,.D)
 | .C, true  => some (true,.L,.A)
 | .D, false => some (true,.R,.E)
 | .D, true  => some (false,.L,.C)
 | .E, false => some (false,.R,.A)
 | .E, true  => some (true,.R,.D)
 | .F, false => some (true,.R,.Z)
 | .F, true  => some (false,.R,.C)
 | .Z, _     => none

def machine (c : Conf) : Option Conf :=
  match tab c.q c.here with
  | none => none
  | some (w,.L,q) => some ⟨q,c.left 0,drop1 c.left,push w c.right⟩
  | some (w,.R,q) => some ⟨q,c.right 0,push w c.left,drop1 c.right⟩

abbrev Go := ReachesIn machine
abbrev i := push true
abbrev o := push false

def D (l r : Bits) : Conf := ⟨.D,r 0,l,drop1 r⟩
def Z (l r : Bits) : Conf := ⟨.Z,r 0,l,drop1 r⟩
def B (l r : Bits) : Conf := ⟨.B,l 0,drop1 l,r⟩
def P (l r : Bits) : Conf := ⟨.C,l 0,drop1 l,o r⟩
def U (l r : Bits) : Conf := P l (i r)

variable (l r : Bits)

theorem D1 : Go 1 (D l (i r)) (P l r) := rfl
theorem D01 : Go 2 (D l (o (i r))) (D (i (i l)) r) := rfl
theorem D0010 : Go 4 (D l (o (o (i (o r))))) (Z (i (o (o (i l)))) r) := rfl
theorem D00110 : Go 5 (D l (o (o (i (i (o r)))))) (D (i (o (o (o (i l))))) r) := rfl
theorem D00111 : Go 6 (D l (o (o (i (i (i r)))))) (B (i (i (o (o (i l))))) r) := rfl
theorem D0001 : Go 4 (D l (o (o (o (i r))))) (B (i (o (i l))) (i r)) := rfl
theorem D0000 : Go 6 (D l (o (o (o (o r))))) (B (i (i (i l))) (o r)) := rfl
theorem B1 : Go 1 (B (i l) r) (B l (i r)) := rfl
theorem B0 : Go 1 (B (o l) r) (P l r) := rfl
theorem P0 : Go 1 (P (o l) r) (D (i l) (o r)) := rfl
theorem P11 : Go 4 (P (i (i l)) r) (D (i (o (o l))) r) := rfl
theorem P10 : Go 2 (P (i (o l)) r) (B (i (i l)) (o r)) := rfl

theorem U11 : Go 10 (U (i (i l)) r) (U l (i (o r))) := rfl
theorem U0 : Go 3 (U (o l) r) (D (i (i (i l))) r) := rfl
theorem turn : Go 1 (D l (i (i r))) (U l r) := rfl
theorem marker : Go 14 (D l (o (o (i (i (o (i r))))))) (D (i (i (i (i l)))) (i (o r))) := rfl
theorem marker2 : Go 12 (D l (o (o (i (i (i r)))))) (D (i (i (i (i l)))) (i r)) := rfl
theorem last : Go 19 (D (i (i l)) (i (o (o (o (o r)))))) (D (i (i (i l))) (i (i (i (o r))))) := rfl

def ones : Nat → Bits → Bits
  | 0,x => x
  | n+1,x => i (ones n x)

def pairs : Nat → Bits → Bits
  | 0,x => x
  | n+1,x => i (o (pairs n x))

def Y (k : Nat) (x : Bits) : Bits := pairs k (i x)

theorem bsweep (k : Nat) : Go k (B (ones k l) r) (B l (ones k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ n ih =>
    have ident : ∀ s : Bits, ones n (i s) = i (ones n s) := by
      clear ih
      induction n with
      | zero => intro s; rfl
      | succ n h => intro s; exact congrArg i (h s)
    have a := (B1 (ones n l) r).trans (ih (i r))
    rw [ident, Nat.add_comm 1 n] at a
    exact a

theorem U10 (h : Nat) :
    Go (h+5) (U (i (o (ones h (o l)))) r) (U l (ones (h+1) (o (i r)))) := by
  have a := (P10 (ones h (o l)) (i r)).trans (bsweep (o l) (o (i r)) (h+2))
  have b := a.trans (B0 l (ones (h+2) (o (i r))))
  rw [show 2+(h+2)+1=h+5 by omega] at b
  exact b

theorem blankturn (h : Nat) :
    Go (h+10) (D (ones h (o l)) (o (o (o (o r))))) (U l (ones (h+2) (o r))) := by
  have a := (D0000 (ones h (o l)) r).trans (bsweep (o l) (o r) (h+3))
  have b := a.trans (B0 l (ones (h+3) (o r)))
  rw [show 6+(h+3)+1=h+10 by omega] at b
  exact b

theorem Ysucc (k : Nat) : Y (k+1) r = i (o (Y k r)) := rfl

theorem Dsweep (k : Nat) :
    Go (5+2*k) (D (i (i l)) (Y k r)) (D (ones (2*k+1) (o (o l))) r) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have f : ∀ j : Nat, Y (j+1) r = Y j (o (i r)) := by
      intro j
      induction j with
      | zero => rfl
      | succ j h => exact congrArg (fun s => i (o s)) h
    rw [f]
    have b := (ih (o (i r))).trans (D01 (ones (2*k+1) (o (o l))) r)
    rw [show 5+2*(k+1)=5+2*k+2 by omega,show 2*(k+1)+1=2*k+1+2 by omega]
    exact b

#print axioms U10
#print axioms blankturn
#print axioms Dsweep
end Bell136
