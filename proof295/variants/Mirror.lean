import Raw295

/-!
Two further rows are pointed starts of the same literal table after
reflection. Their unspecified final action here is 1LZ.
-/
namespace Bell295.Variants
open State Dir
set_option autoImplicit false
abbrev Tab := State → Bool → Option (Bool × Dir × State)

def tab125 : Tab
 | A,false => some (true,R,B)
 | A,true  => some (true,L,F)
 | B,false => some (true,R,C)
 | B,true  => some (true,L,D)
 | C,false => some (true,L,B)
 | C,true  => some (true,L,E)
 | D,false => some (true,L,E)
 | D,true  => some (false,L,D)
 | E,false => some (false,L,A)
 | E,true  => some (false,R,E)
 | F,false => some (true,R,D)
 | F,true  => some (true,L,Z)
 | Z,_     => none

def tab135 : Tab
 | A,false => some (true,R,B)
 | A,true  => some (true,L,C)
 | B,false => some (true,L,A)
 | B,true  => some (true,L,D)
 | C,false => some (true,L,D)
 | C,true  => some (false,L,C)
 | D,false => some (false,L,E)
 | D,true  => some (false,R,D)
 | E,false => some (true,R,A)
 | E,true  => some (true,L,F)
 | F,false => some (true,R,C)
 | F,true  => some (true,L,Z)
 | Z,_     => none

def rho125 : State → State
 | A => C | B => D | C => E | D => A | E => B | F => F | Z => Z

def rho135 : State → State
 | A => D | B => E | C => A | D => B | E => C | F => F | Z => Z

def jump (f : Tab) (c : Conf) : Option Conf :=
  match f c.q c.here with
  | none => none
  | some (w,L,q) => some ⟨q,c.left 0,drop1 c.left,push w c.right⟩
  | some (w,R,q) => some ⟨q,c.right 0,push w c.left,drop1 c.right⟩

def flip (p : State → State) (c : Conf) : Conf := ⟨p c.q,c.here,c.right,c.left⟩
def startIn (q : State) : Conf := ⟨q,false,black,black⟩

structure Match (p : State → State) (f : Tab) : Prop where
  step : ∀ c, tm (flip p c) = (jump f c).map (flip p)
  halt : ∀ q, p q = Z ↔ q = Z

theorem matched125 : Match rho125 tab125 := by
  constructor
  · rintro ⟨q,b,l,r⟩; cases q <;> cases b <;> rfl
  · intro q; cases q <;> decide

theorem matched135 : Match rho135 tab135 := by
  constructor
  · rintro ⟨q,b,l,r⟩; cases q <;> cases b <;> rfl
  · intro q; cases q <;> decide

theorem Match.run {p : State → State} {f : Tab} (h : Match p f) (n : Nat) (c : Conf) :
    Bell295.run tm n (flip p c) = (Bell295.run (jump f) n c).map (flip p) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Bell295.run,Bell295.run,h.step]
    cases jump f c with
    | none => rfl
    | some d => exact ih d

def First (f : Tab) (n : Nat) : Prop :=
  (∃ d, ReachesIn (jump f) n blank d ∧ d.q = Z) ∧
  ∀ m, m<n → ∀ e, ReachesIn (jump f) m blank e → e.q ≠ Z

theorem Match.pull {p : State → State} {f : Tab} (h : Match p f) {n : Nat} {d : Conf}
    (path : ReachesIn tm n (startIn (p A)) d) (halt : d.q = Z) : First f n := by
  have path' : ReachesIn tm n (flip p blank) d := path
  constructor
  · unfold ReachesIn at path'
    rw [h.run] at path'
    cases u : Bell295.run (jump f) n blank with
    | none => rw [u] at path'; contradiction
    | some e =>
      rw [u] at path'
      have he : flip p e = d := Option.some.inj path'
      rw [←he] at halt
      exact ⟨e,u,(h.halt e.q).mp halt⟩
  · intro m lt e g eq
    have g' : ReachesIn tm m (flip p blank) (flip p e) := by
      unfold ReachesIn at g ⊢
      rw [h.run,g]
      rfl
    exact path'.exact m lt _ g' ((h.halt e.q).mpr eq)
end Bell295.Variants
