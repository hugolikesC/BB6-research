import Std

/-! Relative tapes with a literal transition function for holdout 295.
There is a separate state Z. Its incoming transition counts one step. -/
namespace Bell295
set_option autoImplicit false
set_option maxRecDepth 8192

inductive State where
  | A | B | C | D | E | F | Z
  deriving DecidableEq, Repr
open State
inductive Dir where
  | L | R
  deriving DecidableEq, Repr
open Dir

def table : State → Bool → Option (Bool × Dir × State)
 | A, false => some (true,R,B)
 | A, true  => some (false,R,A)
 | B, false => some (false,R,C)
 | B, true  => some (false,L,B)
 | C, false => some (true,L,D)
 | C, true  => some (true,R,F)
 | D, false => some (true,L,E)
 | D, true  => some (true,R,A)
 | E, false => some (true,R,D)
 | E, true  => some (true,R,B)
 | F, false => some (true,L,A)
 | F, true  => some (true,R,Z)
 | Z, _ => none

abbrev Bits := Nat → Bool
def black : Bits := fun _ => false

def push (b : Bool) (xs : Bits) : Bits
 | 0 => b
 | k+1 => xs k

def drop1 (xs : Bits) : Bits := fun n => xs (n+1)
theorem push_blank : push false black = black := by funext n; cases n <;> rfl

structure Conf where
  q : State
  here : Bool
  left : Bits
  right : Bits

def blank : Conf := ⟨A,false,black,black⟩

def tm (c : Conf) : Option Conf :=
  match table c.q c.here with
  | none => none
  | some (w,L,q) => some ⟨q,c.left 0,drop1 c.left,push w c.right⟩
  | some (w,R,q) => some ⟨q,c.right 0,push w c.left,drop1 c.right⟩

def run (f : Conf → Option Conf) : Nat → Conf → Option Conf
  | 0,c => some c
  | n+1,c => (f c).bind (run f n)

def ReachesIn (f : Conf → Option Conf) (n : Nat) (c d : Conf) :=
  run f n c = some d

@[simp] theorem ReachesIn.zero (f : Conf → Option Conf) (c : Conf) : ReachesIn f 0 c c := rfl

theorem run_add (f : Conf → Option Conf) (n m : Nat) (c : Conf) :
    run f (n+m) c = (run f n c).bind (run f m) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    cases f c with
    | none => rfl
    | some x => exact ih x

theorem ReachesIn.trans {f : Conf → Option Conf} {n m : Nat} {c d e : Conf}
    (h : ReachesIn f n c d) (k : ReachesIn f m d e) : ReachesIn f (n+m) c e := by
  unfold ReachesIn at *
  rw [run_add, h]
  exact k

theorem reachesIn_trans_eq {n m k : Nat} {c₁ c₂ c₃ : Conf}
    (h₁ : ReachesIn tm n c₁ c₂) (h₂ : ReachesIn tm m c₂ c₃)
    (hk : n + m = k) : ReachesIn tm k c₁ c₃ :=
  hk ▸ ReachesIn.trans h₁ h₂

theorem ReachesIn.exact {c d : Conf} {n : Nat} (h : ReachesIn tm n c d) :
    ∀ m : Nat, m < n → ∀ e : Conf, ReachesIn tm m c e → e.q ≠ Z := by
  intro m lt e he ez
  have hs : tm e = none := by simp [tm,ez,table]
  unfold ReachesIn at h he
  have hn : n = m + (n - m - 1 + 1) := by omega
  rw [hn, run_add, he] at h
  change run tm (n - m - 1 + 1) e = some d at h
  rw [run, hs] at h
  contradiction

/-!
Segment names follow the Google DeepMind reduction (see NOTICE).
BaseL is the actual RIGHT stack, BaseR the actual LEFT stack.
The names of modes reflect the twins in that reduction, but baseEncode
below already uses the actual six state labels of the requested table.
-/
inductive Mode where
  | sEL1 | sARA | sARB
  deriving DecidableEq, Repr

inductive SegR where
  | r2 | r3 | r1 (z : Nat)
  deriving DecidableEq, Repr

abbrev BaseL := List (Nat × Nat)
abbrev BaseR := List SegR
abbrev BaseState := Mode × BaseL × BaseR

def repCons {α : Type} (x : α) : Nat → List α → List α
  | 0, rest => rest
  | n + 1, rest => x :: repCons x n rest

def repQ : Nat → BaseL → BaseL
  | 0, rest => rest
  | n + 1, rest => (0, 0) :: (1, 0) :: repQ n rest

def repP : Nat → BaseR → BaseR
  | 0, rest => rest
  | n + 1, rest => .r2 :: .r1 0 :: repP n rest

def many (b : Bool) : Nat → Bits → Bits
  | 0, xs => xs
  | n+1, xs => push b (many b n xs)

/-- Actual right stack. Each pair (z,k) emits z zeros, k+1 ones and a zero. -/
def Lword : BaseL → Bits
  | [] => black
  | (z,k) :: l => many false z (many true (k+1) (push false (Lword l)))

/-- Actual left stack, minus its leading zero. The omitted leading zero
is restored by Rword, so no case split on unknown suffixes is necessary. -/
def Rrest : BaseR → Bits
  | [] => black
  | .r2 :: r => push true (push true (push false (Rrest r)))
  | .r3 :: r => push true (push true (push true (push false (Rrest r))))
  | .r1 z :: r => many false z (push true (push false (Rrest r)))

def Rword (r : BaseR) := push false (Rrest r)

def baseEncode : BaseState → Conf
  | (.sARB,l,r) => ⟨C,false,Rword r,push false (Lword l)⟩
  | (.sARA,l,r) => ⟨C,Lword l 0,push false (push true (Rword r)),drop1 (Lword l)⟩
  | (.sEL1,l,r) => ⟨B,Lword l 0,push true (Rword r),drop1 (Lword l)⟩

end Bell295
