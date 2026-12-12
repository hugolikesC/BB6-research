import Std

/-!
The exact time of the six-state table
  1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE.
Run semantics and local rewrites. No external library beyond Lean's Std.
The tape is represented by two stacks. Their tops are the cells on either
side of an oriented gap. An empty stack supplies infinitely many zeros.
-/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Tape := List Bool
local notation "o" => false
local notation "i" => true

inductive State where
  | A | B | C | D | E | F | Z
  deriving Repr, DecidableEq
open State

inductive Dir where
  | L | R
  deriving Repr, DecidableEq
open Dir

/-- The Boolean is the symbol written. -/
def table : State → Bool → Option (Bool × Dir × State)
  | A, o => some (i, R, B)
  | A, i => some (i, R, A)
  | B, o => some (i, R, C)
  | B, i => some (i, R, Z)
  | C, o => some (i, L, D)
  | C, i => some (o, R, F)
  | D, o => some (i, R, A)
  | D, i => some (o, L, E)
  | E, o => some (o, L, D)
  | E, i => some (i, R, C)
  | F, o => some (i, R, A)
  | F, i => some (o, R, E)
  | Z, _ => none

structure Conf where
  left : Tape
  dir : Dir
  state : State
  right : Tape
  deriving Repr, DecidableEq

def blank : Conf := ⟨[], R, A, []⟩
def head (t : Tape) : Bool := t.headD o

/-- Read the side indicated by dir. After writing, push the written symbol
onto the side opposite the move. The head is now on the side of the move. -/
def step (c : Conf) : Option Conf :=
  let (x, l, r) := match c.dir with
    | L => (head c.left, c.left.tail, c.right)
    | R => (head c.right, c.left, c.right.tail)
  match table c.state x with
  | none => none
  | some (w, L, q) => some ⟨l, L, q, w :: r⟩
  | some (w, R, q) => some ⟨w :: l, R, q, r⟩

/-- A move into Z counts. Any attempted move from Z fails. -/
def run : Nat → Conf → Option Conf
  | 0, c => some c
  | n+1, c => (step c).bind (run n)

def Goes (c : Conf) (n : Nat) (d : Conf) : Prop := run n c = some d

theorem run_add (n m : Nat) (c : Conf) : run (n+m) c = (run n c).bind (run m) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    cases step c with
    | none => rfl
    | some x => exact ih x

theorem Goes.thenRun {c d e : Conf} {n m : Nat}
    (h : Goes c n d) (k : Goes d m e) : Goes c (n+m) e := by
  unfold Goes at *
  rw [run_add, h]
  exact k

theorem Goes.time {c d : Conf} {n m : Nat} (h : Goes c n d)
    (k : n = m) : Goes c m d := k ▸ h

theorem Goes.exact {c d : Conf} {n : Nat} (h : Goes c n d) :
    ∀ m : Nat, m < n → ∀ e : Conf, Goes c m e → e.state ≠ Z := by
  intro m lt e he ez
  have hs : step e = none := by cases e with | mk l dir q r => cases dir <;> simp_all [step, table]
  unfold Goes at h he
  have hn : n = m + (n - m - 1 + 1) := by omega
  rw [hn, run_add, he] at h
  change run (n - m - 1 + 1) e = some d at h
  rw [run, hs] at h
  contradiction

def ones (n : Nat) : Tape := List.replicate n i
def d : Tape := [o,o,i]  -- reversed 100
def u : Tape := [i,i,i]
def header : Tape := [i,i,o,i,i,i]  -- reversed 111011
def mark : Tape := [o,i,o,o,i]  -- reversed 10010

def E0 (l r : Tape) : Conf := ⟨l, L, E, o :: r⟩
def C1 (l r : Tape) : Conf := ⟨i :: l, R, C, r⟩
def scan (l r : Tape) : Conf := ⟨l, R, A, r⟩
def tailR (b : Nat) : Tape := i :: i :: i :: o :: o :: ones (3*b)
def rc (b : Nat) : Tape := tailR (b+1)

theorem ones_add (a b : Nat) : ones (a+b) = ones a ++ ones b := by
  induction a with
  | zero => simp [ones]
  | succ a ih =>
    unfold ones at ih ⊢
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

theorem ones_succ (a : Nat) : ones (a+1) = i :: ones a := List.replicate_succ

theorem ones_split (a b : Nat) (l : Tape) :
    ones (a+b) ++ l = ones a ++ (ones b ++ l) := by rw [ones_add, List.append_assoc]

theorem leftSweep (l r : Tape) (n : Nat) :
    Goes (E0 (ones n ++ l) r) (3*n) (E0 l (ones n ++ r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have h : Goes (E0 (i :: (ones n ++ l)) r) 3 (E0 (ones n ++ l) (i :: r)) := by rfl
    have k := h.thenRun (ih (i :: r))
    rw [show i :: r = ones 1 ++ r from rfl, ←ones_split] at k
    rw [ones_succ, List.cons_append] at k ⊢
    exact k.time (by omega)

theorem scanSweep (l r : Tape) (n : Nat) :
    Goes (scan l (ones n ++ r)) n (scan (ones n ++ l) r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have h : Goes (scan l (i :: (ones n ++ r))) 1 (scan (i :: l) (ones n ++ r)) := by rfl
    have k := h.thenRun (ih (i :: l))
    rw [show i :: l = ones 1 ++ l from rfl, ←ones_split] at k
    rw [ones_succ, List.cons_append] at k ⊢
    exact k.time (by omega)

theorem flipOne (l r : Tape) : Goes (E0 (d ++ l) r) 4 (C1 (u ++ l) r) := by rfl

theorem backOne (l r : Tape) : Goes (C1 l (u ++ r)) 3 (C1 (d ++ l) r) := by rfl

theorem cut (l r : Tape) :
    Goes (E0 (mark ++ l) r) 17 (E0 l (i :: i :: i :: i :: o :: r)) := by rfl

theorem leftEnd (r : Tape) :
    Goes (E0 header r) 24 (C1 header (i :: i :: r)) := by rfl

theorem shortZero (l r : Tape) :
    Goes (C1 (d ++ l) (o :: r)) 6 (C1 (u ++ l) (i :: r)) := by rfl

theorem openRight (l r : Tape) :
    Goes (C1 l (i :: i :: i :: i :: o :: r)) 5 (scan (i :: mark ++ l) r) := by rfl

theorem closeRight (l r : Tape) :
    Goes (scan l (o :: o :: r)) 2 (C1 (i :: l) r) := by rfl

theorem openTail (l r : Tape) :
    Goes (C1 l (i :: i :: i :: o :: o :: r)) 11
      (scan (i :: o :: i :: i :: i :: i :: l) r) := by rfl

theorem turnTail (l : Tape) :
    Goes (scan l []) 4 (E0 (i :: l) [i]) := by rfl

theorem closeTail (l r : Tape) :
    Goes (E0 (o :: i :: i :: i :: i :: l) r) 11 (E0 l (i :: i :: i :: o :: o :: r)) := by rfl

theorem rightTail (l : Tape) (b : Nat) :
    Goes (C1 l (tailR b)) (32+12*b) (E0 l (tailR (b+1))) := by
  have k := (openTail l (ones (3*b))).thenRun
    (by simpa only [List.append_nil] using
      scanSweep (i :: o :: i :: i :: i :: i :: l) [] (3*b))
  have k := k.thenRun (turnTail _)
  let t := o :: i :: i :: i :: i :: l
  have s := leftSweep t [i] (3*b+2)
  rw [show 3*b+2 = 1+(3*b+1) by omega, ones_split, ones_split] at s
  have k := k.thenRun s
  have k := k.thenRun (closeTail _ _)
  unfold tailR
  have right : ones (3*(b+1)) = ones (1+(3*b+1)) ++ [i] := by
    rw [show [i] = ones 1 from rfl, ←ones_add]
    congr 1
    omega
  rw [right]
  exact k.time (by omega)
end Champion
