/-
  Local semantics of two six-state binary Busy Beaver machines.
  No external library needed. L is the stack strictly left of the head.
  R starts with the scanned cell. Both point outwards.
  Z is absorbing and discards the final tape. Only halting times are studied.
-/
namespace Ternary
inductive Q where | A | B | C | D | E | F
open Q
inductive Act where | left (w : Bool) (q : Q) | right (w : Bool) (q : Q) | stop
open Act
abbrev Machine := Q → Bool → Act

-- 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD
def m446 : Machine
 | A, false => right true B
 | A, true  => right true C
 | B, _     => left true C
 | C, false => right true E
 | C, true  => left false D
 | D, false => left true B
 | D, true  => right true F
 | E, false => stop
 | E, true  => right true A
 | F, false => right false D
 | F, true  => right true D

-- 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE
def m468 : Machine
 | A, _     => right true B
 | B, false => left true C
 | B, true  => right false E
 | C, false => stop
 | C, true  => left true D
 | D, false => right false A
 | D, true  => left true B
 | E, false => right true A
 | E, true  => left true F
 | F, false => left false E
 | F, true  => left true E

abbrev Tape := Nat → Bool
def nilT : Tape := fun _ => false
def put (b : Bool) (x : Tape) : Tape
  | 0 => b
  | n+1 => x n
abbrev t0 := put false
abbrev t1 := put true
def tailT (x : Tape) : Tape := fun n => x (n+1)
def ones : Nat → Tape → Tape
  | 0, x => x
  | n+1, x => t1 (ones n x)
theorem pad0 : t0 nilT = nilT := by
  funext i
  cases i <;> rfl
theorem slide (n : Nat) (x : Tape) : ones n (t1 x) = t1 (ones n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg t1 ih
theorem splice (m n : Nat) (x : Tape) : ones (m + n) x = ones m (ones n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact congrArg t1 ih

inductive Cfg where
  | go (l : Tape) (q : Q) (r : Tape)
  | halt
open Cfg
def blank := go nilT A nilT
def tick (M : Machine) : Cfg → Cfg
 | halt => halt
 | go l q r =>
   match M q (r 0) with
   | stop => halt
   | left b x => go (tailT l) x (put (l 0) (put b (tailT r)))
   | right b x => go (put b l) x (tailT r)

def run (M : Machine) : Nat → Cfg → Cfg
  | 0, s => s
  | n+1, s => run M n (tick M s)
def R (M : Machine) (x : Cfg) (n : Nat) (y : Cfg) : Prop := run M n x = y
theorem run_add (M : Machine) (s : Cfg) (i j : Nat) :
    run M (i+j) s = run M j (run M i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih _
theorem R.trans {M : Machine} {x y z : Cfg} {i j : Nat}
    (h : R M x i y) (k : R M y j z) : R M x (i+j) z := by
  unfold R at *
  rw [run_add, h, k]
theorem R.cost {M : Machine} {x y : Cfg} {i j : Nat}
    (h : R M x i y) (eq : i = j) : R M x j y := eq ▸ h

def Halts (M : Machine) (s : Cfg) := ∃ t, run M t s = halt
theorem run_halt (M : Machine) (n : Nat) : run M n halt = halt := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih
theorem R.halts {M : Machine} {x y : Cfg} {i : Nat} (h : R M x i y) :
    Halts M x ↔ Halts M y := by
  unfold R at h
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← h, ← run_add, Nat.add_comm, run_add, hn, run_halt]
  · rintro ⟨n, hn⟩
    exact ⟨i+n, (run_add M x i n).trans (by rw [h, hn])⟩

end Ternary
