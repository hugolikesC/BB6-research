import Std

/- A total oracle on integer coordinates. The machine stops at Z.
   Keeping a snapshot at later clock readings is just an observation convention.
   The first entry into Z defines the number of transitions. -/
namespace Audit
set_option autoImplicit false
inductive Q where
  | A | B | C | D | E | F | Z
  deriving Repr, DecidableEq
inductive Move where
  | L | R
  deriving Repr, DecidableEq
open Q Move
abbrev Action := Bool × Move × Q
abbrev Table := Q → Bool → Action

def champ : Table
  | A, x => (true, R, if x then A else B)
  | B, x => (true, R, if x then Z else C)
  | C, x => if x then (false, R, F) else (true, L, D)
  | D, x => if x then (false, L, E) else (true, R, A)
  | E, x => if x then (true, R, C) else (false, L, D)
  | F, x => if x then (false, R, E) else (true, R, A)
  | Z, x => (x, R, Z)  -- ignored

def hydra (w : Bool) (d : Move) : Table
  | A, x => (true, R, if x then A else B)
  | B, x => (x, L, if x then E else C)
  | C, x => (true, L, if x then C else D)
  | D, x => (!x, L, if x then B else A)
  | E, x => if x then (true, R, E) else (true, L, F)
  | F, x => if x then (false, R, A) else (w, d, Z)
  | Z, x => (x, R, Z)

def letter : Q → Char
  | A => 'A' | B => 'B' | C => 'C' | D => 'D' | E => 'E' | F => 'F' | Z => 'Z'

def code (a : Action) : String :=
  String.mk [if a.1 then '1' else '0', if a.2.1 = L then 'L' else 'R', letter a.2.2]

def render (m : Table) (mask : Bool := false) : String :=
  String.intercalate "_" ([A,B,C,D,E,F].map fun q =>
    (if mask && q == F then "---" else code (m q false)) ++ code (m q true))

theorem championID : render champ = "1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE" := by decide
theorem antihydraID (w : Bool) (d : Move) :
    render (hydra w d) true = "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA" ∧
    hydra w d F false = (w,d,Z) := by
  cases w <;> cases d <;> decide

structure Raw where
  q : Q
  p : Int
  cells : Int → Bool

def blank : Raw := ⟨A, 0, fun _ => false⟩
def delta (d : Move) : Int := if d = R then 1 else -1

def step (m : Table) (s : Raw) : Raw :=
  if s.q = Z then s else
  let (w,d,q) := m s.q (s.cells s.p)
  ⟨q, s.p + delta d, fun i => if i = s.p then w else s.cells i⟩

def run (m : Table) : Nat → Raw → Raw
  | 0, s => s
  | n+1, s => run m n (step m s)

theorem run_add (m : Table) (s : Raw) (n k : Nat) :
    run m (n+k) s = run m k (run m n s) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add, run, ih, run]

def First (m : Table) (n : Nat) : Prop :=
  (run m n blank).q = Z ∧ ∀ k, k < n → (run m k blank).q ≠ Z

def Halts (m : Table) : Prop := ∃ t, (run m t blank).q = Z

theorem stuck (m : Table) {s : Raw} (hz : s.q = Z) (t : Nat) : run m t s = s := by
  have h : step m s = s := by simp [step, hz]
  induction t with
  | zero => rfl
  | succ t ih => rw [run, h, ih]

theorem noEarly {m : Table} {s : Raw} {n : Nat} (h : (run m n s).q ≠ Z) :
    ∀ k, k ≤ n → (run m k s).q ≠ Z := by
  intro k hk hz
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [run_add, stuck m hz] at h
  exact h hz

/- Head-centered observations of the absolute tape. Neither side contains
   the scanned cell. The offsets verify the actual physical motion. -/
abbrev Side := Nat → Bool
def nil : Side := fun _ => false
def push (x : Bool) (l : Side) : Side
  | 0 => x
  | n+1 => l n
def tail (l : Side) : Side := fun n => l (n+1)

structure View where
  q : Q
  l : Side
  bit : Bool
  r : Side

def left (q : Q) (l r : Side) : View := ⟨q,tail l,l 0,r⟩
def right (q : Q) (l r : Side) : View := ⟨q,l,r 0,tail r⟩

def view (s : Raw) : View :=
  ⟨s.q, fun i => s.cells (s.p - 1 - i), s.cells s.p, fun i => s.cells (s.p + 1 + i)⟩

def fire (v : View) : Action → View
  | (w,L,q) => ⟨q, tail v.l, v.l 0, push w v.r⟩
  | (w,R,q) => ⟨q, push w v.l, v.r 0, tail v.r⟩

def tick (m : Table) (v : View) : View :=
  if v.q = Z then v else fire v (m v.q v.bit)

def shift (m : Table) (v : View) : Int :=
  if v.q = Z then 0 else delta (m v.q v.bit).2.1

theorem motion (m : Table) (s : Raw) :
    (step m s).p = s.p + shift m (view s) := by
  by_cases h : s.q = Z
  · simp [step, view, shift, h]
  · simp only [step, view, shift, if_neg h]

theorem observation (m : Table) (s : Raw) : view (step m s) = tick m (view s) := by
  by_cases h : s.q = Z
  · simp [step, view, tick, h]
  · simp only [step, tick, view, if_neg h]
    obtain ⟨w,d,q,e⟩ : ∃ w d q, m s.q (s.cells s.p) = (w,d,q) := by
      exact ⟨_,_,_,rfl⟩
    rw [e]
    cases d
    · simp only [delta, show L ≠ R by decide, if_false, fire, tail, Int.sub_zero,
        if_neg (show s.p + -1 ≠ s.p by omega)]
      congr 1
      · funext i
        rw [if_neg (by omega)]
        congr 1
        omega
      · congr 1
        omega
      · funext i
        cases i with
        | zero => simp [push] <;> omega
        | succ i =>
          rw [push, if_neg (by omega)]
          congr 1
          omega
    · simp only [delta, if_true, fire, tail, Int.add_zero, show ((0 : Nat) : Int) = 0 from rfl,
        if_neg (show s.p + 1 ≠ s.p by omega)]
      congr 1
      · funext i
        cases i with
        | zero => simp [push] <;> omega
        | succ i =>
          rw [push, if_neg (by omega)]
          congr 1
          omega
      · funext i
        rw [if_neg (by omega)]
        congr 1
        omega

def replay (m : Table) : Nat → View → View
  | 0, v => v
  | n+1, v => replay m n (tick m v)

theorem observe_run (m : Table) (n : Nat) (s : Raw) :
    view (run m n s) = replay m n (view s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run, ih, observation, replay]

/-- Population is the eventual count over every large enough symmetric
    interval of cells. These intervals exhaust the entire integer line. -/
def count (l : Side) : Nat → Nat
  | 0 => 0
  | n+1 => (l 0).toNat + count (tail l) n

def population (v : View) (n : Nat) := count v.l n + v.bit.toNat + count v.r n
def Score (c : Raw) (a : Nat) : Prop :=
  ∃ n, ∀ r, n ≤ r → population (view c) r = a

theorem unique_score {c : Raw} {a b : Nat} (ha : Score c a) (hb : Score c b) : a = b := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨k,hk⟩ := hb
  exact (hn (n+k) (by omega)).symm.trans (hk (n+k) (by omega))

theorem count_nil (n : Nat) : count nil n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => change 0 + count nil n = 0; omega

end Audit
